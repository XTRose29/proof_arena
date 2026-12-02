import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from sqlalchemy import create_engine, select, func
from sqlalchemy.orm import Session

from app import parsing, services
from app.database import Base
from app.models import (Proof, User, PreferenceEvaluation, PreferenceEvaluationSource,
                        MetaReviewSession, MetaReviewVote, MetaReviewDraft)
from app.review_policy import CRITERIA, RUBRIC_TEXT, review_provenance, digest
from app.schemas import MetaReviewGenerateRequest, PreferenceEvaluationCreate
from app.submissions import load_submission, lean_imports, COMPLETE_PREFIX
from scripts import generate_meta_review_evaluations as generator


def evaluation(reason="The supplied helper contains the proof."):
    return {**{key: {"verdict": "adequate", "reason": reason}
               for key in (*CRITERIA, "overall")}, "summary": reason}


class SubmissionFixture:

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.questions = self.root / "question_sets"
        self.entry = self.questions / "problem" / "alice.lean"
        self.entry.parent.mkdir(parents=True)
        self.entry.write_text("import Submission.Helpers\nnamespace Submission\ntheorem problem : True := by exact Helpers.result\nend Submission\n")
        self.support = self.entry.with_name("alice_support")
        self.write_helper("Helpers", "import Submission.Base\nnamespace Submission.Helpers\ntheorem result : True := by exact base\nend Submission.Helpers\n")
        self.write_helper("Base", "theorem base : True := by trivial\n")

    def write_helper(self, name, source):
        p = self.support / "Submission" / (name + ".lean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(source)


class SubmissionTests(SubmissionFixture, unittest.TestCase):
    def test_transitive_closure_and_no_unrelated_files(self):
        self.write_helper("Unused", "sorry")
        bundle = load_submission(self.entry)
        self.assertEqual([x[0] for x in bundle.files],
                         ["Submission.lean", "Submission/Helpers.lean", "Submission/Base.lean"])
        self.assertIn("theorem base", bundle.content)
        self.assertNotIn("sorry", bundle.content)
        with patch.object(parsing, "QUESTION_SETS_DIR", self.questions):
            self.assertEqual(parsing.source_lean_files(), [self.entry])

    def test_missing_transitive_import_is_withheld(self):
        self.write_helper("Base", "import Submission.Missing\n")
        bundle = load_submission(self.entry)
        self.assertEqual(bundle.missing, ("Submission.Missing",))
        self.assertFalse(bundle.content.startswith(COMPLETE_PREFIX))
        with self.assertRaisesRegex(ValueError, "Submission.Missing"):
            bundle.require_complete()

    def test_comments_strings_and_multiple_imports(self):
        source = '/- outer /- nested -/\nimport Submission.Fake\n-/\n-- import Submission.Fake\npublic import Submission.A Submission.B\nimport\n Submission.C\ndef s := "import Submission.Fake"\n'
        self.assertEqual(lean_imports(source), ["Submission.A", "Submission.B", "Submission.C"])

    def test_duplicate_import_is_included_once_and_cycles_rejected(self):
        self.write_helper("Helpers", "import Submission.Base Submission.Base\n")
        self.assertEqual(len(load_submission(self.entry).files), 3)
        self.write_helper("Base", "import Submission.Helpers\n")
        with self.assertRaisesRegex(ValueError, "Cyclic"):
            load_submission(self.entry)

    def test_generator_replaces_legacy_and_keeps_history(self):
        review_dir = self.root / "reviews"
        with patch.object(generator, "QUESTION_SETS_DIR", self.questions), patch.object(generator, "META_REVIEW_EVALUATIONS_DIR", review_dir):
            output = generator.output_path(self.entry, "test-model")
            output.parent.mkdir(parents=True)
            old = json.dumps(evaluation("Legacy wrapper-only review"))
            output.write_text(old)
            with patch.object(generator, "request_evaluation", return_value=(evaluation(), {})) as request:
                result = generator.generate_one(self.entry, "test-model", RUBRIC_TEXT,
                                                self.root / "usage", self.root / "errors")
            self.assertEqual(result[0], "generated")
            self.assertIn("theorem base", request.call_args.args[1])
            self.assertIn("Do not penalize", request.call_args.args[1])
            content = load_submission(self.entry).content
            self.assertTrue(generator.valid_existing_evaluation(output, content, RUBRIC_TEXT))
            self.assertEqual(next((output.parent / "history").glob("*.json")).read_text(), old)
            self.write_helper("Base", "theorem base : True := by constructor\n")
            self.assertFalse(generator.valid_existing_evaluation(output, load_submission(self.entry).content, RUBRIC_TEXT))
            self.assertFalse(generator.valid_existing_evaluation(output, content, RUBRIC_TEXT + "changed"))

    def test_generator_never_calls_model_for_missing_helpers(self):
        self.write_helper("Base", "import Submission.Missing\n")
        with patch.object(generator, "QUESTION_SETS_DIR", self.questions), patch.object(generator, "META_REVIEW_EVALUATIONS_DIR", self.root / "reviews"), patch.object(generator, "request_evaluation") as request:
            result = generator.generate_one(self.entry, "test-model", RUBRIC_TEXT, self.root / "usage", self.root / "errors")
        self.assertEqual(result[0], "failed")
        request.assert_not_called()

    def test_oversized_bundle_is_not_sent_or_truncated(self):
        self.write_helper("Base", "--" + "x" * 200_001)
        with patch.object(generator, "QUESTION_SETS_DIR", self.questions), patch.object(generator, "META_REVIEW_EVALUATIONS_DIR", self.root / "reviews"), patch.object(generator, "request_evaluation") as request:
            result = generator.generate_one(self.entry, "test-model", RUBRIC_TEXT, self.root / "usage", self.root / "errors")
        self.assertEqual(result[0], "failed")
        self.assertIn("not truncated", result[3]["error"])
        request.assert_not_called()


class DatabaseTests(SubmissionFixture, unittest.TestCase):
    def setUp(self):
        super().setUp()
        self.engine = create_engine("sqlite://")
        Base.metadata.create_all(self.engine)
        self.db = Session(self.engine)
        self.addCleanup(self.engine.dispose)
        self.addCleanup(self.db.close)
        for obj, name, value in [(parsing, "QUESTION_SETS_DIR", self.questions),
                                 (services, "META_REVIEW_EVALUATIONS_DIR", self.root / "reviews")]:
            patcher = patch.object(obj, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        self.user = User(email="test@example.com", display_name="Test", affiliation="",
                         experience_level="", password_hash="test", password_salt="test", created_at="now")
        self.db.add(self.user)
        self.db.commit()
        services.sync_question_sets(self.db)
        self.proof = self.db.scalar(select(Proof))

    def make_reviews(self):
        folder = self.root / "reviews" / "problem" / "alice"
        folder.mkdir(parents=True, exist_ok=True)
        for model in ("one", "two"):
            data = evaluation(model)
            data["_provenance"] = review_provenance(self.proof.content)
            (folder / f"{model}.txt").write_text(json.dumps(data))

    def old_session(self):
        record = MetaReviewSession(user_id=self.user.id, source_proof_id=self.proof.id,
            source_kind="database", source_title="old", proof_content=self.entry.read_text(),
            rubric_text="old rubric", evaluation_a=json.dumps(evaluation("one")),
            evaluation_b=json.dumps(evaluation("two")), model_a="one", model_b="two",
            is_featured=True, selection_reason="", created_at="now")
        self.db.add(record)
        self.db.flush()
        return record

    def test_sync_keeps_one_proof_and_snapshots_old_human_votes(self):
        self.proof.content = self.entry.read_text()
        old_content = self.proof.content
        old = PreferenceEvaluation(user_id=self.user.id, entity_a_proof_id=self.proof.id,
                                  entity_b_proof_id=self.proof.id, evaluator_display_name="Test",
                                  general_comment="", created_at="now")
        self.db.add(old)
        self.db.commit()
        proof_id = self.proof.id
        services.sync_question_sets(self.db)
        services.sync_question_sets(self.db)
        self.assertEqual(self.db.scalar(select(func.count(Proof.id))), 1)
        self.assertEqual(self.proof.id, proof_id)
        self.assertIn("theorem base", services.proof_payload(self.db, proof_id)["content"])
        snapshot = self.db.get(PreferenceEvaluationSource, old.id)
        self.assertEqual(snapshot.a_content, old_content)
        self.assertEqual(self.db.scalar(select(func.count(PreferenceEvaluationSource.evaluation_id))), 1)

    def test_stale_model_reviews_are_not_served(self):
        self.make_reviews()
        self.assertEqual(len(services._local_meta_review_candidates(self.db)), 1)
        self.write_helper("Base", "theorem base : True := by constructor\n")
        services.sync_question_sets(self.db)
        self.assertEqual(services._local_meta_review_candidates(self.db), [])

    def test_reviews_without_provenance_are_not_served(self):
        self.make_reviews()
        for path in (self.root / "reviews").rglob("*.txt"):
            path.write_text(json.dumps(evaluation()))
        self.assertEqual(services._local_meta_review_candidates(self.db), [])

    def test_featured_review_is_regenerated_instead_of_overwriting_history(self):
        old = self.old_session()
        self.db.commit()
        with patch.object(services, "_generate_evaluation_pair", return_value=(evaluation(), "one", evaluation(), "two")) as request:
            result = services.build_featured_meta_review(self.db)
        self.assertNotEqual(result["sessionId"], old.id)
        self.assertEqual(old.rubric_text, "old rubric")
        self.assertIn("theorem base", request.call_args.args[0])
        self.assertEqual(services.featured_meta_review(self.db)["sessionId"], result["sessionId"])

    def test_legacy_votes_and_drafts_do_not_hide_regenerated_pairs(self):
        old = self.old_session()
        self.db.add(MetaReviewVote(session_id=old.id, user_id=self.user.id, choice="a", reason="", created_at="now"))
        self.db.add(MetaReviewDraft(session_id=old.id, user_id=self.user.id, choices_json="{}", reason="", updated_at="now"))
        self.db.commit()
        with self.assertRaisesRegex(LookupError, "regenerated"):
            services.featured_meta_review(self.db)
        self.make_reviews()
        result = services.build_random_meta_review(self.db, self.user)
        self.assertNotEqual(result["sessionId"], old.id)
        self.assertIn("theorem base", result["source"]["proof"])
        self.assertEqual(self.db.scalar(select(func.count(MetaReviewVote.id))), 1)
        self.assertEqual(services.build_random_meta_review(self.db, self.user)["sessionId"], result["sessionId"])

    def test_missing_and_unmigrated_proofs_are_not_compared(self):
        second = self.entry.with_name("bob.lean")
        second.write_text("theorem other : True := by trivial\n")
        services.sync_question_sets(self.db)
        self.assertIsNotNone(services.random_pair_same_question(self.db))
        self.write_helper("Base", "import Submission.Missing\n")
        services.sync_question_sets(self.db)
        self.assertIsNone(services.random_pair_same_question(self.db))
        with self.assertRaisesRegex(ValueError, "unavailable"):
            services.proof_payload(self.db, self.proof.id)

    def test_live_generation_receives_helpers_and_upload_missing_context_rejected(self):
        with patch.object(services, "_generate_evaluation_pair", return_value=(evaluation(), "one", evaluation(), "two")) as request:
            services.build_meta_review(self.db, self.user, MetaReviewGenerateRequest(proofId=self.proof.id))
            self.assertIn("theorem base", request.call_args.args[0])
            with self.assertRaisesRegex(ValueError, "local helpers"):
                services.build_meta_review(self.db, self.user, MetaReviewGenerateRequest(customProof=self.entry.read_text()))
            self.assertEqual(request.call_count, 1)

    def test_new_vote_snapshots_and_stale_browser_rejected(self):
        second = self.entry.with_name("bob.lean")
        second.write_text("theorem other : True := by trivial\n")
        services.sync_question_sets(self.db)
        bob = self.db.scalar(select(Proof).where(Proof.title == "bob"))
        payload = PreferenceEvaluationCreate(mode="same_question_proofs",
            a={"kind": "proof", "entityId": self.proof.id, "sourceHash": digest(self.proof.content)},
            b={"kind": "proof", "entityId": bob.id, "sourceHash": digest(bob.content)},
            preferences={k: "no_difference" for k in ("reuse", "naming", "documentation", "proofQuality", "overall")})
        saved = services.save_preference_evaluation(self.db, self.user, payload)
        self.assertEqual(self.db.get(PreferenceEvaluationSource, saved).a_content, self.proof.content)
        self.write_helper("Base", "theorem base : True := by constructor\n")
        services.sync_question_sets(self.db)
        with self.assertRaisesRegex(ValueError, "source changed"):
            services.save_preference_evaluation(self.db, self.user, payload)


if __name__ == "__main__":
    unittest.main()
