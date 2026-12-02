"""Recover only reachable helper files from the pinned original dataset archive."""
from __future__ import annotations

import argparse
import json
import subprocess
from pathlib import Path

from app.config import QUESTION_SETS_DIR, ROOT
from app.parsing import source_lean_files
from app.submissions import collect_submission

ARCHIVE_COMMIT = "47c9b74d65f7fd45486b0101d64cb17add70c3d3"


def archive_read(path: str) -> str | None:
    result = subprocess.run(["git", "show", f"{ARCHIVE_COMMIT}:{path}"], cwd=ROOT,
                            capture_output=True)
    if result.returncode:
        return None
    return result.stdout.decode("utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    pending: dict[Path, str] = {}
    failures = []
    incomplete = {}
    for path in source_lean_files():
        rel = path.relative_to(QUESTION_SETS_DIR).as_posix()
        primary = path.read_text(encoding="utf-8")
        original = archive_read(f"lean_eval_dataset/{rel}")
        # Never combine helpers from a different revision of the entry file.
        if original != primary:
            failures.append(f"{rel}: entry source differs from archive or is missing")
            continue
        prefix = f"lean_eval_dataset/{path.parent.name}/{path.stem}_support/"
        bundle = collect_submission(primary, lambda name: archive_read(prefix + name))
        if bundle.missing:
            incomplete[rel] = list(bundle.missing)
        for name, content in bundle.files[1:]:
            target = path.with_name(path.stem + "_support") / name
            if target.exists() and target.read_text(encoding="utf-8") != content:
                failures.append(f"{target}: existing helper differs from archive")
            elif not target.exists():
                pending[target] = content
    if failures:
        raise SystemExit("No files written.\n" + "\n".join(failures))
    if not args.dry_run:
        for path, content in pending.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        (QUESTION_SETS_DIR / "_helper_recovery.json").write_text(json.dumps({
            "archive_commit": ARCHIVE_COMMIT, "incomplete_submissions": incomplete,
        }, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"archive_commit": ARCHIVE_COMMIT, "helper_files": len(pending),
                      "bytes": sum(len(s.encode()) for s in pending.values()),
                      "incomplete_submissions": len(incomplete), "dry_run": args.dry_run}))


if __name__ == "__main__":
    main()
