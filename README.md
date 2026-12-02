# Proof Arena

Proof Arena is a deployable `FastAPI + PostgreSQL` app for randomized A/B comparison of Lean proofs, model-generated meta-reviews, Google-based evaluator login, and persistent storage of the resulting judgments.

The current production deployment uses:

- Vercel for the web app and API
- Neon PostgreSQL for persistent storage

## What The App Does

- Parses Lean files from `question_sets/`
- Stores parsed questions and proofs in PostgreSQL
- Serves the frontend and API from the same FastAPI app
- Loads randomized same-question proof pairs from the database
- Saves evaluator metadata and A/B preference submissions into the database
- Pre-generates two independent rubric-based evaluations for one featured database proof
- Saves each evaluator's A/B/tie choice for that featured pair

Current API surface:

- `GET /api/health`
- `POST /api/auth/register`
- `POST /api/auth/login`
- `POST /api/auth/google`
- `GET /api/auth/config`
- `GET /api/me`
- `GET /api/summary`
- `GET /api/comparison`
- `POST /api/evaluations`
- `GET /api/evaluations?limit=50`
- `GET /api/meta-review/proofs`
- `GET /api/meta-review/featured`
- `POST /api/meta-review/generate`
- `POST /api/meta-review/random`
- `PUT /api/meta-review/{session_id}/draft`
- `POST /api/meta-review/{session_id}/selection`

## Repository Layout

```text
proof_arena/
  app/
    config.py
    database.py
    main.py
    models.py
    parsing.py
    schemas.py
    services.py
  question_sets/
  scripts/
    dataset_counts.py
    download_lean_eval_dataset_git.py
    export_backend_database.py
    import_question_sets.py
    migrate_proof_only_schema.py
    migrate_user_profile_fields.py
    pregenerate_featured_meta_review.py
  static/
  backend_database_export/
  .env.example
  docker-compose.yml
  Dockerfile
  requirements.txt
  server.py
  vercel.json
```

## Data Flow

### Question data

Lean files in `question_sets/` are not read directly by the webpage at request time.

Instead:

1. The sync script reads Lean files from `question_sets/`
2. Parsed records are inserted or updated in PostgreSQL
3. The frontend reads dataset information through the API
4. The API serves randomized A/B comparisons from the database

### User submissions

When a user submits an evaluation:

1. The evaluator logs in with Google
2. The frontend collects evaluator metadata at the top of the page
3. The evaluator scores each criterion using A/B preference choices
4. The frontend sends `POST /api/evaluations`
5. The backend writes to:
   - `users`
   - `auth_tokens`
   - `preference_evaluations`
   - `preference_votes`

So evaluator metadata, A/B assignments, and preference scores are stored in PostgreSQL, not in local files.

### Current database tables

The current backend schema is proof-only:

- `questions`
- `proofs`
- `preference_evaluations`
- `preference_evaluation_sources` (immutable source snapshots for human comparisons)
- `preference_votes`
- `users`
- `auth_tokens`
- `meta_review_sessions`
- `meta_review_votes`

## Environment Variables

Required:

- `PROOF_ARENA_DATABASE_URL`
  - Example:
    `postgresql+psycopg://user:password@host:5432/dbname?sslmode=require`

Optional:

- `PROOF_ARENA_HOST`
  - Default: `127.0.0.1`
- `PROOF_ARENA_PORT`
  - Default: `8000`
- `PROOF_ARENA_AUTO_SEED`
  - Default: `false`
- `PROOF_ARENA_CORS_ORIGINS`
  - Default: `*`
- `PROOF_ARENA_GOOGLE_CLIENT_ID`
  - Google OAuth web client ID used by the frontend sign-in button and backend ID token verification
- `ANTHROPIC_API_KEY`
  - API key used to generate the Claude meta-review evaluation
- `CLAUDE_MODEL`
  - Claude model identifier used for one side of each meta-review pair
- `ANTHROPIC_BASE_URL`
  - Optional Anthropic-compatible API base URL; defaults to `https://api.anthropic.com`
- `CORNELL_AI_GATEWAY_API_KEY`
  - Cornell AI API Gateway key used for the OpenAI evaluation; falls back to `ANTHROPIC_API_KEY` when the same gateway key serves both providers
- `CORNELL_AI_GATEWAY_BASE_URL`
  - OpenAI-compatible Cornell gateway base URL, normally ending in `/v1`; falls back to a non-default `ANTHROPIC_BASE_URL`
- `CORNELL_AI_GATEWAY_MODEL`
  - Cornell gateway model identifier; defaults to `gpt-5.4-mini`

See [`.env.example`](/Users/xutianruo/Documents/proof_arena/.env.example).

## Local Development

### 1. Create a virtual environment

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
```

### 2. Set environment variables

For local PostgreSQL:

```bash
export PROOF_ARENA_DATABASE_URL='postgresql+psycopg://proof_arena:password@localhost:5432/proof_arena'
export PROOF_ARENA_AUTO_SEED=false
export PROOF_ARENA_GOOGLE_CLIENT_ID='your-google-web-client-id.apps.googleusercontent.com'
export ANTHROPIC_API_KEY='your-api-key'
export CLAUDE_MODEL='your-claude-model'
export CORNELL_AI_GATEWAY_API_KEY='your-cornell-gateway-key'
export CORNELL_AI_GATEWAY_BASE_URL='your-cornell-openai-compatible-base-url'
export CORNELL_AI_GATEWAY_MODEL='gpt-5.4-mini'
```

### 3. Run the app

```bash
python3 -m server
```

Then open:

```text
http://127.0.0.1:8000
```

## Database Operations

### Sync question sets

To sync `question_sets/` into PostgreSQL:

```bash
python3 -m scripts.import_question_sets
```

This command:

- creates tables if needed
- parses Lean files under `question_sets/`
- adds new questions/proofs
- updates changed questions/proofs
- removes dataset records that no longer exist locally
- preserves saved user evaluations and votes

Use it when:

- setting up a new database
- refreshing the dataset after editing `question_sets/`

For an older database that still has node-comparison tables or columns, run:

```bash
python3 -m scripts.migrate_proof_only_schema
```

To move evaluator affiliation and Lean experience fields from evaluations to users, run:

```bash
python3 -m scripts.migrate_user_profile_fields
```

To generate the single featured meta-review shown when users open the Meta Reviewer tab, run:

```bash
python3 -m scripts.pregenerate_featured_meta_review
```

### Export backend data

To export the configured backend database into repo-local JSON files:

```bash
python3 -m scripts.export_backend_database
```

The export is written to `backend_database_export/`. Auth tokens and password hashes are redacted by default; pass `--include-sensitive` only for a private backup.

The export folder contains:

- `_manifest.json`
- `_schema.json`
- one JSON file per database table under `tables/`

## Deployment

### Vercel

This repo is configured for Vercel with [vercel.json](/Users/xutianruo/Documents/proof_arena/vercel.json) and a root-level [server.py](/Users/xutianruo/Documents/proof_arena/server.py) entrypoint.

For Vercel, set these environment variables in Project Settings:

- `PROOF_ARENA_DATABASE_URL`
- `PROOF_ARENA_AUTO_SEED=false`
- `PROOF_ARENA_CORS_ORIGINS`
- `PROOF_ARENA_GOOGLE_CLIENT_ID`
- `ANTHROPIC_API_KEY`
- `CLAUDE_MODEL`
- `ANTHROPIC_BASE_URL` (only when using a compatible proxy or gateway)
- `CORNELL_AI_GATEWAY_API_KEY`
- `CORNELL_AI_GATEWAY_BASE_URL`
- `CORNELL_AI_GATEWAY_MODEL` (defaults to `gpt-5.4-mini`)

Recommended:

- keep `PROOF_ARENA_AUTO_SEED=false` in production
- run imports intentionally instead of during cold start

### Neon PostgreSQL

Use a Neon connection string in SQLAlchemy form:

```text
postgresql+psycopg://user:password@host/dbname?sslmode=require
```

If you use a pooled Neon connection string, keep the parameters Neon provides.

## Current Production Behavior

- The website reads dataset snapshots and randomized comparison data from PostgreSQL
- Submitted evaluations are saved into PostgreSQL with evaluator identity and metadata
- If the database is empty, the site will show `0 questions, 0 proofs`
- After importing `question_sets/`, the UI will start serving real comparisons

## Notes

### Complete-submission review repair

Proof Arena now reviews the entry file **and its transitive `Submission.*` imports**
as one submission. Helpers live in `question_sets/<problem>/<entry-stem>_support/`
with their original `Submission/...` paths. They are never counted as separate
proofs. `-- File: ...` comments separate the modules in the reading view; the
combined text is not intended to compile as a single Lean module.

The restored files come from archive commit
`47c9b74d65f7fd45486b0101d64cb17add70c3d3`. The recovery script checks the entry
source against that commit before recovering its dependencies, and refuses to
overwrite differing local helpers. To reproduce the recovery from a full clone:

```bash
python3 -m scripts.restore_submission_helpers --dry-run
python3 -m scripts.restore_submission_helpers
```

`question_sets/_helper_recovery.json` lists 28 submissions whose helper imports
are missing even in the archive. They remain stored for audit but are withheld
from comparisons and model generation. Do not replace unknown helpers with empty
files. Complete bundles over `MAX_REVIEW_CHARS` (200,000 characters, defined in
`app/review_policy.py`) are also withheld from single-pass review; they need a
separate large-proof review workflow. Source is never silently truncated.

The model rubric is now pinned in `app/review_policy.py`, with corresponding
instructions on the page. Required benchmark theorem names, statements,
namespaces, and forwarding wrappers are not quality defects. Review the actual
helper reasoning, and distinguish submission-local helpers from existing library
results. External library rubrics linked in the UI are background references.

**Rollout (run with the deployment's existing environment configuration):**

1. Back up the database with `python3 -m scripts.export_backend_database` to a
   private location. Keep the backup outside the repository's published export.
2. Before directing evaluators to the updated app, run
   `python3 -m scripts.import_question_sets`. It adds the source-snapshot table,
   captures the old source for existing human comparisons before refreshing
   proofs, and preserves proof IDs when updating the existing dataset.
3. Check pending model requests without spending API credits:
   `python3 -m scripts.generate_meta_review_evaluations --existing-only --dry-run`.
4. Regenerate the previously generated submission/model combinations with
   `python3 -m scripts.generate_meta_review_evaluations --existing-only`.
   This requires the configured Cornell gateway credentials. Use `--model` to
   restrict the run to a supported reviewer model. Publish the resulting review
   files along with the app. Generate the featured review separately with
   `python3 -m scripts.pregenerate_featured_meta_review` if that endpoint is used.
5. Deploy and have evaluators reload the page. Verify that a helper-backed example
   displays both the entry point and the helper implementation.

Each generated evaluation records source/rubric hashes and policy version in
`_provenance`. Existing files without matching provenance are stale, are not served
as current reviews, and are regenerated instead of silently reused. Replacement
reviews archive their prior bytes in a sibling `history/` directory. Historical
database meta-review sessions, drafts, and votes retain their original source and
evaluation text; their pair identity includes the source, rubric, and review
contents, so an old vote does not suppress a newly generated pair. Before new
reviews are generated and published, Meta Reviewer deliberately reports no
current pairs instead of showing the old wrapper-only evaluations.

New human comparison requests include `sourceHash` on both proof references;
stale browser submissions are rejected. Their exact displayed source is stored
in `preference_evaluation_sources`. Legacy snapshots are captured from the source
present at migration time; if a proof was already changed before this repair,
that earlier historical version cannot be reconstructed automatically.

Regression checks (no model requests or production database access):

```bash
python3 -m unittest discover -s tests -v
```

- Do not commit `.env`
- Do not expose PostgreSQL directly to the public internet unless necessary
- If you expect schema changes, add Alembic migrations instead of hand-editing tables
- Google Sign-In must be configured before evaluators can submit preferences
