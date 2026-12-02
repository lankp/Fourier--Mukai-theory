# Swarm plan

How parallel Claude sessions work on this repository, and the task queue.  The
rules every session follows are in `CLAUDE.md`; this file is the plan.

## Roles

* **Orchestrator**: one Claude session with the paper sources.  It picks tasks
  from the queue below, starts one worker session per task, sends each its task
  message (the rules, the files it may touch, and the TeX of the statements and
  proofs it needs), reads each worker's branch and report, runs the verification
  steps of `CLAUDE.md` itself on the merge, compares each Lean statement with the
  manuscript, and pushes the merge to `formalization`.  It updates
  `results/COVERAGE.md` and the log below when it merges, and **updates `README.md`
  when a wave completes** (standing instruction of the maintainer; see `CLAUDE.md`,
  "Git").  It **archives every worker of a wave once that wave is merged, before the
  next wave is launched** (likewise a standing instruction).
* **Workers**: one cloud session per task, each in its own container, on its own
  branch `wave<N>/<slug>`, ending in a pushed branch and a final report.  No PRs.
* **Maintainer** (a human): has delegated merging to the orchestrator (25 November
  2026) and reads the orchestrator's report after each wave.

This replaces the earlier Ultramath arrangement (`README.md`, "How the work was
produced"), in which members wrote into `.ultramath/` and never committed.  Here a
worker commits to its own branch only, and the orchestrator's verified merge is
the unit of review.

## Choosing tasks

A task is ready when

1. every result its proof uses is P or C in `results/COVERAGE.md`, or is a
   Mathlib result, or is an allowed assumption (`CLAUDE.md`, rule 2);
2. it lives in new files, so that no two workers in a wave edit the same file;
3. its statement can be checked against the manuscript by reading it.

At most four sessions work at once, the verifier included (ORCHESTRATOR.md).  Each worker is a full session, so
cost grows linearly with the wave, and shared files (`FourierMukai.lean`,
`Audit.lean`) are the only expected conflicts.

## Environment

Worker sessions run in the cloud environment `fourier--mukai-theory`, whose
network allows GitHub, `releases.lean-lang.org` and Mathlib's
cache host `lakecache.blob.core.windows.net`, and whose setup script installs
elan, the pinned toolchain and Mathlib's oleans.  elan's own toolchain download
is refused by the session proxy, so the setup script fetches the toolchain
archive with `curl` and unpacks it into `~/.elan/toolchains/` (that is all
`elan toolchain install` does).

## Builds and workers

Full-build (`SpacesVerified`) work goes to sessions that keep the complete AxiomMath build (the
persistent verifier `session_0111iGd9FCbVBJSawK1bbwZN`); finished workers are reused for the next
task in their area (their `Spaces` build is kept); the orchestrator runs only light checks.  See
`results/swarm/ORCHESTRATOR.md`, "Builds and workers".

## History

Waves 1–9: `results/archive/SWARM-waves1-9.md`.  Waves 10–14: `results/archive/SWARM-waves10-14.md`.
Briefs of finished waves: `results/swarm/archive/`.

## Current state

Every numbered result of GL26 and LP26 is proved against the manuscripts in `manuscripts/`
(`results/COVERAGE.md`); the only open item is the paper's Question 1.1 (`results/TODO.md`).
The end-to-end verification is recorded in `results/VERIFICATION_RUN.md`.

Wave 15 (briefs in `results/swarm/wave15/`):

| task | session | content |
|---|---|---|
| `wave15/roundtrip-2-6-8` | `session_0111iGd9FCbVBJSawK1bbwZN` (persistent verifier, full build) | every result of GL26 §§2–6, 8: Lean statement and docstring read against the manuscript; deviation paragraphs and `results/SUGGESTIONS.md` entries brought in line |
| `wave15/roundtrip-7-12-app` | `session_0111iGd9ceBjn6Kwy76sLfgW` (full build) | the same for GL26 §§1, 7, 9–12 and the appendices |
| `wave15/roundtrip-lp26` | `session_0111iGd5nb7MnPH6FhAQCYb3` | the same for every numbered result of LP26 |
| `wave15/mathlib-prelim` | `session_0111iGd9YcbdrvRtNqWY7qrE` | Mathlib's conventions and tags for `FourierMukai/Prelim/` (merged before it: the `@[paper …]` attribute `FourierMukai/Tags/Attribute.lean`, `sources.toml`, `scripts/tags.py`) (the pilot, `FourierMukai/SphericalTwist/` with `scripts/check_renames.py`, `scripts/apply_renames.py` and the index modules, is merged; notes in `wave15/STANDARDS_NOTES.md`) |

| `wave15/appendix-a-gluing` | `session_0111iGd9YcbdrvRtNqWY7qrE`, after `mathlib-prelim` | GL26 Lemmas A.8 and A.9 by the manuscript's proofs (gluing, then induction) |

Idle and available: `session_0111iGd6z8BVNkQUPrFwevgT`, `session_0111iGd7qX2NwQjzQentY6ty`.

Next, in this order:

1. `FourierMukai/Prelim/`, then the other Mathlib-only directories, one task per directory (ORCHESTRATOR.md, procedure 16);
2. `Spaces/` and `SpacesVerified/`, directory by directory, each after the check of its
   statements against the manuscript is merged;
3. `scripts/verify_all.sh` on the result;
4. pruning of the older layers (`FourierMukai/Paper/`, `FourierMukai/Scheme/`) and publication.
