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

Every numbered result of GL26 and LP26 has a Lean declaration with the statement as printed in
`manuscripts/`, proved along the manuscript's route (`results/COVERAGE.md`).  The open items are
in `results/TODO.md`: the three finite-tor-dimension clauses of GL26 Lemmas 2.21, 2.23 and 2.24
(through Neeman's Theorem 6.10), the as-printed forms of Lemma 10.2, Proposition 10.5 and
Definition C.3, and the remaining tags.  The end-to-end verification is recorded in
`results/VERIFICATION_RUN.md`.

Wave 15 (briefs in `results/swarm/wave15/`; finished ones in `results/swarm/archive/wave15/`).
Merged: the round trips of GL26 §§2-6, 8, §§1, 7, 9-12 and the appendices, and LP26; Mathlib's
conventions and tags for `FourierMukai/Prelim/`, `WeakApprox/`, `Spaces/LP26/`,
`Spaces/Supported/`, `Spaces/AppendixA/`; GL26 Lemmas A.8, A.9 by the manuscript's proofs; LP26
Lemma 5.7 by LP26's route; the pruning of the older layers (73 modules).

| task | session | content |
|---|---|---|
| `wave15/neeman-thm610` | `session_0111iGd9ceBjn6Kwy76sLfgW` (full build) | Neeman's Theorem 6.10 for Noetherian algebraic spaces and GL26 Lemmas 2.21(1), 2.23 (first part, case (1)), 2.24 (last clause) |
| `wave15/mathlib-sections-7-12` | `session_0111iGd6z8BVNkQUPrFwevgT` | tags, names, style for GL26 §§1, 7, 9-12 and the appendices; as-printed forms of Definition 12.1, Lemmas 10.2, 12.7, Proposition 10.5, Definition C.3 |
| verifier | `session_0111iGd9FCbVBJSawK1bbwZN` (persistent, full build) | full builds and the verified baseline at each merge |

Next: the remaining directories to Mathlib's conventions and tags (ORCHESTRATOR.md, procedure 16),
`scripts/verify_all.sh` on the result, then the pilot (public verification and tags of GL26 and
LP26).
