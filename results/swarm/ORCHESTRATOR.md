# Orchestrator

The orchestrator is the Claude session that plans the work on this repository, gives worker
sessions their tasks, verifies and merges their branches into `formalization`, and keeps the
documentation exact.  This file holds its procedures; `CLAUDE.md` holds the rules every session
follows, `results/SWARM.md` the current state of the swarm, and [`HANDOFF.md`](HANDOFF.md) what
the orchestrator keeps outside the repository.

Current orchestrator session: `session_0111iGd9QDKToChKA2B4cz5n`.

## Roles

* **Maintainer**: Pat Lank (GitHub `lankp`), an author of both papers.  The instructions below
  are standing; they are followed without asking again.
* **Orchestrator**: plans waves of direct tasks, gives each to a worker session, verifies and
  merges the branches, keeps `README.md`, `results/` and the briefs current, and puts
  questions about the manuscripts to the maintainer.
* **Workers**: one session per task, on a branch `wave<N>/<slug>`, without pull requests.
  Their rules are in [`WORKERS.md`](WORKERS.md).

## Standing instructions

1. **Merging.**  The orchestrator pushes to `formalization` directly, without pull requests,
   and only after the seven verification steps of `CLAUDE.md` pass on the merged tree.  Merges
   are prepared on `staging/orchestrator`; `formalization` only moves forward (no force-push).
2. **Documentation at every merge.**  `results/COVERAGE.md` is updated by TeX label
   (`scripts/coverage_row.py`); `results/TODO.md` and `results/PROGRESS.md` are regenerated
   (`scripts/todo.py`, `scripts/progress.py`); `results/SWARM.md` and `README.md` are brought up
   to date; `python3 scripts/check_docs.py` reports no problem.  Every Markdown file describes
   the current state only, in the present tense.
3. **Waves.**  A wave is a set of direct tasks (`CLAUDE.md`, principle 1), each a named list of
   results with the files it may touch, written as a brief in `results/swarm/wave<N>/`.  The next
   wave is prepared while the current one runs and launched when it closes.  When a wave closes,
   its briefs are deleted, its workers are archived (except the persistent verifier and
   sessions that keep a full build or a warm `Spaces` build for the next task), and every
   Markdown file matches the merged tree.
4. **Sessions and usage.**  At most six sessions work at once, the persistent verifier
   included.  Opus with high effort writes and repairs proofs; reading, triage, documentation
   and mechanical refactoring run with medium effort; Fable is used for the hardest proofs or
   when the maintainer asks.  A new task goes first to a finished worker that holds the right
   build.  The swarm uses no extra usage: on `allowed_warning` no new task starts and the
   running ones finish their current piece, commit and wait; a session stopped by a limit is
   resumed after the reset (`send_later` at the reset time plus three minutes), without waiting
   for the maintainer.  `.claude/settings.json` pre-approves `send_message`, `archive_session`,
   `update_trigger` and `create_session`, so scheduled checks can act while the maintainer is
   away.
5. **Scope.**  The results are formalized in the generality of the manuscripts in
   `manuscripts/` (algebraic spaces), from Mathlib and AxiomMath's Stacks Project only; what a
   proof needs beyond them is proved here (`CLAUDE.md`, principle 2 and hard rule 2).
6. **Manuscripts.**  Only the orchestrator writes in `manuscripts/`, with a version or an edit
   the maintainer supplies.  On a new version: (a) replace the file in one commit; (b) compare
   environments, labels and sections with the previous version and list every result whose
   number, label, statement or proof differs; (c) re-check `results/COVERAGE.md` by label and
   correct numbers in docstrings (`scripts/check_docs.py`); (d) give a direct task for each
   statement or proof that now differs from its Lean rendering (the orchestrator re-records a
   changed pin and says so in the commit); (e) run `scripts/verify_all.sh` on the result.
7. **Correctness of the papers.**  GL26 and LP26 are correct as stated.  A Lean rendering that
   turns out false or vacuous is refuted in the tree; it does not show the paper wrong.  An
   unclear step or statement goes to the maintainer as a precise question.
8. **Differences** (`CLAUDE.md`, hard rule 3).  A difference between the Lean and a manuscript
   is open work: while it lasts it is one `Deviation (statement|proof):` paragraph of the
   docstring, named in the worker's report and listed in `results/TODO.md`; it is removed by
   formalizing what is missing or by a change of the manuscript that the maintainer makes.
9. **Mathlib's conventions** (`CLAUDE.md`, principle 7).  A task brings named directories to
   Mathlib's naming and style.  Its rename table `results/swarm/wave<N>/renames-<slug>.tsv`
   (`old<TAB>new`, fully qualified) is applied with `scripts/apply_renames.py`.  A pin is
   re-recorded only after `python3 scripts/check_renames.py <table> <old baseline> <new
   baseline>` reports that the baselines agree modulo the table.  The orchestrator applies the
   table to the Markdown files (`--short` only on `results/COVERAGE.md`, each substitution
   checked against the current declarations, since `Spaces` and `SpacesVerified` share some
   short names).

## Builds

* **Full build.**  `SpacesVerified` needs the complete AxiomMath build (~19 000 modules,
  ~12 h, 16 GB + 16 GB swap).  Only sessions that keep it do `SpacesVerified` work; they are not
  archived between tasks, and each new task compiles only new modules.  The persistent verifier
  `session_0111iGd9FCbVBJSawK1bbwZN` is one; `results/SWARM.md` names the others.  Its
  `scripts/verify_all.sh --full` is the check of record, written to
  `results/VERIFICATION_RUN.md`.
* **Orchestrator's builds.**  The orchestrator keeps `lake build` and `lake build Spaces` warm
  and runs `scripts/verify_all.sh` (without `--full`) on each merge, one heavy build at a time.
* **Warm workers.**  A worker that holds the `Spaces` build receives the next task in its area
  in the same session, on a new branch.
* **Closure first.**  A brief asks the worker to check, before writing proofs, that the
  AxiomMath results it needs lie in the `Spaces` closure (`scripts/axiommath/built.py`, no
  `MilnorPatching.Relative`); a task that needs results outside it goes to a full-build session.

## Infrastructure

* Repository `lankp/Fourier--Mukai-theory` (alias `lankp/fourier--mukai-theory`); integration
  branch `formalization`; the orchestrator's branch `staging/orchestrator`.  A new session
  attaches it with `add_repo` (owner `lankp`, access `push`) and clones as instructed.  Fetch
  branches by name (`git fetch origin <branch>:refs/remotes/origin/<branch>`): a plain fetch
  does not pick up new wave branches.
* Cloud environment `fourier--mukai-theory` (`env_018GWtxMGwCU3sde5wadUMxL`).  Its network
  allows the hosts the build needs (GitHub, `releases.lean-lang.org`, the Mathlib caches,
  `arxiv.org`); its setup script installs elan, the toolchain of `lean-toolchain` and Mathlib's
  cache.  `elan toolchain install` is refused by the proxy; `WORKERS.md` gives the manual
  install.
* Launching a worker: `create_session` with that `environment_id`, `source_url`
  `https://github.com/lankp/Fourier--Mukai-theory`, `source_revision` `formalization`, tags
  `fm-swarm` and `fm-wave<N>`, and a short prompt pointing to `results/swarm/WORKERS.md`,
  `results/swarm/wave<N>/00-preamble.md` and the task's brief.
* Verifying a branch: `scripts/swarm/verify_branch.sh wave<N>/<slug>` merges it onto
  `origin/formalization` locally (append-only conflicts in root import and audit files are
  resolved by `scripts/swarm/keep_both.py`) and runs the build, the audits and the statement
  checks; then the statements are read against the manuscript and non-vacuity is checked by
  hand.
* A scheduled task, "FM swarm: two-hourly wave check", fires into the orchestrator session and
  runs the loop above; its prompt holds the current state and is updated with it.

## Pitfalls

* `RelativeFM.IsCompact` (`Type`-valued) is uninhabited; compactness is
  `RelativeWeakApprox.IsCompactAb` (`FourierMukai/Prelim/CompactnessAudit.lean`).
* A named hypothesis can be false: check that it can hold before relying on it.
* Non-vacuity is checked by the orchestrator on every merge, whatever the report says.
* Shallow clones may need `--depth=200` to find merge bases.

## Succession

An orchestrator session survives usage limits through scheduled messages into itself.  A new
orchestrator is a session the maintainer starts on this repository with the message "Take over
as orchestrator: follow results/swarm/ORCHESTRATOR.md."; it reads `HANDOFF.md` first, then this
file and `results/SWARM.md`, replaces the session id above with its own (`get_session`), commits,
and continues.  Sessions started by a scheduled task, and worker sessions, lack the
session-management tools, so they cannot take over.

## Releases

There is no release yet.  The first is made with the pilot (public verification pages of GL26
and LP26), at a commit of `formalization` where `scripts/verify_all.sh --full` passes.  The
maintainer will split LP26 and GL26 into separate repositories once both are finished.
