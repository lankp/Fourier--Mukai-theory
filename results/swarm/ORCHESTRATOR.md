# Orchestrator handoff

**Project** (maintainer, 30 November 2026): the goal is GL26, formalized over algebraic spaces from
Mathlib and AxiomMath's Stacks Project only; LP26 is complete (tag `lp26-complete`).  Working
principles are in `CLAUDE.md`: waves of direct tasks (named results, named files); nothing is
assumed except the dependencies, anything lacking is formalized here, and items pulled from the
literature beyond GL26 are recorded in the master list (README, "Also formalized along the way");
questions go to the maintainer and answers are applied in briefs and docstrings; decide quickly and route work to
the session that has the right build; keep code and architecture clean.
**Continuous orchestration** (maintainer, 30 November 2026): the swarm runs without pause until a
usage limit stops it; after a reset, resume every session at once.
The repository will become open source with a site modelled on stacks.math.columbia.edu and
stacks.axiommath.ai (maintainer, 30 November 2026): keep labels, docstrings and `COVERAGE.md` exact.


**Builds and workers** (maintainer, 28 November 2026: quality, accuracy and speed first).
* *Full build kept, not rebuilt.*  Only sessions that already hold the complete AxiomMath build do
  `SpacesVerified` work: the persistent verifier `session_0111iGd9FCbVBJSawK1bbwZN` (and a second
  one when another full-build worker finishes).  They are not archived between tasks; each new
  task compiles only new modules (minutes, not 12 h).  GitHub releases are not writable from
  these sessions, so the build cannot be shared any other way.
* *The orchestrator runs only light checks* (`lake build Spaces`, `lake build`, the Mathlib and
  Spaces statement checks, the Spaces audit), one at a time.  It does not keep a local
  `SpacesVerified` build: hourly container restarts kill it and it competes with merge checks for
  memory.  For `SpacesVerified` branches the verifier's full build is the check of record.
* *Warm workers.*  A finished worker holds the `Spaces` build (~4 700 AxiomMath modules, 1–2 h
  to build).  Instead of archiving it, the orchestrator gives it the next task in its area (a
  new brief, same session, new branch); this counts as closing its previous task.  Workers that
  are not reused are archived as before.
* *Route by closure first.*  Each brief asks the worker to check, before writing proofs, whether
  the AxiomMath results it needs lie inside the `Spaces` closure
  (`scripts/axiommath/built.py`, `MilnorPatching.Relative`).  A task that needs results outside
  it goes to a full-build session from the start.

**Models** (maintainer, 28 November 2026): Opus, high effort, by default; Fable (`claude-fable-5-2`) for the hardest proof tasks (trial in wave 12: the most complete and careful result, about twice the cost).

**Pre-approved session tools** (maintainer, 28 November 2026): `.claude/settings.json` allows
`send_message`, `archive_session`, `update_trigger` and `create_session` of the
claude-code-remote server without a prompt, so the hourly checks message, archive and launch
workers while the maintainer is away.

Current orchestrator session: `session_0111iGd9QDKToChKA2B4cz5n`

(A session that takes over replaces this id with its own, in a commit of its own.)

Read this if you are a Claude session taking over as the **orchestrator** of the
swarm that formalizes GL26 and LP26 in this repository (for example because the
previous orchestrator session ended).  Together with `CLAUDE.md`,
`results/SWARM.md`, `results/COVERAGE.md` and `results/ASSUMPTIONS.md` it is
everything you need; the previous orchestrator's conversation is not available
to you.

## Who decides what

* **Maintainer**: Pat Lank (GitHub `lankp`), an author of both papers.  The
  maintainer's standing instructions are below; follow them without asking again.
* **Orchestrator** (you): plans waves, launches worker sessions, verifies and
  merges their branches into `formalization`, keeps the documentation current.
* **Workers**: one cloud session per task, branch `wave<N>/<slug>`, no PRs.

## Standing instructions from the maintainer

1. Make all changes, edits and commits as needed; push directly to
   `formalization` (no pull requests), but only after the seven verification steps
   of `CLAUDE.md` pass on the merge result.
2. **Update `README.md` after every wave** (counts, Status table, "What is proved"
   tables, "What is open", Layout), together with `results/COVERAGE.md`,
   `results/SWARM.md`, `results/ASSUMPTIONS.md`, `results/archive/SCHEMES.md` as relevant.
3. **Archive every worker session of a wave once it is merged, before the next
   wave is launched.**
4. Prepare the next wave when the current one nears completion, and **launch it as soon as
   the current wave is closed** (maintainer, 26 November 2026): its tasks come from the top
   of `results/TODO.md` (`python3 scripts/todo.py` after updating `COVERAGE.md`), LP26
   before GL26; continue until `TODO.md` is empty.  **Each task's model and effort are in the wave plan** (CLAUDE.md, "Model and effort per
   task"; record measured outcome and cost in the SWARM log to adjust them).  **Before launching, archive** every worker session of the
   completed wave and record it in `SWARM.md` (maintainer, 27 November 2026), **and clean up**: every
   Markdown file updated to the merged tree, superseded files archived, generated files
   regenerated, `python3 scripts/check_docs.py` clean (CLAUDE.md, "Cleanliness first").  **If the 5-hour
   usage limit is near (status `allowed_warning`, or the window is already
   heavily used), do not launch; schedule the launch (`send_later`) for just
   after the next reset.**  Run at most **six** working sessions at a time, the persistent verifier included (maintainer, 30 November 2026: no limit in the five-hour window for now; it was four from 29 November after seven workers reached the five-hour limit).  **Balance usage and productivity** (maintainer, 28 November 2026): keep at most six sessions
   working; a new task goes first to a finished (warm) worker, and a new session is started
   only when no warm worker fits; Opus for every task; Fable may be used for the hardest proofs or when the maintainer says so; on
   `allowed_warning` start no new task and ask the running ones to finish their current piece, commit
   and wait, then resume them after the reset; launch a new task only when status is `allowed` and a
   slot of the six is free; record each task's cost (`get_session` `usage.cost_usd`) in its SWARM row when it closes,
   and drop a model or task shape that costs much for little.  **No extra usage** (maintainer, 28 November 2026): the swarm uses no extra usage.  If any session's `get_session` shows `rate_limit_info.isUsingOverage: true`
   (or status `rejected`), start nothing, ask the running workers to commit and pause, and tell the
   maintainer; resume after the reset.  (`usage.cost_usd` is an API-price estimate, not a charge.)  A session that reaches a limit stops and waits; after the reset, ask each stopped worker to continue.  **Resume after every reset** (maintainer, 29 November 2026): whenever a session
   stops on the usage limit, the orchestrator schedules itself (`send_later`, at the reset time in
   the error message plus three minutes) to resume, and at that time, without waiting for the
   maintainer, asks each stopped worker to continue from its branch and continues its own work.
   The two-hourly check does the same for any session it finds stopped on the limit.
5. If the orchestrator session ends, a new orchestrator session continues.  An
   automatic successor is **not** possible: sessions started by a scheduled task,
   and worker sessions, do not get the session-management tools (`get_session`,
   `create_session`, `send_message`, `add_repo`), which was tested on 26 November
   2026.  So a new orchestrator is a session **the maintainer starts** on this
   repository with the message *"Take over as orchestrator: follow
   results/swarm/ORCHESTRATOR.md."*  That session replaces the id at the top of
   this file with its own (get_session with no argument), commits, and continues.
   The running orchestrator survives usage-limit stops and worker restarts on its
   own: scheduled messages (`send_later`) into it resume it after the reset.
6. **The manuscripts are in the repository** (`manuscripts/GL26/`, `manuscripts/LP26/`;
   maintainer, 27 November 2026), freely readable by every worker.  When the maintainer sends a
   new version, commit it there (only the orchestrator replaces these files) and re-check
   `results/COVERAGE.md` against its numbering.
7. GL26 is correct as stated in the current manuscript (the maintainer confirmed,
   for example, that Lemma B.10's displayed "(G,ζ) ⊣ (F,ξ)" is a typo for
   "(F,ξ) ⊣ (G,ζ)").  A Lean rendering that turns out false or vacuous is refuted
   in the tree; it does not mean the paper is wrong.

8. **Full generality** (26 November 2026): "focus the entire repo on proving
   results in their full generality as stated in GL26 and LP26 (LaTeX files, not on
   arXiv; algebraic spaces)."  Plan waves towards the geometric statements over
   algebraic spaces, built on AxiomMath/Stacks as a Lake dependency; see
   `results/archive/SWARM-waves1-9.md`, "Direction".  Affine-model and interface-only work is done
   only where it feeds that.
9. **Neeman's affine weak approximability is to be proved, not assumed**
   (26 November 2026, for the next wave): LP26 is addressed with Neeman's weak
   approximability for affine schemes with support (Neeman 2024, Thm 3.2(iv), affine
   case `D_qc,V(I)(Spec A)`, `I` finitely generated) formalized and verified.  See
   `results/archive/SWARM-waves1-9.md`, "Wave 5".

10. **Neeman 2024, Theorem 3.2 is not assumed** (26 November 2026): "the goal should
   include not assuming Neeman … Theorem 3.2 … compact implies perfect …  We should
   only formalize/verify what is needed from loc. cit. in this project."  CLAUDE.md
   rule 2 now allows AxiomMath/Stacks only; every remaining Neeman input is an open
   item.

11. **Only AxiomMath/Stacks is assumed** (26 November 2026): "The goal: to only
   assume Axiom's Stacks Project, every other result in GL26 and LP26 needed is from
   mathlib and proved on as needed basis."  Every named non-Stacks input in the tree
   is an open item; plan waves to prove or delete them, and report results that
   still take one as conditional.

12. **Worker effort** (26 November 2026, maintainer approved): launch workers that
   write or repair Lean proofs with `effort: "high"`, and reading, triage, mapping,
   documentation and mechanical refactor/prune workers with `effort: "medium"`
   (`create_session` parameter `effort`).  Applies to every future wave.

13. **Public progress page**: regenerate `results/PROGRESS.md` with
   `python3 scripts/progress.py` and `python3 scripts/todo.py` whenever a wave closes (and after any merge that
   changes `COVERAGE.md`, the baseline or the SWARM log); commit it with the docs.

14. **Deviations** (maintainer, 1 December 2026): each deviation is a paragraph of the result's
   docstring (`Deviation (statement|proof|stronger):`), named in the worker's report.  The
   generated ledger `results/DEVIATIONS.md` (deleted) was replaced on 1 December 2026, at the
   maintainer's request, by the hand-written `results/SUGGESTIONS.md` (what can be improved in
   the manuscripts, with replacement LaTeX).  When a wave session ends, check that the docstrings
   of its results are current and add what is new to that file.

15. **Manuscript round trip** (maintainer, 1 December 2026).  When the maintainer sends a revised
   manuscript: (a) replace `manuscripts/<paper>/` in one commit; (b) diff the labels and the
   statements against the previous version (`git diff` on `main.tex`), and list every result
   whose number, label, statement or proof route changed; (c) re-check `results/COVERAGE.md`
   by label, renumber, and correct the numbers in docstrings (`scripts/check_docs.py`);
   (d) for each changed statement, give a direct task: adapt the Lean statement and proof,
   keep the old declaration only if another result still uses it, re-pin (the orchestrator
   re-records a changed pin and says so in the commit); (e) remove the entries of `results/SUGGESTIONS.md` and the deviation paragraphs
   the new version resolves;
   (f) run `scripts/verify_all.sh` again on the result.  A revised section is treated the
   same way: its new machinery is formalized first, then the results that depend on it are
   re-proved on it, and nothing downstream is merged until the pins of the results that cite
   the section are identical or deliberately re-recorded.

16. **Mathlib standards** (maintainer, 1 December 2026; scope settled 2 December 2026;
   `CLAUDE.md`, principle 7).  Full standards for the Mathlib-only layers; naming and style for
   the AxiomMath-based layers.  Organize it as direct tasks, one directory per task, each with:
   the rename table `results/swarm/wave15/renames/<dir>.tsv` (old name, new name, one per
   line), the hypotheses to drop or weaken, the general lemmas to move out, and the linter to
   pass (`lake build` without warnings in the files of the task).  Each task adds the index
   entries of its numbered results to `Index/GL26.lean` or `Index/LP26.lean`.  Renames go
   through the whole tree in one commit per directory (`COVERAGE.md`, pins, docstrings,
   audits).  Before re-recording a pin: `python3 scripts/check_renames.py <tsv> <old baseline>
   <new baseline>` must report that the baselines agree modulo the table; a generalized
   statement is listed by the worker and re-pinned by hand after reading.  Merge one directory
   at a time through `staging/orchestrator`, and rerun `scripts/verify_all.sh` at the end.
   Order: the pilot (`FourierMukai/SphericalTwist/`, which also writes the script and the
   index scaffolding), then `FourierMukai/Prelim/`, the other Mathlib-only directories, and
   last `Spaces/` and `SpacesVerified/` directory by directory, after the round-trip audit
   of that directory is merged.

## Infrastructure

* Repository: `lankp/Fourier--Mukai-theory` (lower-case alias
  `lankp/fourier--mukai-theory`), integration branch `formalization`.  In a new
  session: `add_repo` (owner `lankp`, repo `Fourier--Mukai-theory`, access
  `push`), then clone as it instructs.
* Cloud environment: `fourier--mukai-theory`, id `env_018GWtxMGwCU3sde5wadUMxL`.
  Its network allows GitHub release downloads, `releases.lean-lang.org`,
  `lakecache.blob.core.windows.net`, `cache.mathlib.org` (Mathlib v4.35.0 serves its olean cache there; added 26 Nov 2026) and `arxiv.org`; its setup script installs
  elan, Lean 4.33.1 and Mathlib's cache for a checkout named
  `Fourier--Mukai-theory` or `fourier--mukai-theory`.  If `lean` is missing, use
  the install commands in `results/swarm/archive/wave4/00-preamble.md`.  Do not call
  `elan toolchain install` (refused by the proxy).
* Launching a worker: `create_session` with `environment_id`
  `env_018GWtxMGwCU3sde5wadUMxL`, `source_url`
  `https://github.com/lankp/Fourier--Mukai-theory`, `source_revision`
  `formalization`, tags `fm-swarm` and `fm-wave<N>`, and a short prompt pointing
  to `results/swarm/wave<N>/00-preamble.md` and `results/swarm/wave<N>/<task>.md`
  (see the wave-3 and wave-4 launches in `results/SWARM.md`), plus any manuscript
  excerpt the task needs.  Tell workers not to call cloud-environment tools.
* Verifying a branch: `scripts/swarm/verify_branch.sh wave<N>/<slug>`.  It merges
  the branch onto `origin/formalization` locally, resolves import/audit-line
  conflicts by keeping both sides, and runs build, single-file compiles, the
  axiom audit and the statement check.  Then **you** do steps 4 and 5 by hand:
  read each headline statement against the manuscript, and check that every
  hypothesis-carrying notion is satisfiable.  Record the result in
  `results/COVERAGE.md` and the log in `results/SWARM.md`, then push with
  `git -c push.negotiate=true push origin HEAD:formalization` (fast-forward only).
* Watching for pushes: a `Monitor` on `git ls-remote origin 'refs/heads/wave<N>*'`.
* Workers stopped by the usage limit: send them a message to continue once the
  window has reset.

## Lessons that cost something to learn

* The `Type`-valued compactness `RelativeFM.IsCompact` is uninhabited; compactness
  is `RelativeWeakApprox.IsCompactAb` (`Prelim/CompactnessAudit.lean`).
* `StacksInterface.KoszulScalarSupportInput` is false for every nonzero ring
  (`Scheme/KoszulInputs.lean`); wave 4 repairs the endpoints that used it.
* Always check non-vacuity yourself; workers' reports have twice been right about
  everything except whether the hypotheses can hold.
* Merge conflicts in `FourierMukai.lean`, `FourierMukai/Audit.lean` and
  `results/ASSUMPTIONS.md` are routine (parallel appends); keep both sides.
* Shallow clones may need `--depth=200` to find merge bases.

## Handoff

Read [`HANDOFF.md`](HANDOFF.md) first: what the previous orchestrator kept outside the
repository (background builds, scheduled tasks, uploads, local clones) and how to redo it.
Keep it current; private items reach a successor only by session message.  Before starting
any wave, read `HANDOFF.md` and the scratchpad and bring both up to date; before any handoff,
clean the scratchpad (CLAUDE.md, "Scratchpad").

## Current state

See [`HANDOFF.md`](HANDOFF.md) and `results/SWARM.md`, "State on 1 December 2026".  On
1 December 2026: every numbered result of GL26 and LP26 is proved; the end-to-end verification
passed on `f9422d0` (`results/VERIFICATION_RUN.md`).  On 2 December 2026 the maintainer's
revised GL26 was installed (numbers and labels unchanged) and wave 15 started: the round-trip
audit (procedure 15) and the Mathlib-standards pass (procedure 16); briefs in `wave15/`.

**Frozen refs**: the tag `lp26-complete` (`04630ee`) marks LP26 complete.  The
maintainer will split LP26 and GL26 into separate repositories once both are finished.
