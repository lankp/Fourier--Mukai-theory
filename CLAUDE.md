# Instructions for agents working in this repository

Read by every Claude session that works here.  `README.md` is the public summary; this file
holds the working rules; `results/swarm/ORCHESTRATOR.md` holds the orchestrator's procedures.
If they disagree, fix the one that is out of date and say so in the commit message.

## What the project is

**Goal now: formalize GL26 in Lean 4**, as stated, over algebraic spaces: Guisado Villalgordo–Lank,
*Relative Fourier–Mukai theory for algebraic spaces* (arXiv:2609.01298; the target is the current
manuscript in `manuscripts/GL26/`).

**Long-term nature of the repository** (maintainer, 2 December 2026): an open-source textbook on
Fourier–Mukai theory and its applications, in the manner of the Stacks Project and Kerodon, at
`fouriermukai.github.io`.  Its parts:
* chapters (to be decided) whose results are text and LaTeX, each linked to its Lean code;
* a public Lean package (dependencies: Mathlib and AxiomMath's Stacks Project only) that others
  can use to formalize and verify their own work;
* verification pages for preprints (GL26, LP26, ...), and a record of what of the literature is
  formalized (past, present and future);
* feedback by a blueprint (as AxiomMath's), pull requests, or an e-mail link, not by comments on
  the site.
So every result of a source carries a tag (principle 7), and the site, `COVERAGE.md` and
`TODO.md` are generated from the tags.  Whether parts go to Mathlib is open.  The design of the
textbook is in progress; until it is recorded here, work continues on GL26 as below.

**Dependencies: only Mathlib and AxiomMath's Stacks Project** (`results/STACKS_POLICY.md`).
Everything else GL26 needs is proved here.  Results formalized along the way (LP26, which is
complete; parts of Neeman's work; Lank 2026c Prop 1.4; Stacks tags missing from AxiomMath; ...)
are listed in `README.md`, "Also formalized along the way" (the master list of items
formalized from the literature beyond GL26).

`results/COVERAGE.md` lists every numbered result with its status; `results/TODO.md` (generated)
lists what is left.  Start there.  The abstract interfaces and affine models of the older layers
(`FourierMukai/Paper/`, `FourierMukai/Scheme/`) are not the target: a result proved only there
is recorded as such.

**Deadline** (maintainer, 30 November 2026): GL26 fully formalized before the end of December
2026.  Plan waves backwards from it (`results/SWARM.md`, "Timeline").

**Stage** (3 December 2026): GL26 and LP26 are fully formalized: every numbered result has a
declaration with the statement as printed, proved along the manuscript's route and tagged,
including the finite tor-dimension clauses of Lemmas 2.21, 2.23, 2.24 (through Neeman's
Theorem 6.10).  Next: the end-to-end verification of the result, Mathlib's conventions for the
remaining directories, then the pilot (public verification and tags of GL26 and LP26;
`results/SWARM.md`, "Current state").

## Working principles (maintainer, 30 November 2026)

1. **Waves target direct tasks.**  Each task is a named list of GL26 results (number and TeX
   label) with the files it may touch.  No exploratory or open-ended tasks; a task that finds its
   target blocked reports the precise obstacle at once and takes the next result.
2. **Nothing is assumed except the dependencies.**  Whatever a proof needs that Mathlib and
   AxiomMath lack is formalized here, whatever its source: a step GL26 leaves to the reader, a
   Stacks tag missing from AxiomMath, a result of another paper (Neeman, Lipman, ILN, Letz,
   Lank, ...).  Formalize what GL26 needs of it, for algebraic spaces only, citing the source in
   the docstring.  Every item pulled from the literature beyond GL26 is recorded in the master
   list of such items, `README.md`, "Also formalized along the way".
3. **Ask.**  If a step of the manuscript is unclear, a statement looks wrong, or two readings
   are possible, send the precise question to the orchestrator, who asks the maintainer (an
   author).  Do not guess and do not silently change a statement.  An answer is applied in the
   brief of the task and in the docstrings it affects; no separate record is kept.
4. **Decide effectively and efficiently.**  Check first whether the needed AxiomMath results
   are in the `Spaces` closure; route work to the session that already has the right build;
   prefer the shortest correct route; report a dead end quickly instead of working around it.
5. **Clean code and architecture.**  One directory per topic, small modules, no duplicated
   definitions or inputs (reuse, do not redefine), no dead code, no scratch files, docstrings
   that state the result.  Refactor duplication when found.

6. **Write for publication.**  The repository will become open source, with a site modelled
   on the Stacks Project (https://stacks.math.columbia.edu/) and AxiomMath's
   (https://stacks.axiommath.ai/).  So: every result keeps a stable identifier (paper number
   and TeX label in its docstring, checked against the manuscript), docstrings read as
   mathematics for a human reader, names are descriptive, and `COVERAGE.md` stays an exact map
   from results to declarations.
7. **Mathlib's conventions and tags** (maintainer, 2 December 2026).  The code keeps Mathlib's
   conventions of naming and style, and new code is written to them from the start:
   * *naming*: Mathlib's naming conventions (descriptive `snake_case` theorem names built from
     the statement, `UpperCamelCase` structures and classes, `lowerCamelCase` definitions); a
     name that only carries a paper number (`lemma_9_1`, `theorem_1_7_unconditional`) is
     replaced by a descriptive one;
   * *style*: Mathlib's style guide (line length 100, module docstrings with the standard
     sections, `variable` blocks, focused tactic proofs, no non-terminal `simp`, no linter
     warnings, `simp`/`ext`/`reassoc` attributes where Mathlib would put them);
   * *generality*: where it comes for free (no unused hypothesis; what duplicates Mathlib or
     AxiomMath is replaced by it).  A statement is not generalized for its own sake, and hard
     rule 3 decides the form of a numbered result.
   **Tags.**  Every result of a source is tagged on its declaration, as Mathlib tags Stacks
   results (`@[stacks 09IT]`):
   * `@[paper GL26 "lem:left_adjoint"]`, optionally with a third string for a part or a variant
     (`"(2)"`, `"general form"`).  The tag of a result is `<key>:<TeX label>`
     (`GL26:lem:left_adjoint`); a source without TeX labels is tagged by number
     (`@[paper ST01 "2.10"]`).  Exactly one declaration per tag (and part) is the statement as
     printed; more general forms carry the same tag with the variant string;
   * the sources are registered in `sources.toml` (key, authors, title, arXiv identifier, DOI,
     zbMATH number, the version formalized, the path of its TeX if it is in `manuscripts/`);
   * `scripts/tags.py` lists the tags of the built libraries, checks them against the labels of
     the manuscripts (every numbered result has its declaration; no tag without a label), and
     generates the tables; numbers are read from the manuscripts, never typed;
   * there are no alias modules by paper number.
   Safeguards: a renamed pin is re-recorded by the orchestrator only after
   `scripts/check_renames.py` shows that the new baseline equals the old one under the old → new
   substitution of the task; declarations stay in `RelativeFM` (and its sub-namespaces).

## Manuscripts

`manuscripts/GL26/` and `manuscripts/LP26/` (`main.tex`, `mainbib.bib`; a `main.pdf` only when the
maintainer supplies one for that version); LaTeX written
for the papers follows `manuscripts/LATEX_CONVENTIONS.md`.  Read the
statements there; cite results by number **and** TeX label (labels are stable).  Do not edit
them: only the orchestrator replaces them with a version from the maintainer, then re-checks
`COVERAGE.md` against the new numbering.

## Building

Lean `v4.35.0`, Mathlib `v4.35.0`, AxiomMath/Stacks `f56a316` (pinned).

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get                      # Mathlib oleans
lake build                              # FourierMukai, WeakApprox, StatementCheck
lake build Spaces                       # ~6 700 AxiomMath modules, more than an hour the first time
scripts/check_statements.sh             # pinned statements (also --spaces, --verified)
scripts/verify_all.sh                   # the seven steps below end to end, with Spaces (--help)
scripts/verify_all.sh --full            # also SpacesVerified: the verifier, on the full build
```

* `Spaces` imports only the AxiomMath modules of `scripts/axiommath/spaces-imports.txt`, whose
  closure must not contain `MilnorPatching.Relative`.  An AxiomMath theorem outside the closure
  is a tagged input (`def …Input : Prop`: tag, AxiomMath name, statement verbatim) in the task's
  `Inputs.lean`.
* `SpacesVerified` discharges the inputs and holds what can only be proved with the full
  AxiomMath build (~14 700 modules, ~12 h, 16 GB + 16 GB swap).  Only sessions that keep that
  build run it (the persistent verifier; a task whose brief says so).
* After a container restart (`uptime`) the build needs swap and `vm.max_map_count=262144`, else
  imports fail with "failed to read file ...olean".  A session-start hook in
  `.claude/settings.json` restores both; if a build still fails that way, run `swapon
  /home/user/.swapfile; sysctl -w vm.max_map_count=262144` by hand.  One heavy build at a time
  per container.
* Do not override `autoImplicit`, `relaxedAutoImplicit`, `maxSynthPendingDepth` in a file.

## Hard rules

1. **No `sorry`, no `axiom`.**  Unfinished proofs are not committed.  An open target is a
   `def …Statement : Prop` or a row of `COVERAGE.md`.
2. **Nothing is assumed** beyond Mathlib and AxiomMath.  No named hypothesis that is not an
   AxiomMath theorem; no result of a paper as a premise.  The named hypotheses left in the older
   layers (`results/ASSUMPTIONS.md`, `results/OPEN_INPUTS.md`) are open items, not permitted
   inputs.
3. **The Lean follows the manuscripts, with no differences** (maintainer, 2 December 2026).
   Every numbered result has a declaration whose statement is the manuscript's (no `True`
   hypothesis, no rewording to fit what is available), proved along the manuscript's route (the
   same intermediate results, citing the same lemmas and tags, in the same form).  A more
   general form is a separate lemma, tagged as a variant, with the manuscript's statement as
   its corollary.  A documented difference is not an accepted end state: where the Lean cannot
   follow the text, the missing mathematics is formalized (principle 2), or the precise point
   is put to the maintainer, who may change the manuscript; until then the result is an open
   item of `results/TODO.md`.  A false rendering is refuted or removed, not kept.
4. **Pinned statements do not change.**  The baselines in `results/statement-baseline*.txt` are
   re-recorded only by the orchestrator, or by the verifier for additions only.
5. **Mathlib first, then AxiomMath.**  Reduce to what exists and say so in the docstring.
6. **Never write under `.github/workflows/`** (change `ci/ci.yml` and say so in the commit).
7. **Privacy.**  The maintainer's private material (scratchpad) is never committed or sent to
   a worker.  Nothing about the maintainer's account or plan goes into the repository, commit
   messages or briefs; state only the usage rules.

## Verification before anything is called proved

1. the module compiles from the repository root, exit 0;
2. no `error` in the output;
3. no `sorryAx`; axioms within `propext`, `Classical.choice`, `Quot.sound` (flatten wrapped
   `depends on axioms` lines first);
4. the proof is read, and the statement is read against the manuscript;
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable (an instance, or the
   zero object where meaningful).  Compactness is `RelativeWeakApprox.IsCompactAb`;
6. the whole library builds (`lake build`, and `lake build Spaces` for `Spaces` work);
7. the statement checks pass.

Report the outcome of each step; say which were skipped.

## Conventions for new files

* Header on four lines (`/-`, `Copyright (c) 2026 Formalization of Lank--Pauwels.`,
  `Released under Apache 2.0 license as described in the file LICENSE.`, `-/`), imports, then a module docstring naming the
  paper, result number and TeX label, what is proved, what is used, and any deviation.
* Namespace `RelativeFM` (sub-namespace per topic).  Each rendered result has a docstring
  beginning `**Lemma 7.4** (`lem:morph_adj`)`, with the label checked in the manuscript.
  The result carries its tag (principle 7); a more general form carries the same tag with a
  variant string.
* Add the module to its root import file and an `#print axioms` line to the library's
  `Audit.lean`; pin headline results in the matching `StatementCheck*.lean`.

## Git and the swarm (no pull requests)

* The integration branch is `formalization`.  Only the orchestrator pushes to it, after the
  seven steps on the merged tree; no force-push.
* A worker works on one branch `wave<N>/<slug>` from the latest `formalization`, touches only
  the files its brief names (plus import lines, audits, `spaces-imports.txt`), pushes verified
  pieces as it goes (`git -c push.negotiate=true push -u origin <branch>`), merges
  `formalization` before a push that touches a baseline, and ends with a report: results
  (number + label), files, axioms, the seven steps, deviations, open points.  It does not edit
  `COVERAGE.md` or `manuscripts/`.
* The orchestrator, on each report: merges, verifies, reads statements against the manuscript,
  updates `COVERAGE.md` by TeX label (`scripts/coverage_row.py`), regenerates `TODO.md`
  (`scripts/todo.py`) and `PROGRESS.md` (`scripts/progress.py`), updates `SWARM.md` and
  `README.md`, pushes, and gives the worker its next direct task or archives it.
  `python3 scripts/check_docs.py` must report no problem.
* **Differences.**  At the end of a task no `Deviation (statement):` or `Deviation (proof):`
  paragraph remains in its docstrings (hard rule 3).  While work is in progress, a difference
  that is not yet removed is one paragraph of the docstring, in a form an author can act on
  (the paper's version, the Lean version, what is missing), is named in the worker's report,
  and is listed by the orchestrator in `results/TODO.md`.
* **Usage** (maintainer, 30 November 2026: no limit in the five-hour window for now).
  At most six sessions work at once, the persistent verifier included; Opus by default, Fable
  for the hardest proofs or when the maintainer says so.  No extra usage: a session stopped by
  a limit waits, and the orchestrator resumes every stopped session after the reset without
  waiting for the maintainer.  Push and merge carefully: every merge is verified first.
* **Handoff.**  Whatever the orchestrator keeps outside the repository is listed in
  `results/swarm/HANDOFF.md`; a new orchestrator reads it first, then `ORCHESTRATOR.md` and
  `results/SWARM.md`.
* Cleanliness: before a new wave, every Markdown file matches the merged tree, finished briefs
  move to `results/swarm/archive/`, and finished workers are archived (the persistent verifier
  and sessions keeping the full build stay).
