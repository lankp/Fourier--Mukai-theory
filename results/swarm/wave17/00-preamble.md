# Wave 17: preamble

Read `CLAUDE.md` first (principle 7), then [`../WORKERS.md`](../WORKERS.md) (set-up, AxiomMath,
code, pins and renames, git, report) and `results/swarm/ORCHESTRATOR.md`, instruction 9.

Every numbered result of GL26 and LP26 is proved, and `scripts/verify_all.sh --full` passes
(`results/VERIFICATION_RUN.md`).  `FourierMukai/`, `WeakApprox/` and `Spaces/` follow Mathlib's
conventions; this wave brings `SpacesVerified/` to them.

Rules of this wave:

* One branch `wave17/<slug>` from the latest `formalization`; touch only the files your brief
  names, plus: import lines, `SpacesVerified/Audit.lean`, `StatementCheckVerified.lean`, and the
  docstrings and comments elsewhere in the tree that cite a name you rename (qualified names
  only, `scripts/apply_renames.py` without `--short` outside your files).  No `sorry`, no
  `axiom`.  Do not edit Markdown files: the orchestrator applies your table to them.
* **Names.** A name that carries a paper number (`lemma_6_5_unconditional`, `lemma_5_10_nonVacuity`,
  `proposition_6_8_mpr_of_theorem_1_3`, `Lemma32Statement`) is replaced by one built from the
  statement (Mathlib's naming conventions). Keep the convention already used in `SpacesVerified/`:
  the unconditional form of a `Spaces` declaration takes that declaration's descriptive name with
  the premise suffix (`_of_…`) replaced by `_unconditional`
  (`isOpen_FMLocus_fmLocus_and_preimage_eq_unconditional`); a non-vacuity lemma is
  `<name>_nonVacuity`. Names already built from the statement stay. Module (file) names are not
  changed in this wave.
* **Rename table**: `results/swarm/wave17/renames-<slug>.tsv` (`old<TAB>new`, fully qualified),
  applied with `scripts/apply_renames.py`.
* **Style**: line length 100, module docstrings with the standard sections, no linter warning
  in your files in the `lake build SpacesVerified` output.  Tags (`@[paper …]`, `@[stacks …]`)
  and the `**Lemma 6.5** (`lem:…`)` docstring heads stay exactly as they are.
* **Pins**: do not change a statement, a binder name or the order of universe variables of a
  pinned declaration (`StatementCheckVerified.lean`).  Before reporting, run
  `scripts/check_statements.sh --verified` on your branch and
  `python3 scripts/check_renames.py results/swarm/wave17/renames-<slug>.tsv <old> <new>` against
  `results/statement-baseline-verified.txt`; it must report that the baselines agree modulo your
  table.  You do not re-record a baseline: commit the new `--verified` output as
  `results/swarm/wave17/<slug>-verified-baseline.patch` (diff against the committed baseline).
* **Verification**: `scripts/verify_all.sh --full` on your branch (merge the latest
  `formalization` first).  `tags.py` must keep 0 untagged and 0 duplicate.
* Report at the end: the number of renames, files, the `verify_all --full` table, the
  `check_renames` line, anything you could not bring to the standard (with the reason).
* Do not call cloud-environment tools.  Nothing about accounts, plans or models goes into the
  repository, commit messages or reports.
