# Task `wave15/mathlib-prelim`: Mathlib standards for `FourierMukai/Prelim/`

Principle 7 of `CLAUDE.md`, procedure 16 of `ORCHESTRATOR.md`, checklist of
`results/swarm/wave15/STANDARDS_NOTES.md`.  Full standards (naming, generality, style).

Scope: the 21 files of `FourierMukai/Prelim/` (mates and their calculus, the 2-categories of
categories with translation and of triangulated categories, adjunction units, generation,
compactness, GL26 Lemmas 2.1, 2.4, 2.5, Stacks 09SN, Neeman's Theorem 5.1).

1. Rename table `results/swarm/wave15/renames/Prelim.tsv`; apply it through the whole tree with
   `scripts/apply_renames.py` (`FourierMukai/`, `WeakApprox/`, `Spaces/`, `SpacesVerified/`,
   `StatementCheck*.lean`, audits, docstrings).  List every name that occurs in
   `SpacesVerified/` for the verifier session; do not build `SpacesVerified`.
2. Generality and duplication: state each lemma in the generality its proof gives; replace by
   Mathlib what Mathlib has (in particular `CategoryTheory.Adjunction` mates/conjugates and
   `Bicategory` adjunctions: say for each of our mates lemmas whether Mathlib has it, and under
   what name).  Merge duplicated files where two treat the same notion.
3. The manuscript: GL26 §7.1 (`sec:mates`) and Appendix B are proved here.  Hard rule 3
   applies: each numbered result of §7.1 and Appendix B has a declaration with the
   manuscript's statement, proved along the manuscript's route, and an entry in
   `FourierMukai/Index/GL26.lean` (`alias GL26.lemma_7_4 := …`).  Coordinate with
   `wave15/roundtrip-7-12-app` only through the orchestrator: that task does not touch
   `FourierMukai/Prelim/`.
4. Style: the four-line header, `universe v u`, module docstrings with the standard sections,
   no linter warning in these files, `#lint` clean.
5. Mark what could go to Mathlib as it stands (one list in your report: declaration, where it
   would live in Mathlib).

Pins: produce the new `results/statement-baseline*.txt` in your branch and report the output of
`scripts/check_renames.py` (with `--allow-new` only for added pins); list generalized pins
separately with old and new statement.  Report as in the preamble, with the `COVERAGE.md` rows
to change.
