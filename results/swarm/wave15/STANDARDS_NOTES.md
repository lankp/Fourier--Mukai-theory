# Mathlib-standards pass: notes from the pilot

Pilot: `FourierMukai/SphericalTwist/` (5 files, 1 153 lines before, 1 230 after; 350 lines added,
273 removed), task `wave15/mathlib-pilot`.  Result: 10 renames, 7 declarations removed in favour
of Mathlib, 8 statements generalized, 1 pin (unchanged up to the names of its universe
variables), 2 files touched outside the directory (`Spaces/Elliptic/`).

## What the pilot taught

* **Replacing what duplicates Mathlib is the expensive item.**  `EndLinear.lean` had its own
  spanning sets and linear independence for `Hom(U, F)` over `End(U)`; it is now Mathlib's
  `Module.finBasis` over `DivisionRing.ofIsUnitOrEqZero`.  Read the pinned Mathlib source first
  (`.lake/packages/mathlib`), not memory: `End X` is a structure there (`End.of`, `asHom`,
  `End.addEquiv`), and the module structure on the left did not exist (`moduleEndLeft` is new).
* **Generality comes from the `section`s.**  One section per set of assumptions (`HasShift` only;
  `HasZeroMorphisms`; `Preadditive`; `Pretriangulated`) removed every unused instance.  Shift
  functors are equivalences, so they preserve zero morphisms without `Additive`.
* **What "identical modulo renaming" excludes.**  Restating a hypothesis in Mathlib's vocabulary
  (`Module.Finite` for an explicit spanning set, `ObjectProperty.rightOrthogonal` for
  `∀ a : X i ⟶ F, a = 0`) is neither a renaming nor a generalization: not done; the two places
  are named in the module docstrings.
* **Pins.**  `#check @x` prints the universe variables as `u_1, u_2, …` in the order of
  declaration, so `universe v u` changes a pin by exchanging two names; binder names are part of
  a pin (do not rename the hypotheses of a pinned statement); line breaks move with the length
  of names.  `scripts/check_renames.py` compares entries (not lines), renumbers universe
  variables, and reports dot-notation tokens (`x.old` against `x.new`) that it accepts.
* **Short names.**  `scripts/apply_renames.py` rewrites qualified names in the whole tree; inside
  the directory use `--short` and read the diff; never `--short` elsewhere
  (`Spaces/Elliptic/DerivedSplitting.lean` has its own `shift_hom_eq_zero`).  The build finds
  what is left (`x.old_name`).
* **Names.**  Where names were already built from the statement there is little to rename; do
  not rename for its own sake.
* **Users outside the directory.**  A Mathlib-only directory can be used in `Spaces/`: `git grep`
  first; then `lake build Spaces` is part of the verification, and names used in
  `SpacesVerified/` go to the verifier.

## Linters

* `lake build` (lakefile options): `linter.style.longLine` fires on the one-line copyright header
  of every file (121 to 124 characters): use the header of the pilot files (three lines);
  `unusedSectionVars`; `linter.flexible` (no non-terminal `simp`).
* The environment linters (`docBlame`, `unusedArguments`, `simpNF`, …, 15 in all) do not run in
  `lake build`: copy the file to the scratchpad, append `#lint`, compile.
* Not a linter: Lake's warning "imports … designed for use with the module system" on every file.
  Turning the tree into `module`s is a decision for the whole repository (open point).

## Checklist for a directory

1. Branch; `git grep` the users of the directory (`Spaces/`, `SpacesVerified/`, pins, audits).
2. Per file: header; `universe v u` and `{C : Type u} [Category.{v} C]`; sections by assumptions;
   Mathlib search for each auxiliary lemma; no `erw`, no non-terminal `simp`;
   `attribute [reassoc (attr := simp)]` on structure fields that are equations of morphisms;
   module docstring with *Main definitions*, *Main results*, *Implementation notes*,
   *References*, *Tags* (source, numbers, labels, deviations and non-vacuity go under them);
   `lake build` without warnings in the file and `#lint` on a copy.
3. Rename table `results/swarm/wave15/renames/<dir>.tsv` (removed declarations as comments);
   `apply_renames.py` on the tree, `--short` on the directory, by hand for dot notation; build.
4. Tags (`@[paper KEY "label"]`, `FourierMukai/Tags/Attribute.lean`; number and label first in
   the docstring) and audit lines.
5. `lake build`, `lake build <Library>.Audit`, `lake build Spaces` if used there;
   `check_statements.sh --update` in the branch; `check_renames.py <tsv> <old> <new>`.
6. Report: table, removed declarations, generalizations (old and new statement), pins,
   `COVERAGE.md` rows, names for the verifier.

## Estimate

Pilot: about 75 minutes of session time for 1 153 lines, of which 25 minutes of builds, 20 for the
Mathlib replacement, 15 for the two scripts.  For a Mathlib-only directory with descriptive
names: 45 to 60 minutes per 1 000 lines plus builds; 15 to 20 minutes more per ad hoc piece
replaced by Mathlib; about twice that where names are paper numbers and pins change, since each
pin is read.  Scale: `FourierMukai/Prelim` 6 400 lines, `FourierMukai/Scheme` 40 000,
`WeakApprox` 9 500, `Spaces` 56 500, `SpacesVerified` 19 100.
