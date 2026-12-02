# wave14/gl26-section12 — GL26 §12: Lemma 12.2, Thm 12.3, Cor 12.4, Thm 12.9, Thm 1.2

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-section12` from the latest
`formalization`.  Container: the `Spaces` build only.

## Targets, in order

1. **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`, stated in
   `Spaces/Statements/Main.lean`): Lemma 10.9, Lemma 6.14, Prop 6.15 (1), Prop 10.12 (all on
   `formalization`), Prop 10.11 (`prop:descent`, in progress in the `gl26-section10` session: take
   its `…Statement` def as a premise, agreeing on one def with that session).
2. **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): Lemma 12.2, Lemma 10.9,
   Lemma 2.9, Prop 9.3 (`prop_9_3_of`).
3. **Theorem 12.9** (`thm:fm_locus_weak_approx`) and **Theorem 1.2** (`thm:fm_locus`): Prop 12.8
   (`Spaces/Locus/Proposition128.lean`), Thm 6.16, Prop 6.15 (1), Thm 12.3, Cor 12.4.
4. **Corollary 12.4** (`cor:deform`) and **Corollary 12.5**
   (`cor:FM_partners_detects_surjectivity`): Cor 6.18, Prop 10.11, Thm 10.13 (premises where open),
   Stacks 0EMV, 09TF.

Each result is proved from `…Statement` premises for the GL26 results that are still open (reuse
existing defs; a result proved only in `SpacesVerified` enters as a `…Statement` with the binders
of its unconditional form).  If a step of a proof is unclear or looks wrong, send the precise
question at once.  If a step needs the full build, report and take the next target.

## Files

New `Spaces/Openness/` (§12), `Spaces/Locus/`, `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
