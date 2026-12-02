# wave14/gl26-section6-rest — GL26 Prop 6.15, Thm 6.16, Lemma 6.14 (Fable session)

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-section6-rest` from the
latest `formalization`.  Container: the `Spaces` build only.

## Targets, in order

1. **Proposition 6.15** (`prop:reflecting_bounded_pseudocoherence_perfectness`), all three parts:
   relative perfectness of `K ∈ D^b_coh(Y₁ ×_S Y₂)` over `Y₁` (resp. `Y₂`) is reflected by
   `L(t')^*` for (1) `t` faithfully flat, (2) all field points `Spec k → S`, (3) one representative
   of each closed point of `|S|`.  Uses Lemma 6.13 (`TrivialFibre.lean`, proved), Lemma 6.12 and the
   relative-perfectness locality of `Spaces/RelPerfect/`.
2. **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`): the
   equivalence of its five conditions, from Prop 6.15 and the quasi-affine base change of
   `Spaces/RelPerfect/QuasiAffine.lean`.
3. **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`), factorized:
   GL26's proof uses Corollary 1.4 (`cor:preservation`, open); take it as one hypothesis whose type
   is a `def Corollary14Statement : Prop` rendering GL26 Cor 1.4 exactly (grep first: reuse if it
   exists).

If a step needs an AxiomMath theorem outside the `Spaces` closure, make it a tagged input
(`Inputs.lean`, verbatim) and report it; if a step needs the full build, report at once and take
the next target.

## Files

`Spaces/Dbcoh/` (new modules `Reflecting.lean`, `Theorem616.lean`, `Lemma614.lean`, plus
`Inputs.lean` and `NonVacuity.lean` additions), `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
