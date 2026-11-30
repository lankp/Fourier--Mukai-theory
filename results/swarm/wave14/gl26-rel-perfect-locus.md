# wave14/gl26-rel-perfect-locus — cleanup, Lemma 9.5 / Prop 9.6, Cor 6.18, Prop 12.8

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-rel-perfect-locus` from the
latest `formalization`.  Container: the `Spaces` build only.

## Targets, in order

0. **Cleanup** (from the `gl26-prop62-converse` report, no statement change):
   * §5 must not import §9: move `tensorQcStructureIso`, `tensorQcMapIso`, `tensorQcRightMapIso`,
     `qcHomUpperTimesIso` from `Spaces/BaseChangeAdjoints/Transform.lean` to
     `Spaces/QuasiPerfectRest/`; unify `BaseChangeAdjoints.structureQc` with
     `QuasiPerfectRest.structureQcObj` (one definition).
   * One copy each of `dbqc_iff`, `dbqc_of_iso`, `dbqc_unitD` (`RelPerfect` / `Perfectness`).
1. **Lemma 9.5** (`lem:left_adjoint`) and **Proposition 9.6** (`prop:left_adjoint_pullback`) with
   the Theorem 5.18 premise discharged by `theorem_5_18` (`lemma_9_5`, and `prop_9_6_of` with one
   premise fewer), in `Transform.lean` or a module after it.
2. **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`, stated in
   `Spaces/Statements/Main.lean`): the quasi-affine case is `isRelPerfOver*_baseChangeKernel`; the
   general case by the étale-local step and Theorem 6.16.  With it Theorem 1.5
   (`introthm:base_change`) if it follows.
3. **Proposition 12.8** (`prop:relatively_perfect_locus`): openness of the relatively perfect
   locus; GL26's proof uses Lemma 6.7, Prop 3.12, Theorem 1.3 (premise `theorem_1_3Statement`
   until the verifier discharges `ClosedPointResidueStatement`), `lem:neeman2023cor5_10`,
   Lemma 2.8 (`lem:factor_residual_gerbes`), Stacks 03H4, 08IQ.

A premise is always a `def …Statement : Prop` rendering a GL26 result exactly (reuse existing ones:
grep first).  If a step needs the full build, report at once and take the next target.

## Status (30 Nov)

Done on `wave14/gl26-prop62-converse` (6007f0c): the move of the helper isos to
`Spaces/QuasiPerfectRest/TensorUnit.lean`, `lemma_9_5`, `prop_9_6_of_lemma_9_2`.  Left of target 0:
`structureQc` / `structureQcObj` and the `dbqc_*` duplicates.  `ClosedPointResidueStatement` is with the
verifier (item 15).

## Files

`Spaces/QuasiPerfectRest/`, `Spaces/BaseChangeAdjoints/`, `Spaces/RelPerfect/`,
`Spaces/Perfectness/`, `Spaces/Dbcoh/`, new `Spaces/Locus/` (Prop 12.8), `Spaces.lean`,
`Spaces/Audit.lean`, `scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
