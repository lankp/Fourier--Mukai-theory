# wave14/gl26-lemma92 — GL26 Lemma 9.2 (relatively perfect case), Prop 9.3 in full

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-lemma92` from the latest
`formalization`.  Container: the `Spaces` build only.

## Targets, in order

1. **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`) for `E` relatively perfect (today
   proved for `E` perfect only, `Spaces/BaseChangeAdjoints/RelativeDual.lean`).  GL26's proof:
   Lemma 9.1 (`lemma_9_1_of`, with its two premises `EtaleChartBaseChange`, `AffineBaseChange`; the
   verifier and the `gl26-lemma515` session are discharging them), Lemma 5.7, Lemma 2.11, Lemma 2.22,
   Lemma A.7, Lemma 2.14.  Render the full statement as `Lemma92Statement` (the `gl26-section10`
   session uses it as the premise of Prop 10.11: agree on one def with it, in `RelativeDual.lean`) and
   prove it from the premises of Lemma 9.1.
2. **Proposition 9.3** (`prop:right_adjoint_pullback`) in full: `prop_9_3_of` with Lemma 9.2 and
   Prop 5.12 (proved) plugged in, and the "in particular" clauses; the clause at `t = 1` is
   `Proposition93KernelStatement` (`Corollary94.lean`), which needs Lemma 5.15: take
   `Reflexive.Lemma515Statement` as its only premise.
3. **Proposition 9.6** (`prop:left_adjoint_pullback`) with Lemma 9.2 plugged in
   (`prop_9_6_of_lemma_9_2`).

A premise is always a `def …Statement : Prop` rendering a GL26 result exactly (reuse, do not
redefine).  If a step needs the full build, report at once and take the next target.

## Files

`Spaces/BaseChangeAdjoints/`, `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
