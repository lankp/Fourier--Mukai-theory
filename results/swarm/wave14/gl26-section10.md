# wave14/gl26-section10 — GL26 §10 and Cor 9.4 (Opus session, from gl26-prop512)

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-section10` from the latest
`formalization`.  Container: the `Spaces` build only.

## Targets, in order

1. **Lemma 10.9** (`lem:equivalences_induced`), over algebraic spaces (today only an interface
   field in `Scheme/Inputs.lean`); with it **Remark 2.6** (`rmk:equivalences_induced`) if it is the
   same content.
2. **Proposition 10.12** (`prop:ascending`): Lemma 10.9, Lemma 3.9 (`lem:pullback_compact_generator`,
   proved), Setup 2.20.
3. **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`): Lemmas 6.11,
   10.1, 10.2 (proved), Lemmas 7.4, 7.5 (categorical, proved), Prop 9.3 (`prop_9_3_of`, factorized).
   Factorized exactly as far as Prop 9.3 is.
4. **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): Cor 1.4
   (`Spaces/Dbcoh/Corollary14.lean`), Lemma 5.10, Prop 9.3.  Factorized on what is still open.
5. **Proposition 10.11** (`prop:descent`) and **Theorem 10.13** (`thm:descent_ascent`, stated in
   `Spaces/Statements/Main.lean`): from the above, Thm 6.16 (`Spaces/Dbcoh/Theorem616.lean`) and
   Lemma 2.18; factorized on what is open (Thm 1.3 through Thm 6.16 (5)⇒(1) until the
   `gl26-prop62-converse` session delivers it).

A premise is always a `def …Statement : Prop` rendering a GL26 result exactly (reuse existing ones:
grep first).  If a step needs the full build, report at once and take the next target.

## Files

`Spaces/BaseChangeAdjoints/` (§9), new `Spaces/DescentAscent/` (§10), `Spaces.lean`,
`Spaces/Audit.lean`, `scripts/axiommath/spaces-imports.txt` if needed.

## Report

Results (number + label), exact statements, files, axioms, the seven steps, deviations, open
points.  Do not edit `COVERAGE.md`.
