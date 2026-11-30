## Your task: `wave14/gl26-section11` (Opus, effort: high)

Direct tasks, GL26 §11 (Elliptic fibrations), over algebraic spaces (AxiomMath theorems as tagged
inputs only), started early because §11 needs new definitions:

1. **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`): for `f : Y → X` proper flat and
   `T → X` affine (Noetherian spaces), `L(t')^* 𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}`.  Its proof uses no other GL26
   result.
2. **The definitions Theorem 1.7 needs** (`thm:elliptic_fibration_autoequivalence`, §11): elliptic
   `X`-fibration, Gorenstein morphisms and the genus of fibres, over algebraic spaces, as in the
   manuscript's §11 and its sources; reuse AxiomMath's definitions where they exist (check the
   closure).  Then state Theorem 1.7 over spaces in `Spaces/Statements/` style
   (`def theorem_1_7SpacesStatement : Prop`), with a non-vacuity example for the hypotheses.
3. **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) in factorized form: it needs Corollary 1.4
   (in progress elsewhere); state it as a premise and prove the rest.

Read `CLAUDE.md` first.  Statements and proofs: `manuscripts/GL26/main.tex` §11.  Files:
`Spaces/Elliptic/` (new; own `Inputs.lean`, `NonVacuity.lean`), import lines, audits,
`scripts/axiommath/spaces-imports.txt`.  Check the closure first; report at once anything the
definitions need from outside it.  Seven verification steps; `lake build Spaces`; both statement
checks.
