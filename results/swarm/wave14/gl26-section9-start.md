## Your task: `wave14/gl26-section9-start` (Fable, effort: high; warm worker)

Direct tasks, GL26 §9 (Base change for adjoints), over algebraic spaces (AxiomMath theorems as
tagged inputs only):

1. **Lemma 9.1** (`lem:base_change_relative_formula`): uses Lemmas 2.22 (`lem:neeman187`), 2.23
   (`lem:neeman188`; proved on `D^+_qc` for étale/open base change, `SpacesVerified/Duality/`), 2.19,
   7.17-type pasting (`lem:upper_star_upper_cross_pastes_horizontally`; your `Spaces/Mates/`), and
   `lem:zero_object_via_covers`.  Where 2.23 is only available on `D^+` or for étale maps, state the
   exact form used and, if the lemma needs more, state that part as an explicit premise.
2. **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): uses 9.1, 2.16, 2.11, 2.22, 5.14 (all in
   the tree).
3. Then, as far as the inputs allow: **Proposition 9.3** (`prop:right_adjoint_pullback`), **Lemma 9.5**,
   **Proposition 9.6**, in factorized form where they need Lemma 5.15, Cor 1.4 or Thm 5.18
   (in progress elsewhere), with those as explicit premises.

Some of the `f^!` results live in `SpacesVerified/Duality/` (outside the `Spaces` closure): where you
need them, state the `Spaces` version with the exact statement as a premise, and say in your report
what the verifier must plug in.  Statements: `manuscripts/GL26/main.tex` §9.  Files:
`Spaces/BaseChangeAdjoints/` (new; own `Inputs.lean`, `NonVacuity.lean`), import lines, audits.
Seven verification steps; `lake build Spaces`; both statement checks.
