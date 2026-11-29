## Your task: `wave14/lank26c-prop14` (Fable, effort: high; warm worker)

Goal: **Lank 2026c, Proposition 1.4** over algebraic spaces, as used in GL26's proof of Lemma 7.20
(1) ⇒ (3): for `s : Y ⟶ X` separated étale between qcqs spaces, every `F ∈ D_qc(Y)` is a retract of
`Ls^*E` for some `E ∈ D_qc(X)` (`Spaces/Mates/TorConverse.lean` `EssentialDensityStatement`; prove
that statement, or the form the maintainer confirms).  Route (lemma720-converse worker, 29 Nov):
`Ls^*Rs_*F ≅ Rpr₁_*Lpr₂^*F` (flat base change, proved in the tree), and `F` is a retract of it through
the clopen diagonal `Δ : Y → Y ×_X Y`.  AxiomMath has the topology
(`exists_diagonalComplement_decomposition`, `isClopen_range_pointsMap_pullbackDiagonal`,
`Spaces/SeparatedEtaleDiagonalComplement`) and the chart-level splitting of sections
(`Spaces/SeparatedEtaleDiagonalChartDecomposition`), but no derived version.  Missing, to prove:
(a) the natural splitting `M ≅ Δ_*Δ^*M ⊕ M'` for `𝒪`-modules on the small étale site of the fibre
square; (b) exactness of `Δ_*` for a clopen immersion (so `RΔ_*` is degreewise); (c) the resulting
section of the unit `G → RΔ_*LΔ^*G`; then `i`, `r` with `i ≫ r = 𝟙`.

The maintainer (the author) has been asked whether Prop 1.4 is stated for `D_qc` with `s` separated
étale between qcqs spaces, and whether its content is "retract of `Ls^*Rs_*F`" or the stronger
`Ls^*Rs_*F ≅ F ⊕ G`; the orchestrator forwards the answer.  Check the closure first (the chart
decomposition adds ~98 modules).  Files: `Spaces/Mates/` (new modules), import lines, audits.  Seven
verification steps; `lake build Spaces`; both statement checks.
