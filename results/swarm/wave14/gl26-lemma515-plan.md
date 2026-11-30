# Plan: GL26 Lemma 5.15 over algebraic spaces

Task `wave14/gl26-lemma515` (brief `gl26-lemma515.md`).  **Lemma 5.15**
(`lem:upper_shriek_coherent_cohomology`): for `f : Y ⟶ X` separated and finitely presented between
Noetherian algebraic spaces, `f^! D^+_coh(X) ⊆ D^+_coh(Y)`.

**Lean target.**  For every compactification `c` of `f` (`f^! = Lj^*p^×`, `upperShriek c`) and
`E ∈ D_qc(X)` bounded below with coherent homology sheaves, `(upperShriek c).obj E` is bounded
below with coherent homology sheaves.  `D^+_coh` is stated through the homology sheaves
(`IsCoherentOnSite`), not through pseudo-coherence, which forces boundedness above.  Statement
for every compactification; existence of one (Nagata) is a separate result (piece N).

## Already in the tree

| ingredient | declaration |
|---|---|
| `f^!E ∈ D^+_qc` (Lemma 5.14) | `lemma_5_14_unconditional` |
| independence of the compactification | `nonempty_upperShriek_iso` (`Domination.lean`) |
| base change of a compactification; `Lu^*f^! ≅ f'^!Lv^*` on `D^+` for `v` étale quasi-affine (2.23) | `compactificationBaseChange`, `lemma_2_23_shriek_etale` |
| `ρ(f,g)` invertible on `D^+` (2.21 (4)), for `g` proper (2), for `g∘f` proper (3) | `lemma_2_21_dplus`, `lemma_2_21_proper_g`, `lemma_2_21_proper_comp` |
| `j^× ≅ Lj^*` for `j` open with closed image | `Spaces.Duality.upperTimesIsoPullQc` |
| closure of an immersion is a compactification (082X, 088G) | `exists_closure_fibreProduct` and the AxiomMath module `ImmersionDenseOpenInSchemeTheoreticImage` (built) |

## Pieces, in order

**P1 (07UB) Coherence of homology is étale local.**  For `t : V ⟶ Y` étale: `Lt^*` preserves
"bounded below with coherent homology"; for `t` étale surjective the converse holds.  Uses
exactness of étale pullback on homology (`isZero_homology_smallEtaleDerivedModulePullback_of_isEtale`
and its iso form) and the definition of `IsCoherentOnSite` on the small étale site.  Size 300–500
lines.  **Can go to another session** (independent of the build).

**P2 Compactifications without Nagata.**
- (a) For `h : V ⟶ U` of finite type between affine Noetherian schemes: a compactification by a
  projective `U`-scheme (closed immersion `V ⟶ 𝔸ⁿ_U ⊆ ℙⁿ_U`, closure), represented as spaces.
  AxiomMath: `HProjective`, `HProjectiveProper`, `ClosedSubschemeProjectiveSpace` (to check which
  are built).
- (b) For `t : V ⟶ Y'` with `V` affine and `Y'` a space over an affine `U`: `V ⟶ Y' ×_U ℙⁿ_U` is an
  immersion, and its closure (P2 uses `exists_closure_fibreProduct`) is a compactification.
- (c) The `RhoData` for `(t, f')` from (b) and the closure of `p₁ ∘ j₂`.
Size 500–900 lines.  **Part (a) can go to another session.**

**P3 (0FWI) `t^! ≅ Lt^*` on `D^+_qc` for `t` étale and separated, with a compactification.**
Proof: the diagonal `Δ : V ⟶ V ×_{Y'} V` is open and closed; `𝟙 = pr₂ ∘ Δ`;
`Lpr₁^*t^! ≅ pr₂^!Lt^*` (2.23, étale) and `Δ^! = Δ^× ≅ LΔ^*` (clopen), so
`t^!E ≅ LΔ^*Lpr₁^*t^!E ≅ Δ^!pr₂^!Lt^*E ≅ (pr₂∘Δ)^!Lt^*E = Lt^*E` (ρ, case (3)).  The datum for
`ρ(Δ, pr₂)` comes from P2 (b) (closure of `Δ` followed by `j₂`).  Size 500–800 lines.

**P4 (0AU1 on charts, via 0E6E) `h^!` preserves `D^+_coh` for `h : V ⟶ U` between affine
Noetherian schemes, with the projective compactification `h = p ∘ j` of P2 (a).**
`p^×` on the represented spaces is the scheme-level right adjoint `a_0` (Stacks 0E6E,
`Space.representedRightAdjointIso`, under the equivalence of Stacks 071Q); `a_0` preserves
`D^+_Coh` for `p` proper (`plusCoh_rightAdjointStd_obj`, `LowerShriekAdjunction`; Stacks
0AU1/0AU3); transfer of "bounded below with coherent homology" across 071Q (as in
`C1764Prereq.RepresentedRightAdjointHomology`, which does it for `a(𝒪)`); then `Lj^*` (P1).
Modules to build: `RepresentedRightAdjointDuality` (25 unbuilt), `LowerShriekAdjunction`
(~570 unbuilt), `RepresentedRightAdjointHomology` (108 unbuilt).  Size 600–1,000 lines.
**The 071Q transfer lemma can go to another session once the modules are built.**

**P5 Assembly.**  `s : U ⟶ X` étale surjective, `U` affine (quasi-affine by
`isQuasiAffineHom_of_isEtale_of_isAffine`); `Y' = Y ×_X U`; `t : V ⟶ Y'` étale surjective, `V`
affine.  Then `Lt^*Ls'^*f^!E ≅ Lt^*f'^!Ls^*E` (2.23) `≅ t^!f'^!Ls^*E` (P3, `f'^!Ls^*E ∈ D^+` by
5.14) `≅ (f'∘t)^!Ls^*E` (ρ, case (4)) `∈ D^+_coh(V)` (P4, `Ls^*E ∈ D^+_coh` by P1); descend along
`s' ∘ t` (P1).  Independence of the compactification moves between the compactifications.
Size 300–500 lines.

**N (separately) Nagata, 0F4D.**  Not needed for 5.15 as stated above; needed for the existence
of `f^!` for every `f` and of `RhoData` in general (brief item 3).  AxiomMath
`Spaces.NagataCompactification.Nagata` (1,903 unbuilt modules): building now, in this container.

## Order and parallel work

1. Build (running): Nagata, `RepresentedRightAdjointDuality`, `UpperShriekCoherent`,
   `LowerShriekAdjunction`, `UpperShriekEtale`, `RepresentedRightAdjointHomology`.
2. Here, while it builds: P3 (with the datum as a hypothesis first), then P2 (b), (c).
3. Another session, in parallel: P1, and P2 (a).
4. After the build: P4, then P5.

Total 2,200–3,700 lines.
