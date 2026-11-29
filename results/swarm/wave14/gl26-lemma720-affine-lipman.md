## Task: `gl26-lemma720-affine-lipman` (SpacesVerified; persistent verifier; Opus, effort high)

Goal: prove `RelativeFM.Spaces.Mates.AffineLipmanStatement hZ h08F4 h08FA`
(`Spaces/Mates/TorConverse.lean`), the affine case of GL26 **Lemma 7.20** (1) ⟹ (3)
(`lem:characterize_tor-independence`; Lipman, Lemma 3.10.3.1), in a new module
`SpacesVerified/Lemma720Affine.lean`, with 08F4 and 08FA discharged as elsewhere in
`SpacesVerified`.

Statement: for affine `U₀, V₀, W₀` in the site, `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀`, and a fibered square
`X' ⟶ U = h_{U₀}`, `X' ⟶ V = h_{V₀}` over `W = h_{W₀}` in `Sp` (quasi-compact quasi-separated
spaces), if `θ : L(vw)^* R(uw)_* ⟶ Rp'_* L(q')^*` of `lemma_2_13` is invertible at `𝒪_U`
(`structureQc`), then `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0` (`Algebra.TorIndependent`,
algebras by `appLE ⊤ ⊤`).

Why SpacesVerified: every AxiomMath ingredient below lies in a module whose closure contains
`MilnorPatching.Relative`.

## Proof (Lipman)

Write `R = Γ(W₀)`, `A = Γ(U₀)`, `C = Γ(V₀)`, `Φ_T : D(T) ⥤ D(𝒪_{h_{Spec T}})` the derived associated
module, `RΓ` its right adjoint.

1. **The source of `θ` at `𝒪_U`.** `R(uw)_* 𝒪_U ≅ Φ_R(A[0])` (affine pushforward: `RΓ` of
   `R(uw)_*𝒪_U` is `A`, AxiomMath `representedAffineDerivedSections`,
   `representedAffineDerivedSectionsHomologyIso` (`AffineQuasicoherentDerivedSectionsHomology`), and
   the counit `isIso_representedAffineDerivedAdjunction_counit_app` (`AffineQuasicoherentDerivedEquivalence`)
   on `D_QCoh`).  Then `L(vw)^* Φ_R(A[0]) ≅ Φ_C(A[0] ⊗ᴸ_R C)` by
   `representedAffineDerivedBaseChangeIso` (`AffineQuasicoherentDerivedBaseChange`), with
   `representedAffineDerivedExtension` = `totalDerivedExtensionScalars` of `R → C`.
2. **Its cohomology.** `H^{-i}(A[0] ⊗ᴸ_R C) ≅ Tor_i^R(C, A)`:
   `RingTheory.TorIndependence.derivedExtensionSingleIsoLeftDerived`
   (`Homology/Tor/DerivedExtensionScalarsTor`), and `Tor` symmetric (Mathlib `Tor` / AxiomMath
   `Algebra.TorIndependent.symm`).
3. **The target of `θ` at `𝒪_U`.** `L(q')^*𝒪_U ≅ 𝒪_{X'}`, and `X'` is represented by
   `Spec (A ⊗_R C)` (the fibre product of representables is represented: the site is closed under
   fibre products of affines, AxiomMath's `contains_spec_tensorProduct` as used in
   `Spaces/BeauvilleLaszloGlueingAffineCanonicalFull.lean`; `IsPullback` is unique up
   to isomorphism), so `Rp'_*𝒪_{X'} ≅ Φ_C((A ⊗_R C)[0])` is concentrated in degree `0` (affine
   pushforward as in step 1).
4. **Conclusion.** `θ(𝒪_U)` invertible gives `H^{-i}(Φ_C(A[0] ⊗ᴸ_R C)) = 0` for `i > 0`; by
   `isZero_representedAffineAssociated_obj_iff` (`RepresentedAffineTorAmplitude`) degree by degree
   (with `(representedAffineAssociated ..).mapDerivedCategoryHomologyIso`, as in
   `Spaces/Perfect/FibrewiseConcentrated.lean`, `isZero_homology_residueFibreChart_iff`), the
   `C`-modules `Tor_i^R(C, A)` vanish; that is `Algebra.TorIndependent R A C`
   (`AlgebraicGeometry/Perfect/TorIndependence`, `Algebra.torIndependent_iff`).

Only the vanishing of the source in negative degrees is used; no identification of `θ` itself
with the ring map `A ⊗ᴸ_R C → A ⊗_R C` is needed.

## Deliverables

`SpacesVerified/Lemma720Affine.lean` with `affineLipman_unconditional : AffineLipmanStatement …`,
its `#print axioms`, the seven verification steps with the full `SpacesVerified` build.  The
assembly of Lemma 7.20 (1) ⟹ (3) also needs `EssentialDensityStatement` (Lank 2026c, Prop 1.4;
open, not an AxiomMath theorem) and the chart construction (see the wave-14 report of
`wave14/gl26-lemma720-converse`).
