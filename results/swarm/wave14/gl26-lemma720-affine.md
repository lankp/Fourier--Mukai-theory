## Task: `gl26-lemma720-affine` (SpacesVerified; persistent verifier; Opus, effort high)

Goal: prove the two `SpacesVerified` targets of GL26 **Lemma 7.20** (1) ⟹ (3)
(`lem:characterize_tor-independence`) stated in `Spaces/Mates/TorConverse.lean`, in a new module
`SpacesVerified/Lemma720Affine.lean`, with 08F4 and 08FA discharged as elsewhere in
`SpacesVerified`:

* **A.** `AffineLipmanStatement hZ h08F4 h08FA`, the affine case (Lipman, Lemma 3.10.3.1);
* **B.** `ChartsStatement B S hS hZ`, the charts of GL26's proof (`ChartData`).

With these and `EssentialDensityStatement` (Lank 2026c, Prop 1.4; worked on in
`wave14/gl26-lemma720-converse`), `lemma_7_20_one_imp_three_of` gives (1) ⟹ (3).

## A. The affine case

Statement: for affine `U₀, V₀, W₀` in the site, `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀`, morphisms
`pu : U ⟶ W`, `qv : V ⟶ W` of `Sp` representing them (`pu.hom.hom = yoneda.map uw`), and a fibered
square `X' ⟶ U = h_{U₀}`, `X' ⟶ V = h_{V₀}` over `W = h_{W₀}` in `Sp`, if
`θ : L(qv)^* R(pu)_* ⟶ Rp'_* L(q')^*` of `lemma_2_13` is invertible at `𝒪_U`
(`ThetaIsoAtStructure`, i.e. at `structureQc`), then `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for
`i > 0` (`Algebra.TorIndependent`, algebras by `appLE ⊤ ⊤`).

Why SpacesVerified: every AxiomMath ingredient below lies in a module whose closure contains
`MilnorPatching.Relative`.

### Proof of A (Lipman)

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

## B. The charts

`ChartsStatement`: every fibered square `sq : X' = X ×_Z Z'` in `Sp` carries `ChartData hZ sq`
(the fields are listed in the structure's docstring; non-vacuity `chartData_id_affine`).
Construction (GL26's proof, diagram `eq:cube_affine_reduction` and the two reductions after it):

1. `c : W = h_{W₀} ⟶ Z` affine étale surjective (`Z` quasi-compact):
   `AlgebraicGeometry.Space.exists_specFppfOver_surjective_etale_chart`
   (`Spaces/Perfect/RelativelyPerfectClosedFibre`).  `W` is qcqs: `Supported.nonVacuity_affine_univ`
   (as in `chartData_id_affine`).
2. `PX = X ×_Z W`, `PY = Z' ×_Z W`, `XW = X' ×_Z W` (AxiomMath's `hasPullbacks`); the cube and
   `sq₁ : XW = X' ×_{Z'} PY`, `sqW : XW = PX ×_W PY` by pullback pasting
   (`IsPullback.paste_vert`/`of_right` in Mathlib).  qcqs of the fibre products: quasi-compactness
   of a fibre product of quasi-compact spaces over a quasi-separated one and
   `isAbsolutelyQuasiSeparated_of_isPullback` (locate the quasi-compact analogue).
3. Étale/surjective under base change (`isEtale_of_isPullback`, and the surjective analogue);
   `s_sep`: `c` is separated by Stacks 03KR (a morphism out of a separated space is separated;
   AxiomMath `Stacks/SeparationCancellation` or the spaces analogue: locate), then base change.
4. `u : U = h_{U₀} ⟶ PX`, `v : V = h_{V₀} ⟶ PY` affine étale surjective (step 1 again), `uw`,
   `vw` the morphisms of affine schemes with `yoneda.map uw = u ≫ pW` (Yoneda: a morphism of
   representables is `yoneda.map`, `Yoneda.fullyFaithful.preimage`); `u ≫ s`, `v ≫ t` étale
   (composition).
5. `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV` (`sqV`, `sqT`) and `sqD : U' = U ×_W V` by pasting
   (`sqT`, `sqV`, `sqW`).

## Deliverables

`SpacesVerified/Lemma720Affine.lean` with `affineLipman_unconditional : AffineLipmanStatement …`
and `charts_unconditional : ChartsStatement …`, then (once `EssentialDensityStatement` is proved)
`lemma_7_20_one_imp_three_unconditional` from `lemma_7_20_one_imp_three_of`; their
`#print axioms`, the seven verification steps with the full `SpacesVerified` build.
