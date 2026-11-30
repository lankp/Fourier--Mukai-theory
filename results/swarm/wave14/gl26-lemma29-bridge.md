## Task: `gl26-lemma29-bridge` (SpacesVerified; persistent verifier; Opus, effort high)

Goal: GL26 **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`) over
algebraic spaces, unconditionally: prove `RelativeFM.Spaces.Points.lemma_2_9Statement`
(`Spaces/Points/Support.lean`) in a new module `SpacesVerified/PointsSupport.lean`.

```
lemma_2_9Statement B S hS : ∀ hZ X, IsNoetherianSpace hZ X → ∀ E, Dqc X E →
  (∀ j, coh X (Hʲ(E))) → supp X E = derivedFibreSupport X E
```

The bridge goes in `SpacesVerified` because every AxiomMath ingredient below lies in a module
whose closure contains `MilnorPatching.Relative` (STACKS_POLICY: such results are proved in
`SpacesVerified` directly).

## Already proved (in `Spaces`, wave14/gl26-points-nakayama)

* `RelativeFM.Spaces.Points.DerivedNakayama.isZero_extendScalars_residueField_iff`
  (`Spaces/Points/DerivedNakayama.lean`): for `R` Noetherian, `𝔭` prime, `M ∈ D(R)` with every
  `Hⁱ(M)` finitely generated (`FGHomology M`, no boundedness),
  `IsZero ((totalDerivedExtensionScalars (algebraMap R 𝔭.ResidueField)).functor.obj M) ↔
   ∀ i (y : Hⁱ M), ∃ s ∉ 𝔭, s • y = 0`.  This is the algebra GL26 takes from ILN, Lemma A.1.
* `Points.lemma_2_9_independent`, `Points.derivedFibreSupport_eq` (`Spaces/Points/Support.lean`):
  `Li^*E ≇ 0` does not depend on the representative of a point.

## Steps

Fix `X` Noetherian, `E ∈ D_qc(X)` with coherent cohomology, and `p ∈ |X|`.

1. **Chart.** An affine étale chart `φ : h_{Spec A} ⟶ X` and a point `u` of `Spec A` over `p`:
   `AlgebraicGeometry.Space.exists_specFppfOver_surjective_etale_chart` (for `X` quasi-compact;
   `IsNoetherianSpace` gives quasi-compactness), or the étale chart of the point used in
   `Spaces/Points/`.  `A` is Noetherian (from `IsNoetherianSpace`; check the definition).
   `|h_{Spec A}| ≃ Spec A`: `AlgebraicGeometry.Space.pointsEquivScheme`.
2. **The complex of `A`-modules.** `K := (representedAffineDerivedSections B S hS U).obj (φ^*E)`
   (`AffineQuasicoherentDerivedEquivalence`).  `φ^*E ∈ D_qc` (`derivedQuasicoherent_smallEtaleDerivedModulePullback`)
   and the counit is invertible on it: `isIso_representedAffineDerivedAdjunction_counit_app`.
   `FGHomology K`: `Hⁱ(K) ≅ Γ(U, Hⁱ(φ^*E))` (`representedAffineDerivedSectionsHomologyIso`,
   `AffineQuasicoherentDerivedSectionsHomology`), `Hⁱ(φ^*E) = φ^*Hⁱ(E)` (φ étale, hence flat:
   `Conservative.homologyPullIsoOfIsFlat` or AxiomMath's `homologyPullIsoOfIsFlat` source), and
   the sections of a coherent module on a Noetherian affine are finitely generated (to locate in
   AxiomMath; Stacks 01XZ/07UA).
3. **The derived fibre.** For the representative `x_u : Spec κ(u) ⟶ h_{Spec A} ⟶ X`
   (`BigFppfSite.contains_spec_residueField_atPrime` puts `Spec κ(u)` in the site), compose
   `smallEtaleDerivedModulePullbackCompIso` with `representedAffineDerivedBaseChangeIso`
   (`AffineQuasicoherentDerivedBaseChange`) along `A → κ(u)`:
   `Lx_u^*E ≅ Φ_{κ(u)}(K ⊗ᴸ_A κ(u))`, and `isZero_representedAffineAssociated_obj_iff`
   (`RepresentedAffineTorAmplitude`) gives `IsZero (Lx_u^*E) ↔ IsZero (K ⊗ᴸ_A κ(u))`.  The proof
   of `isZero_homology_residueFibreChart_iff` (`Spaces/Perfect/FibrewiseConcentrated.lean`) is the
   same chain degree by degree and is the model to follow.
   `representedAffineDerivedExtension B S hS g` is `totalDerivedExtensionScalars` of the ring map
   (`representedAffineCommRingCatHom`); identify `κ(u)` with `u.asIdeal.ResidueField`, the
   spelling of the algebra theorem (as in `AmplitudeFieldPoints.lean`).
4. **The support.** `p ∈ supp X E ⟺ ∃ i, Hⁱ(K)_u ≠ 0`:
   * étale pullback of supports: `supportOfSheaf_modulePullback_of_isEtale`
     (`ModulePullbackSupport`), so `p ∈ Supp Hⁱ(E)` iff `u ∈ Supp Hⁱ(φ^*E)`;
   * module support ⊆ sheaf support: `pointsEquivScheme_symm_mem_of_mem_support_homology`
     (`RepresentedAffineHomologySupport`, with `T := supp`);
   * sheaf support ⊆ module support: if `Hⁱ(K)_u = 0`, an `s ∉ u` kills the finitely generated
     `Hⁱ(K)`; apply `cohomologySupportedOn_range_idealQuotientSpecMap` (same file) to the single
     cohomology sheaf (for example to `Hⁱ(φ^*E)[0]`) with `J := (s)`, or prove the inclusion
     from the stalk description of `supportOfSheaf` (`mem_supportOfSheaf_iff_exists`).
5. **Conclusion.** Combine 3, 4 and `isZero_extendScalars_residueField_iff` at the prime `u`:
   `p ∈ supp E ⟺ ¬ IsZero (Lx_u^*E)`, and `derivedFibreSupport_eq` (some vs every
   representative).

## Deliverables

`SpacesVerified/PointsSupport.lean` with `lemma_2_9_unconditional : lemma_2_9Statement B S hS`
(and the inputs of `Points.lemma_2_9_independent` discharged), its `#print axioms` in the
SpacesVerified audit, the seven verification steps including the full `SpacesVerified` build, and
the COVERAGE row of Lem 2.9 (`lem:support_is_cohomological_for_finite_type_cohomology`) moved to
proved by the orchestrator.
