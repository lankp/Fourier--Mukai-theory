/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartAtPoint
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartDerivedSectionsHomology
import StacksFrontier.AlgebraicGeometry.Spaces.ChartDerivedSectionsComparison
import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionSections
import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.SupportGeometricStalkCriterion

/-!
# GL26 Lemma 2.9 over algebraic spaces (work in progress)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.PointsSupport

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Support on an affine chart.**  For a quasi-coherent `𝒪_X`-module `M`, an affine étale
chart `U` of `X` and a point `z` of `U`, the image of `z` in `|X|` lies in `Supp M` iff the prime
of `z` lies in the support of the `Γ(U, 𝒪)`-module `M(U)`. -/
theorem mem_supportOfSheaf_iff_mem_support_sections (X : AlgebraicSpaces B S hS)
    (U : SmallEtale B S hS X.1) (hU : IsAffineChart B S hS X.1 U)
    (M : Space.Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite) (z : chartScheme U) :
    haveI : IsAffine (chartScheme U) := hU
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z) ∈
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ↔
    (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤) (M.val.obj (op U)) := by
  have : IsAffine (chartScheme U) := hU
  have : M.IsQuasicoherentOnSite := hM
  have h1 := congrArg (fun T => z ∈ T)
    (supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS X U M)
  simp only [Set.mem_preimage, eq_iff_iff] at h1
  rw [← h1]
  let F : (chartScheme U).Modules := @id (chartScheme U).Modules (restrictToChart B S hS X.2 M U)
  have : F.IsQuasicoherent := isQuasicoherent_restrictToChart B S hS X M hM U
  have h2 : (chartScheme U).isoSpec.hom z ∈ Module.support Γ(chartScheme U, ⊤) Γ(F, ⊤) ↔
      z ∈ SheafOfModules.supp F := mem_support_sections_iff_mem_supp_top F z
  refine h2.symm.trans ?_
  let φ : (Γ(F, ⊤) : Type u) ≃ₗ[Γ(chartScheme U, ⊤)] (M.val.obj (op U) : Type u) :=
    ((moduleGlobalSections (chartScheme U)).mapIso
        (restrictToChartIsoChartRestrictionSheaf B S hS X M U)).toLinearEquiv.trans
      (chartRestrictionSheafTopEquiv B S hS X M U).symm
  rw [φ.support_eq]

/-- **The cohomology of the derived sections over an affine chart.**  For `E ∈ D_qc(X)` and an
affine étale chart `u : U ⟶ X`, `Hⁱ(RΓ(U, u^*E)) ≅ Γ(U, Hⁱ(E))` (AxiomMath's
`chartDerivedSectionsComparison` and `chartDerivedSectionsHomologyIso`; the same composite as
AxiomMath's `homologyRepresentedAffineDerivedSectionsEtaleIso`, whose module lies outside the
modules built here). -/
def sectionsHomologyIso (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (hU : IsAffineChart B S hS X.1 U) (E : spaceDerivedCategory B S hS X)
    (hE : spaceQuasicoherentProp B S hS X E) (i : ℤ) :
    haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
      hU
    (DerivedCategory.homologyFunctor _ i).obj
        ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
          ((etaleModulePullback.{u, u} B S hS (representedChartToSpace X U)
            (isEtale_representedChartToSpace X U)).mapDerivedCategory.obj E)) ≅
      ((spaceDerivedHomology B S hS X i).obj E).val.obj (op U) :=
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    hU
  (DerivedCategory.homologyFunctor _ i).mapIso
      ((asIso (chartDerivedSectionsComparison X U)).app E).symm ≪≫
    (chartDerivedSectionsHomologyIso B S hS X E hE U hU i).symm

section Algebra

open CochainComplex.DerivedExtensionScalars

/-- **Derived extension of scalars along a ring map followed by a ring isomorphism** vanishes
iff the derived extension along the ring map does. -/
theorem isZero_totalDerivedExtensionScalars_comp_ringEquiv {R k k' : Type u} [CommRing R]
    [CommRing k] [CommRing k'] (a : R →+* k) (e : k ≃+* k')
    (K : DerivedCategory (ModuleCat.{u} R)) :
    IsZero ((totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K) ↔
      IsZero ((totalDerivedExtensionScalars.{u, u, u} a).functor.obj K) := by
  let N := (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K
  let F := (totalDerivedExtensionScalars.{u, u, u} e.toRingHom).functor
  let G := (totalDerivedExtensionScalars.{u, u, u} e.symm.toRingHom).functor
  have e₁ : (totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K ≅
      F.obj N := ((totalDerivedExtensionScalarsComp.{u, u} a e.toRingHom).app K).symm
  have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
    ext x; simp
  have e₂ : G.obj (F.obj N) ≅ N :=
    (totalDerivedExtensionScalarsComp.{u, u} e.toRingHom e.symm.toRingHom).app N ≪≫
      (eqToIso (congrArg (fun m => (totalDerivedExtensionScalars.{u, u, u} m).functor) hid)).app N ≪≫
      ((totalDerivedExtensionScalarsId.{u, u} k).app N).symm
  rw [e₁.isZero_iff]
  exact ⟨fun h => (G.map_isZero h).of_iso e₂.symm, fun h => F.map_isZero h⟩

end Algebra

/-! ### The residue field point of a chart -/

section ResiduePoint

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- The prime of `Γ(U, 𝒪)` of a point `z` of an affine chart `U`. -/
abbrev chartPrime : Ideal Γ(chartScheme U, ⊤) := ((chartScheme U).isoSpec.hom z).asIdeal

instance chartPrime_isPrime : (chartPrime U z).IsPrime :=
  ((chartScheme U).isoSpec.hom z).isPrime

/-- The spectrum of `Γ(U, 𝒪)` of an affine chart is an object of the site. -/
theorem contains_spec_chartRing : B.Contains (Spec (.of Γ(chartScheme U, ⊤))) :=
  (Scheme.size_le_of_locallyOfFiniteType (chartScheme U).isoSpec.inv).trans_lt
    ((SmallEtale.toOver B S hS X.1).obj U).left.2

/-- The residue field `κ(𝔮) = 𝔮.ResidueField` of the prime `𝔮` of `z`. -/
abbrev chartResidueField : Type u := (chartPrime U z).ResidueField

theorem contains_spec_chartResidueField : B.Contains (Spec (.of (chartResidueField U z))) :=
  BigFppfSite.contains_spec_residueField_atPrime B (contains_spec_chartRing U) (chartPrime U z)

/-- `Spec κ(𝔮) ⟶ Spec Γ(U, 𝒪) ≅ U`. -/
def chartResidueMap : Spec (.of (chartResidueField U z)) ⟶ chartScheme U :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))) ≫
    (chartScheme U).isoSpec.inv

/-- The residue field point `Spec κ(𝔮) ⟶ U`, a field-valued point of the chart. -/
def chartResiduePoint : FieldValuedPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) where
  carrier := chartResidueField U z
  contained := contains_spec_chartResidueField U z
  toBase := chartResidueMap U z ≫ ((SmallEtale.toOver B S hS X.1).obj U).hom.hom
  value := Over.homMk (ObjectProperty.homMk (chartResidueMap U z)) rfl

/-- `Spec κ(𝔮) ⟶ U` sends the point of `Spec κ(𝔮)` to `z`. -/
theorem chartResidueMap_closedPoint :
    chartResidueMap U z (IsLocalRing.closedPoint (chartResidueField U z)) = z := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)))
      (IsLocalRing.closedPoint (chartResidueField U z)) = (chartScheme U).isoSpec.hom z := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))
      (IsLocalRing.maximalIdeal (chartResidueField U z)) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
      Ideal.ker_algebraMap_residueField]
  change (chartScheme U).isoSpec.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤)
    (chartResidueField U z))) (IsLocalRing.closedPoint (chartResidueField U z))) = z
  rw [h, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

/-- The class of the residue field point of `z` is the point of `|U|` of `z`. -/
theorem pointsEquivScheme_class_chartResiduePoint :
    pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)
      ((chartResiduePoint U z).class B S hS _) = z :=
  chartResidueMap_closedPoint U z

/-- The ring map `Γ(U, 𝒪) ⟶ Γ(Spec κ(𝔮), 𝒪)` of the residue field point is `R → κ(𝔮)` followed by
`κ(𝔮) ≅ Γ(Spec κ(𝔮), 𝒪)`. -/
theorem chartResidueMap_appTop :
    (chartResidueMap U z).appTop =
      CommRingCat.ofHom (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) ≫
        (Scheme.ΓSpecIso (.of (chartResidueField U z))).inv := by
  rw [chartResidueMap, Scheme.Hom.comp_appTop, ← cancel_mono (Scheme.ΓSpecIso _).hom,
    Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have h : (chartScheme U).isoSpec.inv.appTop ≫ (chartScheme U).isoSpec.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  have h' : (chartScheme U).isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(chartScheme U, ⊤)).hom :=
    Scheme.toSpecΓ_appTop _
  rw [h'] at h
  rw [← Category.assoc]
  erw [h]
  exact Category.id_comp _

/-- The residue field point of `z`, as a representative of a point of `X`. -/
abbrev chartRepresentative : Spaces.Statements.Representative X :=
  (chartResiduePoint U z).map B S hS _ U.obj.hom

/-- The representative of `z` factors as `Spec κ(𝔮) ⟶ U ⟶ X`. -/
theorem chartRepresentative_hom :
    (chartRepresentative U z).hom =
      representedSpaceMap B S hS (chartResiduePoint U z).value ≫ representedChartToSpace X U :=
  ObjectProperty.hom_ext _ (yonedaEquiv.injective (by
    simp only [Spaces.Statements.Representative.hom, ObjectProperty.homMk_hom,
      Equiv.apply_symm_apply]
    rfl))

end ResiduePoint

/-! ### The derived fibre at the residue field point -/

section Fibre

open CochainComplex.DerivedExtensionScalars

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- The derived sections `RΓ(U, u^*E) ∈ D(Γ(U, 𝒪))` over an affine chart `u : U ⟶ X`. -/
abbrev chartSections (E : Spaces.D B S hS X) : DerivedCategory (ModuleCat.{u} Γ(chartScheme U, ⊤)) :=
  haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  (representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
    ((etaleModulePullback.{u, u} B S hS (representedChartToSpace X U)
      (isEtale_representedChartToSpace X U)).mapDerivedCategory.obj E)

/-- `Φ` (the associated object on an affine represented space) reflects zero objects. -/
theorem isZero_representedAffineDerivedAssociated_iff (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    (N : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))) :
    IsZero ((representedAffineDerivedAssociated B S hS V).obj N) ↔ IsZero N :=
  haveI := (representedAffineDerivedAssociatedFullyFaithful B S hS V).full
  haveI := (representedAffineDerivedAssociatedFullyFaithful B S hS V).faithful
  ⟨fun h => IsZero.of_full_of_faithful_of_isZero (representedAffineDerivedAssociated B S hS V) N h,
    fun h => (representedAffineDerivedAssociated B S hS V).map_isZero h⟩

/-- **The derived fibre at the residue field point is the derived fibre of the chart sections.**
For `E ∈ D_qc(X)`, an affine chart `U` and `z ∈ U` with prime `𝔮`,
`Lx^*E ≅ 0` at the residue field point `x : Spec κ(𝔮) ⟶ U ⟶ X` iff
`RΓ(U, u^*E) ⊗ᴸ κ(𝔮) ≅ 0`. -/
theorem isZero_pull_chartRepresentative_iff (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E) :
    IsZero ((Spaces.pull (chartRepresentative U z).hom).obj E) ↔
      IsZero ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
          (chartSections U E)) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let r := chartResiduePoint U z
  have hκ : IsAffine ((BigFppfOver.toScheme B S hS).obj (Opposite.unop (Opposite.op
      (Over.mk (⟨r.toBase⟩ : B.obj r.contained ⟶ B.obj hS))))) :=
    inferInstanceAs (IsAffine (Spec (.of (chartResidueField U z))))
  let j := representedSpaceMap B S hS r.value
  let ι := representedChartToSpace X U
  have hι := isEtale_representedChartToSpace X U
  let F := (etaleModulePullback.{u, u} B S hS ι hι).mapDerivedCategory.obj E
  let e₁ : (Spaces.pull ι).obj E ≅ F := (smallEtaleDerivedModulePullbackIsoEtale B S hS ι hι).app E
  have hF : QcohDerived B S hS _ F := (QcohDerived B S hS _).prop_of_iso e₁
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ι E hE)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS
    ((SmallEtale.toOver B S hS X.1).obj U) F hF
  let e₂ : F ≅ (representedAffineDerivedAssociated B S hS _).obj (chartSections U E) :=
    (asIso ((representedAffineDerivedAdjunction B S hS _).counit.app F)).symm
  let e₃ := (representedAffineDerivedBaseChangeIso B S hS r.value).app (chartSections U E)
  let e : (Spaces.pull (j ≫ ι)).obj E ≅ _ :=
    ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS j ι).app E).symm ≪≫
      (Spaces.pull j).mapIso (e₁ ≪≫ e₂) ≪≫ e₃
  let e' : (Spaces.pull (chartRepresentative U z).hom).obj E ≅ (Spaces.pull (j ≫ ι)).obj E :=
    eqToIso (congrArg (fun f => (Spaces.pull f).obj E) (chartRepresentative_hom U z))
  refine ((e' ≪≫ e).isZero_iff).trans ((isZero_representedAffineDerivedAssociated_iff _ _).trans ?_)
  have hψ : (representedAffineCommRingCatHom B S hS r.value).hom =
      ((Scheme.ΓSpecIso (.of (chartResidueField U z))).commRingCatIsoToRingEquiv.symm.toRingHom).comp
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) :=
    congrArg CommRingCat.Hom.hom (chartResidueMap_appTop U z)
  exact (congrArg (fun φ => IsZero ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj
      (chartSections U E))) hψ).to_iff.trans
    (isZero_totalDerivedExtensionScalars_comp_ringEquiv _ _ _)

end Fibre

end RelativeFM.SpacesVerified.PointsSupport
