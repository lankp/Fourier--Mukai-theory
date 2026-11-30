/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Lemma39
import SpacesVerified.LP26Inputs
import SpacesVerified.Perfectness
import SpacesVerified.Supported

/-!
# GL26 Lemma 6.7 over algebraic spaces (work in progress)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Lemma67

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Perfect objects are bounded -/

/-- A perfect object on a quasi-compact algebraic space is cohomologically bounded
(`P ≅ P ⊗^L 𝒪` and `P ⊗^L -` moves the bounds by constants: `perfectTensorGE`,
`perfectTensorLE`). -/
theorem isBounded_of_perf {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    {P : D B S hS X} (hP : Spaces.Perf X P) : DerivedCategoryB.IsBounded P := by
  have h0ge : (BoxGeneration.unitD X).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)
  have h0le : (BoxGeneration.unitD X).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0)
  have e := ((smallEtaleDerivedTensorProduct B S hS X).unitIso P).symm
  obtain ⟨c, hc⟩ := perfectTensorGE B S hS hXqc P hP
  obtain ⟨m, hm⟩ := perfectTensorLE B S hS hXqc P hP (BoxGeneration.unitD X) 0 h0le
  have hge := hc (BoxGeneration.unitD X) 0 h0ge
  exact ⟨⟨0 + c, fun i hi => (DerivedCategory.isZero_of_isGE _ (0 + c) i hi (hX := hge)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩,
    ⟨m, fun i hi => (DerivedCategory.isZero_of_isLE _ m i hi (hX := hm)).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)⟩⟩

/-! ### Perfectness at a field-valued point -/

/-- The tautological point `𝟙 : Spec k ⟶ Spec k` of the space of a representative is the
identity. -/
theorem tautological_hom {X : AlgebraicSpaces B S hS} (x : Representative X) :
    (Points.tautological hS x.contained x.toBase).hom = 𝟙 x.space :=
  ObjectProperty.hom_ext _ (by
    change yonedaEquiv.symm (𝟙 _) = 𝟙 _
    ext T f
    exact Category.comp_id f)

/-- **Over a field, perfect is bounded.**  For a representative `x : Spec k ⟶ X` and a
pseudo-coherent `F ∈ D(𝒪_{Spec k})`, `F` is perfect iff `F ∈ D^b_qc(Spec k)` (Proposition 3.12,
(1) ⟺ (4), on `Spec k`, whose only point is represented by the identity, Lemma 3.8). -/
theorem perf_iff_dbqc_of_representative (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (x : Representative X) {F : D B S hS x.space}
    (hpc : IsPseudoCoherent x.space F) : Spaces.Perf x.space F ↔ Dbqc x.space F := by
  obtain ⟨hqc, hqs, -, -⟩ := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS)
    hZ (x.siteObject B S hS X.1) (inferInstanceAs (IsAffine (Spec (.of x.carrier))))
  refine ⟨fun h => ⟨isBounded_of_perf hqc h, perfectQcoh B S hS x.space F h⟩, fun hF => ?_⟩
  refine proposition_3_12_4_1_unconditional hqc hF hpc fun y => ?_
  let t := Points.tautological hS x.contained x.toBase
  have ht : DbCoh t.space ((pull t.hom).obj F) := by
    let eF : (pull t.hom).obj F ≅ F :=
      eqToIso (congrArg (fun f => (pull f).obj F) (tautological_hom x)) ≪≫
        ((BaseChange.pullPushData B S hS).pullId x.space).app F
    exact ⟨⟨Lemma39.isBounded_of_iso eF.symm hF.1, tag08F4 B S hS t.hom F hF.2⟩,
      pseudoCoherentPullback B S hS t.hom F hpc⟩
  exact ((lemma_3_8_unconditional t.point F hpc).1 ⟨t, rfl, ht⟩ y
    (Points.pts_fieldSpace_eq hS x.contained x.toBase y.point)).1

end RelativeFM.SpacesVerified.Lemma67
