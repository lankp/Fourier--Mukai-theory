/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Elliptic.DiagonalIdeal
import Spaces.Kernels.Diagonal
import Spaces.RelPerfect.Bounded
import Spaces.RelPerfect.QuasiAffine
import Spaces.Perfectness.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.AffineHomTfae
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ClosedImmersions

/-!
# GL26 Lemma 11.1: `C_f` is relatively perfect over both factors

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11,
**Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`).  Let `f : Y ⟶ X` be a proper flat morphism
of Noetherian algebraic spaces, `C_f` the cone of the unit `𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` and
`p, q : Y ×_X Y ⟶ Y` the projections.  Then `C_f` is relatively perfect for `p` and for `q`.

## Proof (GL26's)

Let `r` be either projection; `r` is flat (base change of `f`) and `Δ_f ≫ r = 𝟙_Y`.
* `C_f ∈ D_qc`: `𝒪 ∈ D_qc`, `R(Δ_f)_*𝒪_Y ∈ D_qc` (Stacks 08FA; `Δ_f` is quasi-compact and
  quasi-separated, `f` being separated) and `D_qc` is triangulated (Stacks 06UQ).
* For `A ∈ D^b_qc(Y)`, `Lr^*A ∈ D^b_qc` (`r` flat).  Tensoring the triangle
  `𝒪 ⟶ R(Δ_f)_*𝒪_Y ⟶ C_f ⟶` with `Lr^*A` gives a distinguished triangle (`⊗^L` is exact in each
  variable) with first term `𝒪 ⊗^L Lr^*A ≅ Lr^*A ∈ D^b_qc` and second term
  `R(Δ_f)_*𝒪_Y ⊗^L Lr^*A ≅ R(Δ_f)_*(𝒪_Y ⊗^L LΔ_f^*Lr^*A) ≅ R(Δ_f)_*A` (projection formula,
  Stacks 08IN; `Δ_f ≫ r = 𝟙`), which lies in `D^b_qc` because `Δ_f` is affine (a closed
  immersion, Stacks 07U2), so `R(Δ_f)_*` is `t`-exact on `D_qc` (Stacks 08F7, 073H).  The third
  term `C_f ⊗^L Lr^*A` is then in `D^b_qc` (two out of three), which is Definition 4.1.

## Differences from GL26

* The proof checks Definition 4.1 (`def:relative_perf_stacks`) directly, as GL26's does; no other
  result of GL26 is used.
* Only "`f` separated (part of proper) and flat" is used (`lemma_11_1_of`); `lemma_11_1` carries
  the paper's hypotheses.
* The projections are `pullback.fst f f` (GL26's `p`) and `pullback.snd f f` (GL26's `q`).

## Inputs

Stacks 06UQ (`Tag06UQInput`), 08F4 (`Tag08F4Input`), 08FA (`Tag08FAInput`), 08IN
(`BaseChange.Tag08INInput`), the exactness of flat pullback on cohomology
(`Conservative.FlatPullbackExactInput`) and Stacks 08F7/073H (`RelPerfect.AffinePushIsLEInput`).
Every other AxiomMath result used (Stacks 07U2, 03WI) is in the `Spaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_qc` is closed under cones -/

/-- `1 + (b - 1) = b` (stated apart: arithmetic tactics are slow in the context below). -/
theorem one_add_sub_one (b : ℤ) : 1 + (b - 1) = b := by
  omega

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≥ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isGE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsGE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsGE m :=
  DerivedCategory.TStructure.t.isGE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- In a distinguished triangle `T`, `T.obj₃ ∈ D^{≤ m}` if `T.obj₂` and `T.obj₁[1]` are. -/
theorem isLE_obj₃ {Z : AlgebraicSpaces B S hS} {T : Triangle (D B S hS Z)}
    (hT : T ∈ distTriang (D B S hS Z)) (m : ℤ)
    (e₂ : DerivedCategory.TStructure.t.IsLE T.obj₂ m)
    (e₁ : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) m) : T.obj₃.IsLE m :=
  DerivedCategory.TStructure.t.isLE₂ T.rotate (rot_of_distTriang _ hT) m e₂ e₁

/-- **Two out of three for `D^b_qc`**: in a distinguished triangle of `D(𝒪_Z)`, if the first two
terms lie in `D^b_qc` then so does the third.  From Stacks 06UQ (`D_qc` is triangulated) and the
`t`-structure. -/
theorem dbqc_obj₃ (h06UQ : Tag06UQInput B S hS) {Z : AlgebraicSpaces B S hS}
    {T : Triangle (D B S hS Z)} (hT : T ∈ distTriang (D B S hS Z)) (h₁ : Dbqc Z T.obj₁)
    (h₂ : Dbqc Z T.obj₂) : Dbqc Z T.obj₃ := by
  have := Dqc_isTriangulated h06UQ Z
  have : (Dqc Z).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Z
  obtain ⟨⟨a₁, b₁, ha₁, hb₁⟩, hq₁⟩ := (Perfectness.dbqc_iff _).1 h₁
  obtain ⟨⟨a₂, b₂, ha₂, hb₂⟩, hq₂⟩ := (Perfectness.dbqc_iff _).1 h₂
  refine (Perfectness.dbqc_iff _).2 ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂,
    isGE_obj₃ hT _ ?_ ?_, isLE_obj₃ hT _ ?_ ?_⟩, (Dqc Z).ext_of_isTriangulatedClosed₃ _ hT hq₁ hq₂⟩
  · exact DerivedCategory.TStructure.t.isGE_of_ge _ _ a₂ (min_le_right _ _)
  · have : DerivedCategory.TStructure.t.IsGE (T.obj₁⟦(1 : ℤ)⟧) (a₁ - 1) :=
      DerivedCategory.TStructure.t.isGE_shift T.obj₁ a₁ 1 (a₁ - 1) (one_add_sub_one a₁)
    exact DerivedCategory.TStructure.t.isGE_of_ge _ _ (a₁ - 1) (min_le_left _ _)
  · exact DerivedCategory.TStructure.t.isLE_of_le _ b₂ _ (le_max_right _ _)
  · have : DerivedCategory.TStructure.t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (b₁ - 1) :=
      DerivedCategory.TStructure.t.isLE_shift T.obj₁ b₁ 1 (b₁ - 1) (one_add_sub_one b₁)
    exact DerivedCategory.TStructure.t.isLE_of_le _ (b₁ - 1) _ (le_max_left _ _)

/-! ### The diagonal is affine -/

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The diagonal `Δ_f : Y ⟶ Y ×_X Y` of a separated (e.g. proper) morphism is **affine**: up to
the identification of `Y ×_X Y` with the presheaf fibre product (Stacks 02X2) it is the presheaf
diagonal, a closed immersion, hence affine (Stacks 07U2, AxiomMath's
`isAffineHom_of_isClosedImmersion`; base change, Stacks 03WI). -/
theorem isAffineHom_diagonal (hf : IsProperHom f) :
    IsAffineHom B S hS (pullback.diagonal f).hom := by
  have hP := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f)
  have hw : (pullback.diagonal f).hom ≫ hP.isoPullback.hom = pullback.diagonal f.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst,
        ← ObjectProperty.FullSubcategory.comp_hom, pullback.diagonal_fst]
      rfl
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd,
        ← ObjectProperty.FullSubcategory.comp_hom, pullback.diagonal_snd]
      rfl
  have sq : IsPullback (𝟙 Y.obj) (pullback.diagonal f).hom (pullback.diagonal f.hom)
      hP.isoPullback.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hw]⟩
  exact IsAffineHom.of_isPullback sq (isAffineHom_of_isClosedImmersion B S hS _ hf.1)

/-! ### Lemma 11.1 -/

variable (h06UQ : Tag06UQInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h08FA : Tag08FAInput B S hS) (hIN : Tag08INInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS) (hle : AffinePushIsLEInput B S hS)

include h06UQ h08FA in
/-- **`C_f ∈ D_qc(Y ×_X Y)`** for `f` separated (e.g. proper). -/
theorem dqc_diagCone (hf : IsProperHom f) : Dqc (pullback f f) (diagCone f) := by
  have := Dqc_isTriangulated h06UQ (pullback f f)
  have : (Dqc (pullback f f)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  exact (Dqc _).ext_of_isTriangulatedClosed₃ _
    (structureConeTriangle_distinguished (pullback.diagonal f)) (Dqc_structureObj _)
    (h08FA _ (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) _ (Dqc_structureObj Y))

/-- `LΔ_f^* Lr^* ≅ 𝟭` for a morphism `r` with `Δ_f ≫ r = 𝟙` (Stacks 0D6D; `L(𝟙)^* ≅ 𝟭`). -/
def diagPullIsoOf (r : pullback f f ⟶ Y) (hr : pullback.diagonal f ≫ r = 𝟙 Y) :
    pull r ⋙ pull (pullback.diagonal f) ≅ 𝟭 (D B S hS Y) :=
  (pullComp B S hS (pullback.diagonal f) r).symm ≪≫ eqToIso (by rw [hr]) ≪≫
    (canon B S hS).idIso Y

include h06UQ h08F4 h08FA hIN hex hle in
/-- **`C_f` is relatively perfect over `r`** for a flat `r : Y ×_X Y ⟶ Y` with `Δ_f ≫ r = 𝟙`
(either projection), `f` separated (e.g. proper).  The proof of Lemma 11.1 (module docstring). -/
theorem isRelativelyPerfect_diagCone (hf : IsProperHom f) (r : pullback f f ⟶ Y)
    (hr : IsFlatHom r) (hΔr : pullback.diagonal f ≫ r = 𝟙 Y) :
    IsRelativelyPerfect r (diagCone f) := by
  refine ⟨dqc_diagCone f h06UQ h08FA hf, fun A hA => ?_⟩
  set Δ := pullback.diagonal f
  have hK : Dbqc _ ((pull r).obj A) := dbqc_pull_of_isFlat h08F4 hex r hr hA
  have hT := ((smallEtaleDerivedTensorProduct B S hS (pullback f f)).exact_left
    ((pull r).obj A)).map_distinguished _ (structureConeTriangle_distinguished Δ)
  refine dbqc_obj₃ h06UQ hT ?_ ?_
  · exact Perfectness.dbqc_of_iso ((tensorLeftUnitor _).app _).symm hK
  · have hpf : IsIso (projectionFormulaMap Δ (structureObj Y) ((pull r).obj A)) :=
      hIN Δ (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) _ (Dqc_structureObj Y)
        _ hK.2
    have hA' : Dbqc Y ((pull Δ).obj ((pull r).obj A)) :=
      Perfectness.dbqc_of_iso ((diagPullIsoOf f r hΔr).app A).symm hA
    refine Perfectness.dbqc_of_iso
      ((asIso (projectionFormulaMap Δ (structureObj Y) ((pull r).obj A))) ≪≫ (push Δ).mapIso ((tensorLeftUnitor Y).app _)).symm ?_
    obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff _).1 hA'
    exact (Perfectness.dbqc_iff _).2 ⟨⟨a, b, isGE_push Δ _ a ha,
      isLE_push_of_isAffineHom hle Δ (isAffineHom_diagonal f hf) _ hq b hb⟩,
      h08FA _ (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) _ hq⟩

include h06UQ h08F4 h08FA hIN hex hle in
/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) with only the hypotheses its proof uses
(`f` proper and flat): `C_f` is relatively perfect for both projections `p, q : Y ×_X Y ⟶ Y`. -/
theorem lemma_11_1_of (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  ⟨isRelativelyPerfect_diagCone f h06UQ h08F4 h08FA hIN hex hle hf _
      (isFlat_of_isPullback' (IsPullback.of_hasPullback f f).flip hfl) (pullback.diagonal_fst f),
    isRelativelyPerfect_diagCone f h06UQ h08F4 h08FA hIN hex hle hf _
      (isFlat_of_isPullback' (IsPullback.of_hasPullback f f) hfl) (pullback.diagonal_snd f)⟩

include h06UQ h08F4 h08FA hIN hex hle in
/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`).  Let `f : Y ⟶ X` be a proper flat
morphism of Noetherian algebraic spaces and `C_f` the cone of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`.  Then `C_f` is relatively perfect for both projections
`p, q : Y ×_X Y ⟶ Y`.  Inputs: Stacks 06UQ, 08F4, 08FA, 08IN, 08F7/073H, exactness of flat
pullback. -/
theorem lemma_11_1 (hZ : B.Contains (⊤_ Scheme.{u})) (_hX : IsNoetherianSpace hZ X)
    (_hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  lemma_11_1_of f h06UQ h08F4 h08FA hIN hex hle hf hfl

end RelativeFM.Spaces.Elliptic
