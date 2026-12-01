/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.RelativeDual
import Spaces.BaseChangeAdjoints.MonoidalBaseChange
import Spaces.BaseChangeAdjoints.InternalHomBaseChange
import Spaces.Reflexive.QcBridge
import Spaces.Reflexive.Pullback
import Spaces.QuasiPerfectRest.Prop512Perfect

/-!
# GL26 Lemma 9.2 (`lem:base_change_relative_dualizing_complex`)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9,
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): the steps of GL26's proof that concern
the morphism `θ_E` itself (`relativeDualBaseChange`) and the adjunctions of `lemma_2_13` on `D_qc`,
in the form required by the categorical core `isIso_map_whiskerRight_of_evaluation`
(`InternalHomBaseChange.lean`).

## Main results

* `pullMonoidal_μ`: the tensorator of `Lg^*` (`pullMonoidal`) is the inverse of Stacks 07A4.
* `homEquiv_symm_qcHomPullbackMap`: the pullback–Hom morphism of GL26 Lemma 2.16 (Stacks 08JF) is
  adjoint to `Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G`.
* `homEquiv_symm_relativeDualBaseChange`: **`θ_E` is adjoint to**
  `L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅ (f')^×𝒪`, the property of `θ_E`
  used in GL26's diagram `diag:relative_dual_base_change_compatibility`.
* `adj_eq_pullQcPushQcAdj`, `isIso_projectionFormulaMap_lemma_2_13`: the adjunction `Lf^* ⊣ Rf_*`
  of `lemma_2_13` is `pullQcPushQcAdj`, so its projection maps are invertible (Stacks 08IN).
* `isIso_pushQc_map_whiskerRight_relativeDualBaseChange`: **`Rf'_*(θ_E ⊗ L(g')^*P₀)` is an
  isomorphism** for perfect `P₀` with `Rf_*(P₀^∨ ⊗ E)` perfect (`isIso_map_whiskerRight_of_mates`).
  The proof does not use Lemma 9.1 (`β_□` is not assumed invertible).

## Inputs

Those of `RelativeDual.lean`, `Mates.PullTensorAssocInput`, `Mates.PullTensorBraidingInput`,
`Mates.PullTensorCompInput`, `BaseChange.CompIsoAgreeInput`, `BaseChange.Tag08INInput`,
`Mates.TensorHomDiagonalPerfectInput`, `Spaces.Tag0A8AInput`.

## Non-vacuity

`Spaces/BaseChangeAdjoints/NonVacuity.lean` (`lemma_9_2_nonVacuity`): the identity square of a
quasi-compact quasi-separated space with coherators satisfies the hypotheses.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space RelativeFM.BaseChangeMates
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Reflexive

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hassoc : PullTensorAssocInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h08F5 : Tag08F5Input B S hS)

/-- The tensorator of the monoidal functor `Lg^*` (`pullMonoidal`) is the inverse of the
isomorphism of Stacks 07A4. -/
theorem pullMonoidal_μ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (K L : D B S hS X) :
    letI := monoidalD X; letI := monoidalD X'; letI := pullMonoidal hassoc g
    μ (pull g) K L = (pullTensor g K L).inv := by
  let := monoidalD X; let := monoidalD X'; let := pullMonoidal hassoc g
  have h := Monoidal.μ_δ (pull g) K L
  rw [pullMonoidal_δ] at h
  exact (Iso.comp_hom_eq_id (pullTensor g K L)).1 h

-- The unifier needs a deeper recursion to match `pullQc` with `pull` in `D_qc` (as in
-- `Reflexive.QcBridge`).
set_option maxRecDepth 10000 in
/-- **The pullback–Hom morphism of GL26 Lemma 2.16 (Stacks 08JF) is adjoint to the pullback of the
evaluation**: under `- ⊗ Lg^*E ⊣ 𝐑𝓗om(Lg^*E, -)` on `D_qc(X')`, `qcHomPullbackMap` is adjoint to
`Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G` (the tensorator of `pullQcMonoidal`
followed by `Lg^*` of the evaluation).  From AxiomMath's description of the map of Stacks 08I3
(`Reflexive.transpose_pull_map_comp`). -/
theorem homEquiv_symm_qcHomPullbackMap {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QX' : D B S hS X' ⥤ (Dqc X').FullSubcategory} (adjX' : (Dqc X').ι ⊣ QX')
    (E G : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X h08F5; letI := monoidalDqc X' h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 g
    ((tensorQcRightQcHomAdj h08F5 adjX' ((pullQc h08F4 g).obj E)).homEquiv _ _).symm
        (qcHomPullbackMap h08F4 g adjX adjX' E G) =
      μ (pullQc h08F4 g) ((qcHom adjX E).obj G) E ≫
        (pullQc h08F4 g).map ((tensorQcRightQcHomAdj h08F5 adjX E).counit.app G) := by
  let := monoidalDqc X h08F5; let := monoidalDqc X' h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 g
  apply (Dqc X').ι.map_injective
  rw [ι_map_homEquiv_symm]
  erw [qcHomPullbackMap_comp_counit]
  change transpose _ = _
  erw [transpose_pull_map_comp]
  have h1 : transpose (adjX.counit.app (sheafHomObj E.obj G.obj)) =
      (Dqc X).ι.map ((tensorQcRightQcHomAdj h08F5 adjX E).counit.app G) := by
    rw [ι_map_counit_tensorQcRightQcHomAdj, transpose, Adjunction.homEquiv_counit]
    rfl
  have h2 : (μ (pullQc h08F4 g) ((qcHom adjX E).obj G) E).hom =
      (pullTensor g ((qcHom adjX E).obj G).obj E.obj).inv :=
    pullMonoidal_μ hassoc g _ _
  rw [h1]
  change _ = (μ (pullQc h08F4 g) ((qcHom adjX E).obj G) E).hom ≫ _
  rw [h2]
  rfl

variable (h08FA : Tag08FAInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)
  {hZ : B.Contains (⊤_ Scheme.{u})}
  {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((lemma_2_13 hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- **The morphism `θ_E` of Lemma 9.2 is adjoint to the pulled-back evaluation followed by
`β_{f,g}(𝒪_S)`**: under `- ⊗ L(g')^*E ⊣ 𝐑𝓗om(L(g')^*E, -)` on `D_qc(Y')`,
`relativeDualBaseChange … E` is adjoint to
`L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ≅ L(g')^*(𝐑𝓗om(E, f^×𝒪) ⊗ E) ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅
(f')^×𝒪`. -/
theorem homEquiv_symm_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    letI := monoidalDqc Y.obj h08F5; letI := monoidalDqc Y'.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 g'.hom
    ((tensorQcRightQcHomAdj h08F5 adjY' ((pullQc h08F4 g'.hom).obj E)).homEquiv _ _).symm
        (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E) =
      μ (pullQc h08F4 g'.hom)
          ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj))) E ≫
        (pullQc h08F4 g'.hom).map ((tensorQcRightQcHomAdj h08F5 adjY E).counit.app
          ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj))) ≫
        (upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj) ≫
        (upperTimes h08FA h0E55 f').map (pullStructureQcIso h08F4 g.hom).hom := by
  let := monoidalDqc Y.obj h08F5; let := monoidalDqc Y'.obj h08F5
  let := pullQcMonoidal hassoc h08F4 h08F5 g'.hom
  unfold relativeDualBaseChange
  rw [Adjunction.homEquiv_naturality_right_symm, homEquiv_symm_qcHomPullbackMap hassoc h08F4 h08F5]
  exact Category.assoc _ _ _

/-- The adjunction `Lf^* ⊣ Rf_*` of `lemma_2_13` on `D_qc` is `pullQcPushQcAdj` (both have the
counit of `D(𝒪)`). -/
theorem adj_eq_pullQcPushQcAdj {Y X : Sp B S hS hZ} (f : Y ⟶ X) :
    ((lemma_2_13 hZ h08F4 h08FA).adj f : pullQc h08F4 f.hom ⊣
      pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs) =
      QuasiPerfect.pullQcPushQcAdj h08F4 h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs := by
  apply Adjunction.ext_counit
  ext M
  exact (QuasiPerfectRest.pullQcPushQcAdj_counit_app_hom h08F4 h08FA f.hom _ _ M).symm

variable (hbraid : PullTensorBraidingInput B S hS) (h08IN : BaseChange.Tag08INInput B S hS)

include hassoc hbraid h08IN in
/-- **The projection maps of `Lk^* ⊣ Rk_*` on `D_qc`** (`lemma_2_13`) are invertible (Stacks 08IN,
`QuasiPerfectRest.isIso_projectionMapRight`; the adjunction is `pullQcPushQcAdj`,
`adj_eq_pullQcPushQcAdj`). -/
theorem isIso_projectionFormulaMap_lemma_2_13 {T U : Sp B S hS hZ} (k : T ⟶ U)
    (K : (Dqc T.obj).FullSubcategory) (Z : (Dqc U.obj).FullSubcategory) :
    letI := monoidalDqc T.obj h08F5; letI := monoidalDqc U.obj h08F5
    letI := pullQcMonoidal hassoc h08F4 h08F5 k.hom
    IsIso (MonoidalProjectionFormula.projectionFormulaMap (F := pullQc h08F4 k.hom)
      (G := pushQc h08FA k.hom (isQcqsHom k).qc (isQcqsHom k).qs)
      ((lemma_2_13 hZ h08F4 h08FA).adj k) K Z) := by
  let := monoidalDqc T.obj h08F5; let := monoidalDqc U.obj h08F5
  let := (symmetricDqc T.obj h08F5).toBraidedCategory
  let := (symmetricDqc U.obj h08F5).toBraidedCategory
  let := pullQcBraided hassoc hbraid h08F4 h08F5 k.hom
  have : ∀ (I : (Dqc T.obj).FullSubcategory) (L : (Dqc U.obj).FullSubcategory),
      IsIso (projectionMapRight (QuasiPerfect.pullQcPushQcAdj h08F4 h08FA k.hom
        (isQcqsHom k).qc (isQcqsHom k).qs) I L) :=
    isIso_projectionMapRight hassoc hbraid h08F4 h08F5 h08FA h08IN k.hom _ _
  rw [adj_eq_pullQcPushQcAdj]
  exact isIso_projectionFormulaMap _ K Z

variable (hcomp : PullTensorCompInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hT : TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)

set_option maxRecDepth 10000 in
include hassoc hbraid hcomp hA h08IN hT in
/-- **GL26 Lemma 9.2, the twisted statement** (`lem:base_change_relative_dualizing_complex`, the
step of the proof through diagram `diag:relative_dual_base_change_compatibility`): for a perfect
`P₀ ∈ D_qc(Y)` such that `Rf_*(P₀^∨ ⊗ E)` is perfect, `Rf'_*(θ_E ⊗ L(g')^*P₀)` is an isomorphism.

This is the categorical core `isIso_map_whiskerRight_of_mates` at the adjunctions `Lk^* ⊣ Rk_*` of
`lemma_2_13` and `Rk_* ⊣ k^×` (`upperTimesAdj`), the monoidal `λ_□` of `lemma_2_13`
(`isMonoidal_lam_qc`, so `θ_□ = mate(λ_□)` is monoidal by doctrinal adjunction), the trace
compatibility of `β_□ = mate(θ_□⁻¹)` (Stacks 0E5L, `mateEquiv_inv_trace`), the internal Homs
`𝐑𝓗om(E, f^×𝒪)` and `𝐑𝓗om(L(g')^*E, (f')^×𝒪)` with their evaluations, and the description of `θ_E`
by its adjoint (`homEquiv_symm_relativeDualBaseChange`).  The projection maps are invertible by
Stacks 08IN (`isIso_projectionFormulaMap_lemma_2_13`); the dual of a perfect complex is Stacks 0FPV
(`Mates.exactPairingDqc`).  `β_□` is not assumed invertible: Lemma 9.1 is not used. -/theorem isIso_pushQc_map_whiskerRight_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory)
    (P₀ : (Dqc Y.obj).FullSubcategory) (hP₀ : Perf Y.obj P₀.obj)
    (hK : Perf X.obj ((pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      ((tensorQc h08F5 (dualQc h0A8A P₀ hP₀)).obj E)).obj) :
    letI := monoidalDqc Y'.obj h08F5
    IsIso ((pushQc h08FA f'.hom (isQcqsHom f').qc (isQcqsHom f').qs).map
      (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E ▷
        (pullQc h08F4 g'.hom).obj P₀)) := by
  let := monoidalDqc X.obj h08F5; let := monoidalDqc Y.obj h08F5
  let := monoidalDqc X'.obj h08F5; let := monoidalDqc Y'.obj h08F5
  let := (symmetricDqc X.obj h08F5).toBraidedCategory
  let := (symmetricDqc Y.obj h08F5).toBraidedCategory
  let := (symmetricDqc X'.obj h08F5).toBraidedCategory
  let := (symmetricDqc Y'.obj h08F5).toBraidedCategory
  let := pullQcBraided hassoc hbraid h08F4 h08F5 f.hom
  let := pullQcBraided hassoc hbraid h08F4 h08F5 f'.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 g.hom
  let := pullQcMonoidal hassoc h08F4 h08F5 g'.hom
  let := Mates.exactPairingDqc hT h08F5 h0A8A P₀ hP₀
  let _ : ExactPairing (dualQc h0A8A P₀ hP₀) P₀ := BraidedCategory.exactPairing_swap _ _
  let _ : ExactPairing ((pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      (dualQc h0A8A P₀ hP₀ ⊗ E)) (Mates.dualQc h0A8A _ hK) :=
    Mates.exactPairingDqc hT h08F5 h0A8A _ hK
  have := isIso_projectionFormulaMap_lemma_2_13 hassoc h08F4 h08F5 h08FA hbraid h08IN f
  have := isIso_projectionFormulaMap_lemma_2_13 hassoc h08F4 h08F5 h08FA hbraid h08IN f'
  have := isMonoidal_lam_qc hassoc hcomp hA h08F4 h08F5 h08FA (commSq_of_isPullback sq)
  exact isIso_map_whiskerRight_of_mates (F := pullQc h08F4 f.hom)
    (G := pushQc h08FA f.hom (isQcqsHom f).qc (isQcqsHom f).qs)
    ((lemma_2_13 hZ h08F4 h08FA).adj f) (upperTimesAdj h08F4 h08FA h0E55 f)
    (F' := pullQc h08F4 f'.hom) (G' := pushQc h08FA f'.hom (isQcqsHom f').qc (isQcqsHom f').qs)
    ((lemma_2_13 hZ h08F4 h08FA).adj f') (upperTimesAdj h08F4 h08FA h0E55 f')
    (u := pullQc h08F4 g.hom) (v := pullQc h08F4 g'.hom)
    ((lemma_2_13 hZ h08F4 h08FA).lam (commSq_of_isPullback sq)).hom hθ
    (pullStructureQcIso h08F4 g.hom)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj h08F5 adjY E) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj h08F5 adjY' _) _)
    (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E)
    ((Adjunction.homEquiv_counit _ _ _ _).symm.trans
      (homEquiv_symm_relativeDualBaseChange hassoc h08F4 h08F5 h08FA h0E55 sq hθ adjY adjY' E))
    (dualQc h0A8A P₀ hP₀) P₀ (Mates.dualQc h0A8A _ hK)

end RelativeFM.Spaces.BaseChangeAdjoints
