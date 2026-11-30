/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import FourierMukai.Prelim.BaseChangeMates
import Spaces.QuasiPerfectRest.BidualityPush
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import Spaces.BaseChangeAdjoints.MonoidalMate

/-!
# Internal Homs, monoidal functors and the trace: categorical steps of GL26 Lemma 9.2

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9,
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`).  GL26's proof compares two duality
isomorphisms through the commutative diagram `diag:relative_dual_base_change_compatibility`, using
Stacks 0E5L (compatibility of the base change map `β` with traces) and the uniqueness of the
morphism adjoint to a given pairing.  This file records the steps that are pure category theory,
in the language of `Spaces/QuasiPerfectRest/BidualityPush.lean`: an *internal Hom from `K` to `L`*
is an object `I` with an evaluation `e : I ⊗ K ⟶ L` such that `g ↦ g ▷ K ≫ e` is bijective on
`Hom(T, I)` for every `T`.

## Main results

* `isIso_of_whiskerRight_comp_eq`: a morphism between two internal Homs from `K` to `L` commuting
  with the evaluations is an isomorphism.
* `bijective_map_evaluation`: a monoidal functor `F` carries an internal Hom from a dualizable `K`
  into `𝟙` to an internal Hom from `F K` into `𝟙`, with evaluation
  `F I ⊗ F K ⟶ F(I ⊗ K) ⟶ F 𝟙 ⟶ 𝟙` (duals are preserved: AxiomMath's `ExactPairing.map`).
* `pushPairing_eq_μ`: the pairing `G I ⊗ G K ⟶ G (I ⊗ K)` of `BidualityPush.lean` (projection
  map, then counit) is the tensorator of the lax monoidal structure of the right adjoint `G`
  (Mathlib's `Adjunction.rightAdjointLaxMonoidal`), i.e. the relative cup product (Stacks 0B6C).
* `PullPushData.theta_comp_map_beta_comp_counit`: **Stacks 0E5L, categorically**: for a square of
  a `PullPushData` with invertible `θ_□` and right adjoints `p^×`, `(p')^×` of the pushforwards, the
  base change map `β_□ = mate(θ_□⁻¹)` is compatible with the traces (the counits):
  `θ ≫ Rp'_*(β_M) ≫ Tr_{p'} = Lq^*(Tr_p)`.

Mathlib and AxiomMath's monoidal-category statements only; nothing is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe v₁ v₂ u₁ u₂

section InternalHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- **A morphism between internal Homs commuting with the evaluations is an isomorphism.**  If
`e₁ : I₁ ⊗ K ⟶ L` and `e₂ : I₂ ⊗ K ⟶ L` exhibit `I₁`, `I₂` as internal Homs from `K` to `L` and
`φ ▷ K ≫ e₂ = e₁`, then `φ : I₁ ⟶ I₂` is an isomorphism. -/
theorem isIso_of_whiskerRight_comp_eq {K L I₁ I₂ : C} {e₁ : I₁ ⊗ K ⟶ L} {e₂ : I₂ ⊗ K ⟶ L}
    (h₁ : ∀ T : C, Function.Bijective fun g : T ⟶ I₁ => g ▷ K ≫ e₁)
    (h₂ : ∀ T : C, Function.Bijective fun g : T ⟶ I₂ => g ▷ K ≫ e₂)
    (φ : I₁ ⟶ I₂) (hφ : φ ▷ K ≫ e₂ = e₁) : IsIso φ := by
  obtain ⟨e, he⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e₁ e₂ h₁ h₂
  have : φ = e.hom := (h₂ I₁).injective (hφ.trans he.symm)
  rw [this]
  infer_instance

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- **A monoidal functor carries an internal Hom into `𝟙` out of a dualizable object to an internal
Hom into `𝟙`.**  If `K` has a left dual `K'` and `e : I ⊗ K ⟶ 𝟙` exhibits `I` as an internal Hom
from `K` to `𝟙`, then `F I` is an internal Hom from `F K` to `𝟙`, with evaluation
`F I ⊗ F K ⟶ F(I ⊗ K) ⟶ F 𝟙 ⟶ 𝟙`.  (`I ≅ K'` compatibly with the evaluations, and `F K'` is a
left dual of `F K`, AxiomMath's `ExactPairing.map`.) -/
theorem bijective_map_evaluation (F : C ⥤ D) [F.Monoidal] {K I : C} (K' : C) [ExactPairing K K']
    {e : I ⊗ K ⟶ 𝟙_ C} (h : ∀ T : C, Function.Bijective fun g : T ⟶ I => g ▷ K ≫ e) (T : D) :
    Function.Bijective fun g : T ⟶ F.obj I =>
      g ▷ F.obj K ≫ LaxMonoidal.μ F I K ≫ F.map e ≫ OplaxMonoidal.η F := by
  obtain ⟨i, hi⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e (ε_ K K') h
    (QuasiPerfectRest.bijective_whiskerRight_comp_evaluation K K')
  letI := ExactPairing.map F K K'
  have hf : (fun g : T ⟶ F.obj I =>
      g ▷ F.obj K ≫ LaxMonoidal.μ F I K ≫ F.map e ≫ OplaxMonoidal.η F) =
      (fun g' : T ⟶ F.obj K' => g' ▷ F.obj K ≫ ε_ (F.obj K) (F.obj K')) ∘
        fun g => g ≫ F.map i.hom := by
    funext g
    simp only [Function.comp_apply, ExactPairing.map_evaluation, comp_whiskerRight,
      Category.assoc, ← hi, Functor.map_comp, LaxMonoidal.μ_natural_left_assoc]
  rw [hf]
  exact (QuasiPerfectRest.bijective_whiskerRight_comp_evaluation (F.obj K) (F.obj K') T).comp
    ⟨fun a b hab => by simpa using congrArg (· ≫ F.map i.inv) hab,
      fun y => ⟨y ≫ F.map i.inv, by simp [← Functor.map_comp]⟩⟩

end InternalHom

section CupProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The pairing of `BidualityPush.lean` is the relative cup product**: `pushPairing adj I K`
(the projection map `G I ⊗ G K ⟶ G (F G I ⊗ K)` followed by `G` of the counit) is the tensorator
`μ G I K` of the lax monoidal structure `Adjunction.rightAdjointLaxMonoidal` of the right adjoint
`G` (Stacks 0B6C: both are adjoint to `F(G I ⊗ G K) ≅ F G I ⊗ F G K ⟶ I ⊗ K`). -/
theorem pushPairing_eq_μ (I K : D) :
    letI := adj.rightAdjointLaxMonoidal
    QuasiPerfectRest.pushPairing adj I K = LaxMonoidal.μ G I K := by
  let := adj.rightAdjointLaxMonoidal
  apply MonoidalProjectionFormula.ext_of_counit adj
  rw [map_rightAdjointLaxMonoidal_μ_comp_counit, QuasiPerfectRest.pushPairing, Functor.map_comp,
    Category.assoc, MonoidalProjectionFormula.counit_naturality',
    MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit_assoc, whisker_exchange,
    tensorHom_def]

end CupProduct

/-! ### Stacks 0E5L -/

namespace PullPushData

open RelativeFM.BaseChangeMates

variable {S : Type*} [Category S] (P : PullPushData S)
variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

attribute [local instance] PullPushData.cat

/-- **Stacks 0E5L** (the base change map is compatible with the traces), for a square
`q' ≫ p = p' ≫ q` of a `PullPushData` with invertible `θ_□` and right adjoints `p^× = Cp`,
`(p')^× = Cp'` of the pushforwards: `θ_{p^× M} ≫ Rp'_*(β_M) ≫ Tr_{p'}(Lq^*M) = Lq^*(Tr_p M)`, where
`Tr` is the counit of `Rp_* ⊣ p^×` and `β = mate(θ⁻¹)` (`PullPushData.beta`). -/
theorem theta_comp_map_beta_comp_counit (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] (M : P.obj Z) :
    (P.theta sq).app (Cp.obj M) ≫ (P.push p').map ((P.beta sq cp cp').app M) ≫
        cp'.counit.app ((P.pull q).obj M) =
      (P.pull q).map (cp.counit.app M) := by
  have h := mateEquiv_counit cp cp' (inv (P.theta sq)) M
  rw [PullPushData.beta]
  erw [h]
  simp

end PullPushData

end RelativeFM.Spaces.BaseChangeAdjoints
