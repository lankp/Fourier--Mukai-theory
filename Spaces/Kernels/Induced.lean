/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.IntegralTransform
import Spaces.LP26.Recollement
import Spaces.Mates.Qcqs
import Spaces.QuasiPerfectRest.Proposition512

/-!
# GL26 Definition C.3: 2-morphisms induced by morphisms of kernels

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Appendix C,
**Definition C.3** (`cmp:def:induced`).  Let `f_i : Y_i ⟶ S` be proper flat morphisms of Noetherian
algebraic spaces and `f'₂ : Y₁ ×_S Y₂ ⟶ Y₁`, `f'₁ : Y₁ ×_S Y₂ ⟶ Y₂` the projections.  A morphism
`w : M ⟶ N` in `D_qc(Y₁ ×_S Y₂)` induces `Φ_w : Φ_M ⇒ Φ_N` with components
`(Φ_w)_A = R(f'₁)_*(L(f'₂)^*A ⊗^L w)`; a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism of
kernels** if it is of the form `Φ_w`.

## What is defined

* `spanTransformMap p q w : spanTransform p q M ⟶ spanTransform p q N` for a span
  `Y₁ ←p− W −q→ Y₂`, and `transformOverMap g₁ g₂ w` for `W = Y₁ ×_Z Y₂`: GL26's `Φ_w`, with
  components `Rq_*(Lp^*A ⊗^L w)` (`transformOverMap_app`).  It is functorial in `w`
  (`transformOverMap_id`, `transformOverMap_comp`).
* `IsInducedByKernelMorphism α`: `α = Φ_w` for some `w`.
* `spanTransform_commShift`: `Φ_K` commutes with the shifts (from `Lp^*`, `- ⊗^L K`, `Rq_*`).
* `InducedCommShiftStatement` (statement only): `Φ_w` commutes with the shifts, i.e. is a
  2-morphism of `Triang` (Definition B.6, `def:trinat_trans`; Mathlib's `NatTrans.CommShift`), for
  the shift structures `spanTransform_commShift` of `Φ_M`, `Φ_N`.

## Deviations

* `Φ_w` is defined on all of `D(𝒪_{Y₁})` and for any kernels (GL26: `A ∈ D_qc(Y₁)`, `M, N` in
  `D_qc`, `f_i` proper flat between Noetherian spaces); the hypotheses are not needed to define it.
* GL26 calls `Φ_w` a 2-morphism in `Triang`.  That it commutes with the shifts is
  `InducedCommShiftStatement`, not proved here: AxiomMath's derived tensor product gives the
  compatibility of `- ⊗^L L` with the shifts for each `L` separately
  (`DerivedTensorProduct.commShift_left`), not its naturality in `L`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Kernels

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- **`Φ_w`** for a span `Y₁ ←p− W −q→ Y₂` and a morphism `w : M ⟶ N` in `D(𝒪_W)`: the natural
transformation `Rq_*(Lp^*(-) ⊗^L M) ⟶ Rq_*(Lp^*(-) ⊗^L N)` with components `Rq_*(Lp^*A ⊗^L w)`. -/
def spanTransformMap {M N : D B S hS W} (w : M ⟶ N) : spanTransform p q M ⟶ spanTransform p q N :=
  Functor.whiskerLeft (pull p) (Functor.whiskerRight ((tensor W).flip.map w) (push q))

theorem spanTransformMap_app {M N : D B S hS W} (w : M ⟶ N) (A : D B S hS Y₁) :
    (spanTransformMap p q w).app A = (push q).map (((tensor W).obj ((pull p).obj A)).map w) :=
  rfl

@[simp]
theorem spanTransformMap_id (M : D B S hS W) : spanTransformMap p q (𝟙 M) = 𝟙 _ := by
  ext A
  simp [spanTransformMap_app]; rfl

@[simp]
theorem spanTransformMap_comp {M N P : D B S hS W} (w : M ⟶ N) (w' : N ⟶ P) :
    spanTransformMap p q (w ≫ w') = spanTransformMap p q w ≫ spanTransformMap p q w' := by
  ext A
  simp [spanTransformMap_app]; rfl

end Span

section Over

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)

/-- **Definition C.3** (`cmp:def:induced`): the 2-morphism `Φ_w : Φ_M ⇒ Φ_N` induced by a
morphism of kernels `w : M ⟶ N` in `D(𝒪_{Y₁ ×_Z Y₂})`, with components
`(Φ_w)_A = R(f'₁)_*(L(f'₂)^*A ⊗^L w)` (`transformOverMap_app`; `f'₂ = pullback.fst g₁ g₂`,
`f'₁ = pullback.snd g₁ g₂`). -/
def transformOverMap {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N :=
  spanTransformMap (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) w

theorem transformOverMap_app {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (A : D B S hS Y₁) :
    (transformOverMap g₁ g₂ w).app A =
      (push (pullback.snd g₁ g₂)).map
        (((tensor _).obj ((pull (pullback.fst g₁ g₂)).obj A)).map w) :=
  rfl

@[simp]
theorem transformOverMap_id (M : D B S hS (pullback g₁ g₂)) :
    transformOverMap g₁ g₂ (𝟙 M) = 𝟙 _ :=
  spanTransformMap_id _ _ M

@[simp]
theorem transformOverMap_comp {M N P : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (w' : N ⟶ P) :
    transformOverMap g₁ g₂ (w ≫ w') = transformOverMap g₁ g₂ w ≫ transformOverMap g₁ g₂ w' :=
  spanTransformMap_comp _ _ w w'

/-- **Definition C.3** (`cmp:def:induced`): a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism
of kernels** if it is `Φ_w` for some `w : M ⟶ N`. -/
def IsInducedByKernelMorphism {M N : D B S hS (pullback g₁ g₂)}
    (α : transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N) : Prop :=
  ∃ w : M ⟶ N, α = transformOverMap g₁ g₂ w

end Over

/-- `Φ_K = Rq_*(Lp^*(-) ⊗^L K)` commutes with the shifts: the composite of the shift structures of
`Lp^*` (`LP26.pull_commShift`), `- ⊗^L K` (`QuasiPerfectRest.tensorFlipObj_commShift`) and `Rq_*`
(`Mates.push_commShift`). -/
instance spanTransform_commShift {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : (spanTransform p q K).CommShift ℤ :=
  inferInstanceAs ((pull p ⋙ (tensor W).flip.obj K ⋙ push q).CommShift ℤ)

/-- **Definition C.3** (`cmp:def:induced`), the clause "`Φ_w` is a 2-morphism in `Triang`"
(statement only; module docstring): for a span `Y₁ ←p− W −q→ Y₂` and `w : M ⟶ N` in `D(𝒪_W)`,
`Φ_w` commutes with the shifts (Mathlib's `NatTrans.CommShift`, GL26 Definition B.6), `Φ_M` and
`Φ_N` carrying the shift structures of `Lp^*` (`LP26.pull_commShift`), `- ⊗^L M`
(`QuasiPerfectRest.tensorFlipObj_commShift`) and `Rq_*` (`Mates.push_commShift`). -/
def InducedCommShiftStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂) {M N : D B S hS W}
    (w : M ⟶ N), NatTrans.CommShift (spanTransformMap p q w) ℤ

end RelativeFM.Spaces.Kernels
