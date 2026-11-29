/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import FourierMukai.Prelim.BaseChangeMates

/-!
# Invertibility of the `^*`-`_*` base change map under horizontal pasting, objectwise

Guisado Villalgordo–Lank (GL26), §7.2, proof of **Lemma 7.20**
(`lem:characterize_tor-independence`), (1) ⟹ (3): the reduction to affine schemes uses
Lemma 7.17 (`lem:base_change_mates_pasting`, `PullPushData.lemma_7_17_theta`) to compare the
base change maps `θ` of the squares of a cube.
This file draws the objectwise consequences, for any `PullPushData`:

* `theta_vert_comp_app`: Lemma 7.17 (1) at an object,
  `θ_rect(E) = (pullComp) ∘ L(h')^*θ_r(E) ∘ θ_l(Lg^*E) ∘ (pullComp)`;
* `isIso_theta_vert_comp_app`: `θ_r(E)` and `θ_l(Lg^*E)` invertible ⟹ `θ_rect(E)` invertible;
* `isIso_theta_left_app_of_vert_comp`: `θ_rect(E)` and `θ_r(E)` invertible ⟹ `θ_l(Lg^*E)`
  invertible;
* `isIso_theta_app_congr`: `θ` at an object only depends on the four morphisms of the square up to
  equality;
* `isIso_theta_left_app_of_two_decompositions`: the cube argument of GL26's proof (the diagram
  `diag:two_rect_factorizations`): a rectangle decomposed in two ways `sl₁ ∘ sr₁`, `sl₂ ∘ sr₂`; if
  `θ_{sr₁}(E)`, `θ_{sl₁}(Lg₁^*E)` and `θ_{sr₂}(E)` are invertible, so is `θ_{sl₂}(Lg₂^*E)`.

Conventions of `FourierMukai/Prelim/BaseChangeMates.lean` (Mathlib's `CommSq.vert_comp` is GL26's
horizontal pasting).  No inputs.
-/

@[expose] public section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

section Pasting

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:base_change_mates_pasting`) at an object `E`. -/
theorem theta_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (E : P.obj X) :
    (P.theta (sl.vert_comp sr)).app E =
      (P.pullComp h' h).hom.app ((P.push f).obj E) ≫ (P.pull h').map ((P.theta sr).app E) ≫
        (P.theta sl).app ((P.pull g).obj E) ≫ (P.push f'').map ((P.pullComp g' g).inv.app E) := by
  rw [P.lemma_7_17_theta sl sr]
  simp

/-- `θ_r(E)` and `θ_l(Lg^*E)` invertible ⟹ `θ_rect(E)` invertible. -/
theorem isIso_theta_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (E : P.obj X)
    (hr : IsIso ((P.theta sr).app E)) (hl : IsIso ((P.theta sl).app ((P.pull g).obj E))) :
    IsIso ((P.theta (sl.vert_comp sr)).app E) := by
  rw [P.theta_vert_comp_app sl sr E]
  infer_instance

/-- `θ_rect(E)` and `θ_r(E)` invertible ⟹ `θ_l(Lg^*E)` invertible. -/
theorem isIso_theta_left_app_of_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    (E : P.obj X) (hrect : IsIso ((P.theta (sl.vert_comp sr)).app E))
    (hr : IsIso ((P.theta sr).app E)) : IsIso ((P.theta sl).app ((P.pull g).obj E)) := by
  rw [P.theta_vert_comp_app sl sr E] at hrect
  have h₁ : IsIso ((P.pull h').map ((P.theta sr).app E) ≫ (P.theta sl).app ((P.pull g).obj E) ≫
      (P.push f'').map ((P.pullComp g' g).inv.app E)) :=
    IsIso.of_isIso_comp_left ((P.pullComp h' h).hom.app ((P.push f).obj E)) _
  have h₂ : IsIso ((P.theta sl).app ((P.pull g).obj E) ≫
      (P.push f'').map ((P.pullComp g' g).inv.app E)) :=
    IsIso.of_isIso_comp_left ((P.pull h').map ((P.theta sr).app E)) _
  exact IsIso.of_isIso_comp_right _ ((P.push f'').map ((P.pullComp g' g).inv.app E))

end Pasting

/-- `θ` at an object depends on the four morphisms of the square only up to equality. -/
theorem isIso_theta_app_congr {X' X Z' Z : S} {p₁ p₂ : X ⟶ Z} {q₁ q₂ : Z' ⟶ Z}
    {p'₁ p'₂ : X' ⟶ Z'} {q'₁ q'₂ : X' ⟶ X} (hp : p₁ = p₂) (hq : q₁ = q₂) (hp' : p'₁ = p'₂)
    (hq' : q'₁ = q'₂) (sq₁ : CommSq p'₁ q'₁ q₁ p₁) (sq₂ : CommSq p'₂ q'₂ q₂ p₂) (E : P.obj X) :
    IsIso ((P.theta sq₁).app E) ↔ IsIso ((P.theta sq₂).app E) := by
  subst hp hq hp' hq'
  rfl

/-- **The cube argument** of GL26's proof of Lemma 7.20 (diagram `diag:two_rect_factorizations`):
a rectangle with outer edges `f'' : X'' ⟶ Y''`, `f : X ⟶ Y` decomposed in two ways,
`sl₁ ∘ sr₁` (through `X₁'`, `Y₁'`) and `sl₂ ∘ sr₂` (through `X₂'`, `Y₂'`), with the same composite
edges.  If `θ_{sr₁}(E)`, `θ_{sl₁}(Lg₁^*E)` and `θ_{sr₂}(E)` are invertible, so is
`θ_{sl₂}(Lg₂^*E)`.  (In GL26's proof `sr₁` is the given square, `sl₁` and `sr₂` are étale base
changes, Lemma 7.19, and `sl₂` is the base-changed square.) -/
theorem isIso_theta_left_app_of_two_decompositions {X'' X₁' X₂' X Y'' Y₁' Y₂' Y : S}
    {g₁' : X'' ⟶ X₁'} {g₁ : X₁' ⟶ X} {h₁' : Y'' ⟶ Y₁'} {h₁ : Y₁' ⟶ Y}
    {g₂' : X'' ⟶ X₂'} {g₂ : X₂' ⟶ X} {h₂' : Y'' ⟶ Y₂'} {h₂ : Y₂' ⟶ Y}
    {f'' : X'' ⟶ Y''} {f₁' : X₁' ⟶ Y₁'} {f₂' : X₂' ⟶ Y₂'} {f : X ⟶ Y}
    (sl₁ : CommSq f'' g₁' h₁' f₁') (sr₁ : CommSq f₁' g₁ h₁ f)
    (sl₂ : CommSq f'' g₂' h₂' f₂') (sr₂ : CommSq f₂' g₂ h₂ f)
    (hg : g₁' ≫ g₁ = g₂' ≫ g₂) (hh : h₁' ≫ h₁ = h₂' ≫ h₂) (E : P.obj X)
    (hr₁ : IsIso ((P.theta sr₁).app E)) (hl₁ : IsIso ((P.theta sl₁).app ((P.pull g₁).obj E)))
    (hr₂ : IsIso ((P.theta sr₂).app E)) :
    IsIso ((P.theta sl₂).app ((P.pull g₂).obj E)) := by
  have h₁ := P.isIso_theta_vert_comp_app sl₁ sr₁ E hr₁ hl₁
  have h₂ : IsIso ((P.theta (sl₂.vert_comp sr₂)).app E) :=
    (P.isIso_theta_app_congr rfl hh rfl hg (sl₁.vert_comp sr₁) (sl₂.vert_comp sr₂) E).1 h₁
  exact P.isIso_theta_left_app_of_vert_comp sl₂ sr₂ E h₂ hr₂

end RelativeFM.BaseChangeMates.PullPushData
