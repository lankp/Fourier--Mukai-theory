/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as
described in the file LICENSE. -/
import FourierMukai.Prelim.MatesCalculus
import FourierMukai.Prelim.TriangTwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The calculus of mates in an arbitrary 2-category, and in `Triang`

This file formalizes, from

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*
  (GL26), Section 7, the results on mates that the paper states in an arbitrary 2-category `𝒯`,
  for an arbitrary Mathlib bicategory, and their instances `𝒯 = Triang`
  (Definition B.8, `Prelim/TriangTwoCategory.lean`):

* **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3): `Bicategorical.lemma_7_4`, with
  "mates" (Definition 7.3(1)) rendered by Mathlib's bicategorical `mateEquiv`, (2) the counit
  square `Bicategorical.CounitSquare` and (3) the unit square `Bicategorical.UnitSquare`.
  Condition (4) is in the paper only for `𝒯 = Cat` (`RelativeFM.lemma_7_4`).
* **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`): `Bicategorical.lemma_7_6`,
  Mathlib's bicategorical `iterated_mateEquiv_conjugateEquiv` restated as an equality of
  bijections.
* **Lemma 7.9** (`lem:conjugates_are_functorial`): `Bicategorical.lemma_7_9_id`,
  `Bicategorical.lemma_7_9_comp`, from Mathlib's bicategorical `conjugateEquiv_id` and
  `conjugateEquiv_comp`.
* In `Triang`: `Triang.lemma_7_4`, `Triang.lemma_7_6`, `Triang.lemma_7_9_id`,
  `Triang.lemma_7_9_comp`; and `Triang.mateEquiv_τ`, `Triang.conjugateEquiv_τ`: mates and
  conjugates in `Triang` are computed in `Cat` (they are `RelativeFM.mate` and Mathlib's
  `conjugateEquiv` of the underlying adjunctions).  In particular the mate (conjugate) of a
  trinatural transformation with respect to triadjunctions is trinatural.

Nothing is assumed.

## Deviations

* Bicategories are Mathlib's (weak) bicategories; the paper's strict 2-categories are a special
  case.  Mathlib composes 1-morphisms diagrammatically: in the square of Setup 7.3
  (`setup:mates`) with `l₁ = F ⊣ r₁ = G`, `l₂ = F' ⊣ r₂ = G'`, left side `g = H` and right
  side `h = K`, the paper's `α : F'H ⟶ KF` is `α : g ≫ l₂ ⟶ l₁ ≫ h` and `β : HG ⟶ G'K` is
  `β : r₁ ≫ g ⟶ h ≫ r₂`.  Coherence isomorphisms, identities in the paper, are inserted with
  Mathlib's `⊗≫`.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Bicategory

namespace Bicategorical

variable {B : Type*} [CategoryTheory.Bicategory B]

/-! ### Lemma 7.4 -/

section MorphAdj

variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- Condition (2) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the counit square
`ε'K ∘ F'β = Kε ∘ αG : F'HG ⟶ K` (Mathlib: `(r₁ ≫ g) ≫ l₂ ⟶ h`). -/
def CounitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h

/-- Condition (3) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory: the unit square
`G'α ∘ η'H = βF ∘ Hη : H ⟶ G'KF` (Mathlib: `g ⟶ l₁ ≫ h ≫ r₂`). -/
def UnitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) : Prop :=
  𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
    𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂)

/-- (1) ⇔ (3) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory. -/
theorem mateEquiv_eq_iff_unitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ UnitSquare adj₁ adj₂ α β := by
  have e₁ : 𝟙 g ⊗≫ g ◁ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₂.homEquiv₂ α ≫ (α_ _ _ _).hom := by
    rw [Adjunction.homEquiv₂_apply]; bicategory
  have e₂ : 𝟙 g ⊗≫ adj₁.unit ▷ g ⊗≫ l₁ ◁ β ⊗≫ 𝟙 (l₁ ≫ h ≫ r₂) =
      adj₁.homEquiv₁.symm β := by
    rw [Adjunction.homEquiv₁_symm_apply]; bicategory
  rw [UnitSquare, e₁, e₂, mateEquiv_eq_iff, eq_comm]

/-- (1) ⇔ (2) of **Lemma 7.4** (`lem:morph_adj`) in a bicategory. -/
theorem mateEquiv_eq_iff_counitSquare (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (β : r₁ ≫ g ⟶ h ≫ r₂) :
    mateEquiv adj₁ adj₂ α = β ↔ CounitSquare adj₁ adj₂ α β := by
  have e₁ : β ▷ l₂ ⊗≫ h ◁ adj₂.counit ⊗≫ 𝟙 h = adj₂.homEquiv₂.symm β := by
    rw [Adjunction.homEquiv₂_symm_apply]; bicategory
  have e₂ : 𝟙 _ ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ▷ h ⊗≫ 𝟙 h =
      (α_ _ _ _).hom ≫ adj₁.homEquiv₁ α := by
    rw [Adjunction.homEquiv₁_apply]; bicategory
  have e₃ : adj₂.homEquiv₂ ((α_ _ _ _).hom ≫ adj₁.homEquiv₁ α) = mateEquiv adj₁ adj₂ α := by
    rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply, mateEquiv_apply']
    bicategory
  rw [CounitSquare, e₁, e₂, Equiv.symm_apply_eq, e₃, eq_comm]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in an arbitrary bicategory `𝒯`.  For
adjunctions `l₁ ⊣ r₁` (the paper's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`), 1-morphisms `g` (`H`)
and `h` (`K`), and 2-morphisms `α : g ≫ l₂ ⟶ l₁ ≫ h` (`F'H ⟶ KF`) and
`β : r₁ ≫ g ⟶ h ≫ r₂` (`HG ⟶ G'K`), the following are equivalent: (1) `α` and `β` are mates
(Mathlib's `mateEquiv`); (2) the counit square commutes; (3) the unit square commutes. -/
theorem lemma_7_4 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, CounitSquare adj₁ adj₂ α β,
      UnitSquare adj₁ adj₂ α β] := by
  tfae_have 1 ↔ 2 := mateEquiv_eq_iff_counitSquare adj₁ adj₂ α β
  tfae_have 1 ↔ 3 := mateEquiv_eq_iff_unitSquare adj₁ adj₂ α β
  tfae_finish

end MorphAdj

/-! ### Lemma 7.6 -/

section ConjugatesTwice

variable {a b c d : B} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d} {u₂ : d ⟶ b}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in an arbitrary bicategory
`𝒯`.  For a square of 1-morphisms all of whose sides are right adjoints (the paper's
`q'_* = r₁`, `p'_* = u₁`, `p_* = u₂`, `q_* = r₂`, with left adjoints `l₁`, `f₁`, `f₂`, `l₂`),
taking the conjugate with respect to the composite adjunctions equals taking first the mate
with respect to `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and then the mate with respect to `f₂ ⊣ u₂`,
`f₁ ⊣ u₁`: the triangle of bijections commutes.  This is Mathlib's
`Bicategory.iterated_mateEquiv_conjugateEquiv`. -/
theorem lemma_7_6 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁) (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) := by
  ext α : 1
  exact iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄ α

end ConjugatesTwice

/-! ### Lemma 7.9 -/

section ConjugatesFunctorial

variable {c d : B} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), first formula, in an arbitrary bicategory:
the identity is self-conjugate (Mathlib's `Bicategory.conjugateEquiv_id`). -/
theorem lemma_7_9_id (adj : l ⊣ r) : conjugateEquiv adj adj (𝟙 l) = 𝟙 r :=
  conjugateEquiv_id adj

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in an arbitrary
bicategory: if `(α : l' ⟶ l, β : r ⟶ r')` and `(α' : l'' ⟶ l', β' : r' ⟶ r'')` are pairs of
conjugates, then so is `(α' ≫ α, β ≫ β')` (the paper's `(α ∘ α', β' ∘ β)`).  This is Mathlib's
`Bicategory.conjugateEquiv_comp`. -/
theorem lemma_7_9_comp (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' := by
  rw [← hα, ← hα', Bicategory.conjugateEquiv_comp]

end ConjugatesFunctorial

end Bicategorical

/-! ### Mates in `Triang` -/

namespace Triang

universe v u

section MorphAdj

variable {c d e f : TriangCat.{v, u}} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
  {l₂ : e ⟶ f} {r₂ : f ⟶ e}

/-- Mates in `Triang` are computed in `Cat`: the underlying natural transformation of the mate
of `α` with respect to triadjunctions is the mate (`RelativeFM.mate`) of the underlying natural
transformation with respect to the underlying adjunctions.  So the mate of a trinatural
transformation is trinatural. -/
theorem mateEquiv_τ (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    (mateEquiv adj₁ adj₂ α).τ =
      mate (Adjunction.toCat adj₁) (Adjunction.toCat adj₂) α.τ := by
  ext x
  simp [mateEquiv_apply', bicategoricalComp, mate]

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in `𝒯 = Triang`, for triadjunctions
`l₁ ⊣ r₁`, `l₂ ⊣ r₂` and trinatural `α : g ≫ l₂ ⟶ l₁ ≫ h`, `β : r₁ ≫ g ⟶ h ≫ r₂`. -/
theorem lemma_7_4 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, Bicategorical.CounitSquare adj₁ adj₂ α β,
      Bicategorical.UnitSquare adj₁ adj₂ α β] :=
  Bicategorical.lemma_7_4 adj₁ adj₂ α β

end MorphAdj

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in `𝒯 = Triang`. -/
theorem lemma_7_6 {a b c d : TriangCat.{v, u}} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d}
    {u₂ : d ⟶ b} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁) (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) :=
  Bicategorical.lemma_7_6 adj₁ adj₂ adj₃ adj₄

section ConjugatesFunctorial

variable {c d : TriangCat.{v, u}} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- Conjugates in `Triang` are computed in `Cat` (Mathlib's `conjugateEquiv` of the underlying
adjunctions). -/
theorem conjugateEquiv_τ (adj : l ⊣ r) (adj' : l' ⊣ r') (α : l' ⟶ l) :
    (conjugateEquiv adj adj' α).τ =
      CategoryTheory.conjugateEquiv (Adjunction.toCat adj) (Adjunction.toCat adj') α.τ := by
  ext x
  simp [conjugateEquiv_apply', CategoryTheory.conjugateEquiv_apply_app]

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), first formula, in `𝒯 = Triang`. -/
theorem lemma_7_9_id (adj : l ⊣ r) : conjugateEquiv adj adj (𝟙 l) = 𝟙 r :=
  Bicategorical.lemma_7_9_id adj

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in `𝒯 = Triang`. -/
theorem lemma_7_9_comp (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' :=
  Bicategorical.lemma_7_9_comp adj adj' adj'' hα hα'

end ConjugatesFunctorial

end Triang

end RelativeFM
