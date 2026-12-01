/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Linear algebra over an endomorphism ring whose nonzero elements are invertible

Auxiliary to the Seidel–Thomas twist theorem (`FourierMukai/SphericalTwist/Twist.lean`).

Let `U`, `F` be objects of a preadditive category such that every nonzero endomorphism of `U` is
an isomorphism, and let `End(U)` act on `Hom(U, F)` by precomposition.  If `Hom(U, F)` is spanned
by a finite set, then it has a finite basis `s` with coordinate functionals:
`exists_dual_family` gives additive maps `l a : Hom(U, F) ⟶ End(U)`, compatible with
precomposition, such that `b = ∑ a ∈ s, l a b ≫ a` for every `b`.

This is the existence of a basis and of its dual family for a finitely generated module over a
division ring, written directly for hom-groups (no `Module` structure is put on `Hom(U, F)`).
-/

open CategoryTheory CategoryTheory.Limits

namespace RelativeFM.SphericalTwist

variable {C : Type*} [Category C] [Preadditive C] {U F : C}

/-- A finite set `s ⊆ Hom(U, F)` spans `Hom(U, F)` over `End(U)`, acting by precomposition. -/
def Spans (s : Finset (U ⟶ F)) : Prop :=
  ∀ b : U ⟶ F, ∃ c : (U ⟶ F) → (U ⟶ U), b = ∑ a ∈ s, c a ≫ a

/-- A finite set `s ⊆ Hom(U, F)` is linearly independent over `End(U)`, acting by
precomposition. -/
def Independent (s : Finset (U ⟶ F)) : Prop :=
  ∀ c : (U ⟶ F) → (U ⟶ U), ∑ a ∈ s, c a ≫ a = 0 → ∀ a ∈ s, c a = 0

/-- If a relation `∑ a ∈ s, c a ≫ a = 0` has an invertible coefficient `c a₀`, then `s` without
`a₀` still spans. -/
theorem Spans.erase [DecidableEq (U ⟶ F)] {s : Finset (U ⟶ F)} (hs : Spans s)
    (c : (U ⟶ F) → (U ⟶ U)) (hc : ∑ a ∈ s, c a ≫ a = 0) {a₀ : U ⟶ F} (ha₀ : a₀ ∈ s)
    [IsIso (c a₀)] : Spans (s.erase a₀) := by
  have h1 : c a₀ ≫ a₀ = -∑ a ∈ s.erase a₀, c a ≫ a := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s (fun a => c a ≫ a) ha₀]
    exact hc
  have h2 : a₀ = -∑ a ∈ s.erase a₀, (inv (c a₀) ≫ c a) ≫ a := by
    calc a₀ = inv (c a₀) ≫ c a₀ ≫ a₀ := by simp
      _ = _ := by
        rw [h1, Preadditive.comp_neg, Preadditive.comp_sum]
        simp only [Category.assoc]
  intro b
  obtain ⟨c', hb⟩ := hs b
  refine ⟨fun a => c' a - c' a₀ ≫ inv (c a₀) ≫ c a, ?_⟩
  have h3 : c' a₀ ≫ a₀ = -∑ a ∈ s.erase a₀, (c' a₀ ≫ inv (c a₀) ≫ c a) ≫ a := by
    have := congrArg (fun x => c' a₀ ≫ x) h2
    simpa only [Preadditive.comp_neg, Preadditive.comp_sum, Category.assoc] using this
  rw [hb, ← Finset.add_sum_erase s (fun a => c' a ≫ a) ha₀, h3]
  simp only [Preadditive.sub_comp, Finset.sum_sub_distrib, Category.assoc]
  abel

/-- A spanning set of minimal cardinality is linearly independent. -/
theorem exists_spans_independent (hU : ∀ t : U ⟶ U, t ≠ 0 → IsIso t)
    (h : ∃ s : Finset (U ⟶ F), Spans s) :
    ∃ s : Finset (U ⟶ F), Spans s ∧ Independent s := by
  classical
  have h' : ∃ k : ℕ, ∃ s : Finset (U ⟶ F), s.card = k ∧ Spans s := by
    obtain ⟨s, hs⟩ := h
    exact ⟨s.card, s, rfl, hs⟩
  obtain ⟨s, hk, hs⟩ := Nat.find_spec h'
  refine ⟨s, hs, fun c hc a₀ ha₀ => ?_⟩
  by_contra hne
  have := hU _ hne
  refine Nat.find_min h' (m := (s.erase a₀).card) ?_ ⟨_, rfl, hs.erase c hc ha₀⟩
  rw [← hk]
  exact Finset.card_erase_lt_of_mem ha₀

/-- Coefficients with respect to a linearly independent set are unique. -/
theorem Independent.eq {s : Finset (U ⟶ F)} (hi : Independent s) (c c' : (U ⟶ F) → (U ⟶ U))
    (h : ∑ a ∈ s, c a ≫ a = ∑ a ∈ s, c' a ≫ a) {a : U ⟶ F} (ha : a ∈ s) : c a = c' a := by
  refine sub_eq_zero.1 (hi (fun a => c a - c' a) ?_ a ha)
  simp only [Preadditive.sub_comp, Finset.sum_sub_distrib, h, sub_self]

/-- **Basis and dual family.**  If every nonzero endomorphism of `U` is an isomorphism and
`Hom(U, F)` is spanned over `End(U)` by a finite set, then there are a finite set
`s ⊆ Hom(U, F)` and additive maps `l a : Hom(U, F) ⟶ End(U)`, compatible with precomposition by
endomorphisms of `U`, such that `b = ∑ a ∈ s, l a b ≫ a` for every `b : U ⟶ F`. -/
theorem exists_dual_family (hU : ∀ t : U ⟶ U, t ≠ 0 → IsIso t)
    (h : ∃ s : Finset (U ⟶ F), ∀ b : U ⟶ F, ∃ c : (U ⟶ F) → (U ⟶ U), b = ∑ a ∈ s, c a ≫ a) :
    ∃ (s : Finset (U ⟶ F)) (l : (U ⟶ F) → ((U ⟶ F) →+ (U ⟶ U))),
      (∀ (a : U ⟶ F) (t : U ⟶ U) (b : U ⟶ F), l a (t ≫ b) = t ≫ l a b) ∧
        ∀ b : U ⟶ F, b = ∑ a ∈ s, l a b ≫ a := by
  classical
  obtain ⟨s, hs, hi⟩ := exists_spans_independent hU h
  choose coef hcoef using hs
  have hadd : ∀ a ∈ s, ∀ b b' : U ⟶ F, coef (b + b') a = coef b a + coef b' a := by
    intro a ha b b'
    refine hi.eq (coef (b + b')) (fun a => coef b a + coef b' a) ?_ ha
    rw [← hcoef (b + b')]
    simp only [Preadditive.add_comp, Finset.sum_add_distrib]
    rw [← hcoef b, ← hcoef b']
  have hcomp : ∀ a ∈ s, ∀ (t : U ⟶ U) (b : U ⟶ F), coef (t ≫ b) a = t ≫ coef b a := by
    intro a ha t b
    refine hi.eq (coef (t ≫ b)) (fun a => t ≫ coef b a) ?_ ha
    rw [← hcoef (t ≫ b)]
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, ← hcoef b]
  refine ⟨s, fun a => if ha : a ∈ s then AddMonoidHom.mk' (fun b => coef b a) (hadd a ha) else 0,
    fun a t b => ?_, fun b => ?_⟩
  · by_cases ha : a ∈ s
    · simpa only [ha, ↓reduceDIte, AddMonoidHom.mk'_apply] using hcomp a ha t b
    · simp only [ha, ↓reduceDIte, AddMonoidHom.zero_apply, comp_zero]
  · conv_lhs => rw [hcoef b]
    exact Finset.sum_congr rfl fun a ha => by simp only [ha, ↓reduceDIte, AddMonoidHom.mk'_apply]

end RelativeFM.SphericalTwist
