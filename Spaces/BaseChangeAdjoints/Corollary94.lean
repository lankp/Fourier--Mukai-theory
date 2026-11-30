/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Statements.Notions

/-!
# GL26 Corollary 9.4: the right adjoint of `Φ_K` restricts to `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

**Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): in
Setup 2.20 with `t = 1_S`, let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect over
each `Y_i`, and let `Φ_{K'}` be the right adjoint of `Φ_K` on `D_qc` (Proposition 9.3).  Then
`Φ_{K'}` restricts to `D^b_coh`; in particular `Φ_K` and `Φ_{K'}` form an adjoint pair on
`D^b_coh`.

## The statement

`Corollary94Statement` renders "`Φ_{K'}(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`" for **every** right adjoint
`R` of **every** functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc`
(`F ⋙ ι ≅ ι ⋙ Φ_K`).  Right adjoints are unique up to isomorphism and `D^b_coh` is closed under
isomorphisms, so this is GL26's statement about the right adjoint `Φ_{K'}` of Proposition 9.3,
without naming the kernel `K' = 𝐑𝓗om(K, (f'₁)^!𝒪_{Y₂})`; the identification `R ≅ Φ_{K'}` is
Proposition 9.3 (`BaseChangeAdjoints.prop_9_3_of`).  The "in particular" clause is formal (an
adjunction restricts to full subcategories preserved by both functors) and is not rendered.

GL26's proof: `K'` is `f'₁`-quasi-perfect (Lemma 5.15, Ballard), so `Φ_{K'}` preserves
`D^b_coh` by Corollary 1.4.  Open here (it needs Lemma 5.15 for `K'` and Corollary 1.4 for
`f'₁`-quasi-perfect kernels, i.e. Theorem 1.3 (3) ⇒ (1)); used as a premise of the equivalence
case of Lemma 10.9 (`Spaces/DescentAscent/Lemma109.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`).  Let
`S'` be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper and flat (Setup 2.20 with
`t = 1_{S'}`), and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudocoherent and relatively perfect over each `Y_i`.
For every functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc` and every right adjoint
`R` of `F`, `R(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`.  (Module docstring: `R ≅ Φ_{K'}` by Proposition 9.3.) -/
def Corollary94Statement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
        (_ : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
        (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory) (_ : F ⊣ R)
        (A : (Dqc Y₂).FullSubcategory), DbCoh Y₂ A.obj → DbCoh Y₁ (R.obj A).obj

end RelativeFM.Spaces.BaseChangeAdjoints
