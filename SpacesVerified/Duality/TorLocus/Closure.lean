/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SpacesVerified.Duality.Domination

/-!
# The closure of a graph in a fibre product of proper spaces (Neeman, proof of Theorem 6.10)

Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
([Nee23]), proof of **Theorem 6.10**: given `f : T ⟶ X`, an open immersion `j₁ : T ⟶ X₁` and
any `j₂ : T ⟶ X₂` with `pᵢ ∘ jᵢ = f` for proper `pᵢ : Xᵢ ⟶ X`, the closure `Z̄` of `T` in
`X₁ ×_X X₂` (the scheme-theoretic image of `(j₁, j₂)`, Stacks 082X) contains `T` as an open
subspace (Stacks 088G: `(j₁, j₂)` is a quasi-compact immersion, the graph of `j₂` being closed by
Stacks 03KP and the rest a base change of `j₁`), and the square `(k, 𝟙_T, q₁, j₁)` is cartesian:
`q₁⁻¹(j₁(T)) = T` (`isPullback_of_isOpenImmersion_of_denseRange`).  In [Nee23] this is the
construction of `X''` as the closure of `V` in `P(S') ×_X P(g^*T')`; here `j₂` need not be an open
immersion (in [Nee23] it is the smooth or étale `V ⟶ X`).

This is `exists_closure_fibreProduct` (`SpacesVerified/Duality/Domination.lean`) without the
hypothesis that `j₂` is an open immersion, and with the closed immersion `Z̄ ⟶ X₁ ×_X X₂` kept.

Nothing is assumed: every input is an AxiomMath theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T X X₁ X₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **The closure of `T` in `X₁ ×_X X₂`** ([Nee23], proof of Theorem 6.10): for `f : T ⟶ X`
quasi-compact, an open immersion `j₁ : T ⟶ X₁`, any `j₂ : T ⟶ X₂` and proper `pᵢ : Xᵢ ⟶ X`
with `pᵢ ∘ jᵢ = f`, there are an algebraic space `Z̄`, an open immersion `k : T ⟶ Z̄` and a
closed immersion `ι : Z̄ ⟶ X₁ ×_X X₂` with `ι ∘ k = (j₁, j₂)`, such that the square
`(k, 𝟙_T, q₁, j₁)` is cartesian, `q₁ = pr₁ ∘ ι`. -/
theorem exists_closure_fibreProduct_of_isOpenImmersion (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X) (hX₁ : IsAlgebraicSpace B S hS X₁)
    (hX₂ : IsAlgebraicSpace B S hS X₂) {f : T ⟶ X} {j₁ : T ⟶ X₁} {j₂ : T ⟶ X₂} {p₁ : X₁ ⟶ X}
    {p₂ : X₂ ⟶ X} (hj₁ : IsOpenImmersion B S hS j₁) (hp₁ : IsProper B S hS p₁)
    (hp₂ : IsProper B S hS p₂) (h₁ : j₁ ≫ p₁ = f) (h₂ : j₂ ≫ p₂ = f)
    (hfqc : IsQuasiCompact B S hS f) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS Z) (k : T ⟶ Z)
      (ι : Z ⟶ pullback p₁ p₂), IsOpenImmersion B S hS k ∧ IsClosedImmersion B S hS ι ∧
        k ≫ ι = pullback.lift j₁ j₂ (h₁.trans h₂.symm) ∧
          IsPullback k (𝟙 T) (ι ≫ pullback.fst p₁ p₂) j₁ := by
  have hP : IsAlgebraicSpace B S hS (pullback p₁ p₂) :=
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS p₁ p₂ hX₁ hX₂ hX
  have w : j₁ ≫ p₁ = j₂ ≫ p₂ := h₁.trans h₂.symm
  let k₀ : T ⟶ pullback p₁ p₂ := pullback.lift j₁ j₂ w
  -- `k₀` is an immersion: the graph of `j₂` followed by a base change of `j₁`
  have hΓw : 𝟙 T ≫ j₁ ≫ p₁ = j₂ ≫ p₂ := by rw [Category.id_comp, w]
  have hΓ : IsClosedImmersion B S hS (pullback.lift (𝟙 T) j₂ hΓw) :=
    isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst (j₁ ≫ p₁) p₂)
      (isSeparated_pullbackFst B S hS (j₁ ≫ p₁) hp₂.1) _ (pullback.lift_fst _ _ _)
  let m : pullback (j₁ ≫ p₁) p₂ ⟶ pullback p₁ p₂ :=
    pullback.lift (pullback.fst (j₁ ≫ p₁) p₂ ≫ j₁) (pullback.snd (j₁ ≫ p₁) p₂)
      (by rw [Category.assoc, pullback.condition])
  have hm₁ : m ≫ pullback.fst p₁ p₂ = pullback.fst (j₁ ≫ p₁) p₂ ≫ j₁ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p₁ p₂ = pullback.snd (j₁ ≫ p₁) p₂ := pullback.lift_snd _ _ _
  have hmpb : IsPullback m (pullback.fst (j₁ ≫ p₁) p₂) (pullback.fst p₁ p₂) j₁ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p₁ p₂) (h₂₂ := p₁) (v₁₃ := p₂) ?_ hm₁
      (IsPullback.of_hasPullback p₁ p₂).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (j₁ ≫ p₁) p₂).flip
  have hmo : IsOpenImmersion B S hS m :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).of_isPullback hmpb.flip hj₁
  have heq : k₀ = pullback.lift (𝟙 T) j₂ hΓw ≫ m := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, hm₁, pullback.lift_fst_assoc, Category.id_comp]
    · rw [pullback.lift_snd, Category.assoc, hm₂, pullback.lift_snd]
  have himm : IsImmersion B S hS k₀ := by
    rw [heq]
    exact isImmersion_comp B S hS _ _ (isImmersion_of_isClosedImmersion B S hS hΓ)
      (isImmersion_of_isOpenImmersion B S hS hmo)
  -- `k₀` is quasi-compact
  have hqc₀ : IsQuasiCompact B S hS k₀ := by
    refine isQuasiCompact_of_comp_of_isQuasiSeparated B S hS k₀ (pullback.fst p₁ p₂ ≫ p₁) hT hX
      ?_ (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_comp B S hS _ _ (isSeparated_pullbackFst B S hS p₁ hp₂.1) hp₁.1))
    rw [pullback.lift_fst_assoc, h₁]
    exact hfqc
  -- the scheme-theoretic closure (Stacks 088G)
  obtain ⟨hopen, -, -, -, hdense⟩ :=
    isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced B S hS hT hP k₀ himm
      (Or.inl hqc₀)
  have hG := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS k₀ hP
  have hk := toSchemeTheoreticImage_ι B S hS k₀
  have hιp : IsProper B S hS (schemeTheoreticImageSubfunctor B S hS k₀).ι :=
    isProper_of_isClosedImmersion B S hS hG.1 hP _ hG.2
  have hfst : IsProper B S hS (pullback.fst p₁ p₂) :=
    isProper_pullback_fst B S hS hX₂ hX hX₁ p₂ p₁ hp₂
  have hq₁ := isProper_comp' B S hS _ _ hP hX₁ hιp hfst
  refine ⟨_, hG.1, toSchemeTheoreticImage B S hS k₀,
    (schemeTheoreticImageSubfunctor B S hS k₀).ι, hopen, hG.2, hk, ?_⟩
  exact isPullback_of_isOpenImmersion_of_denseRange hT hG.1 hX₁ _ _ j₁
    (by rw [← Category.assoc, hk, pullback.lift_fst]) hopen hdense hq₁.1 hj₁

end RelativeFM.SpacesVerified.Duality

#print axioms RelativeFM.SpacesVerified.Duality.exists_closure_fibreProduct_of_isOpenImmersion
