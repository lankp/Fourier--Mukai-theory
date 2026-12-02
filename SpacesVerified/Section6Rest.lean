/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described
    in the file LICENSE. -/
import SpacesVerified.Theorem13

/-!
# GL26 §6 and §1 after Theorem 1.3, unconditional

With Theorem 1.3 (`isRelativelyPerfect_tfae_unconditional`) and Proposition 6.2
(`proposition_6_2_unconditional`)
proved, the remaining results of `Spaces/Dbcoh/` hold with every input proved:

* **Proposition 6.15 (2), (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`, `…3`):
  `prop_6_15_2_unconditional`, `prop_6_15_3_unconditional`;
* **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), all
  conditions: `thm_6_16_unconditional`;
* **Theorem 1.5** (`introthm:base_change`):
  `isRelPerfOver_baseChangeKernel_tfae_unconditional`;
* **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`):
  `corollary_6_18_unconditional`;
* **Corollary 1.4** (`cor:preservation`), both equivalences:
  `isRelativelyPerfect_iff_transformOver_preserves_unconditional`;
* **Proposition 6.8, (2) ⟹ (1) ** (`prop:preservation_of_dbcoh`) :
    `proposition_6_8_mpr_unconditional`.

The statements are those of `Spaces/Dbcoh` (copied verbatim; deviations from GL26 are recorded
there).  Non-vacuity: as for `Section6` (`setup_hypotheses_satisfiable_unconditional` and zero
kernels, `Dbcoh.nonVacuity_prop_6_15`, `Dbcoh.nonVacuity_lemma_6_14`,
`Dbcoh.nonVacuity_proposition_6_8_preserves`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.Section6

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 6.15 (2) ** (`prop:reflecting_bounded_pseudocoherence_perfectness2`) ,
    unconditional (`Dbcoh.prop_6_15_2` with its inputs proved) . -/
theorem prop_6_15_2_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {S' : AlgebraicSpaces B S hS}
    {Y₁ : AlgebraicSpaces B S hS} {Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    ((∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) → IsRelPerfOverFst f₁ f₂ K) ∧
      ((∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) → IsRelPerfOverSnd f₁ f₂ K) :=
  Dbcoh.prop_6_15_2 (h312 := Section6.proposition312_3_1 B S hS)
      (h312c := Section6.proposition312SomeClosed B S hS)
      (h62 := proposition_6_2_unconditional B S hS) (h08IK := properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS) (h08FAb := tag08FABound B S hS)
      (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
        (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Proposition 6.15 (3) ** (`prop:reflecting_bounded_pseudocoherence_perfectness3`) ,
    unconditional (`Dbcoh.prop_6_15_3` with its inputs proved) . -/
theorem prop_6_15_3_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {S' : AlgebraicSpaces B S hS}
    {Y₁ : AlgebraicSpaces B S hS} {Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    ((∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
        IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K)) → IsRelPerfOverFst f₁ f₂ K) ∧
      ((∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
        IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K)) → IsRelPerfOverSnd f₁ f₂ K) :=
  Dbcoh.prop_6_15_3 (h312 := Section6.proposition312_3_1 B S hS)
      (h312c := Section6.proposition312SomeClosed B S hS)
      (h62 := proposition_6_2_unconditional B S hS) (h08IK := properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (h08FA := tag08FA B S hS) (h08F5 := tag08F5 B S hS) (h08FAb := tag08FABound B S hS)
      (hPq := perfectQcoh B S hS) (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
        (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`) , all
    conditions, unconditional (`Dbcoh.thm_6_16` with its inputs, Theorem 1.3 included, proved) . -/
theorem thm_6_16_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {S' : AlgebraicSpaces B S hS}
    {Y₁ : AlgebraicSpaces B S hS} {Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)] :=
  Dbcoh.thm_6_16 (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
      (h08IR := tag08IR B S hS) (h08IN := tag08IN B S hS) (h073B := tag073B B S hS)
      (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := lemma_4_4_unconditional hZ) (htor := torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
      (h312 := Section6.proposition312_3_1 B S hS)
      (h312c := Section6.proposition312SomeClosed B S hS)
      (h62 := proposition_6_2_unconditional B S hS) (h08IK := properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (hPq := perfectQcoh B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
        (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Theorem 1.5** (`introthm:base_change`) , unconditional
    (`Dbcoh.isRelPerfOver_baseChangeKernel_tfae` with its inputs proved) . -/
@[paper GL26 "introthm:base_change"]
theorem isRelPerfOver_baseChangeKernel_tfae_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {S' :
    AlgebraicSpaces B S hS}
    {Y₁ : AlgebraicSpaces B S hS} {Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] :=
  Dbcoh.isRelPerfOver_baseChangeKernel_tfae (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
      (h08IR := tag08IR B S hS) (h08IN := tag08IN B S hS) (h073B := tag073B B S hS)
      (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := lemma_4_4_unconditional hZ) (htor := torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
      (h312 := Section6.proposition312_3_1 B S hS)
      (h312c := Section6.proposition312SomeClosed B S hS)
      (h62 := proposition_6_2_unconditional B S hS) (h08IK := properness08IK B S hS)
      (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
      (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
      (hPq := perfectQcoh B S hS) (hO := structureSheafQcoh B S hS)
      (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
      (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
      (hF := flatBaseChange B S hS) (hpp := perfectPullback B S hS)
      (h08H4 := pseudoCoherentPullback B S hS)
    (hZ := hZ) (S' := S') (Y₁ := Y₁) (Y₂ := Y₂) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
        (hfl₁ := hfl₁) (hf₂ := hf₂) (hfl₂ := hfl₂) (K := K) (hK := hK)

/-- **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`) , unconditional
    (`Dbcoh.corollary_6_18` with its inputs proved) . -/
theorem corollary_6_18_unconditional :
    corollary_6_18Statement B S hS :=
  Dbcoh.corollary_6_18 (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08FA := tag08FA B S hS)
      (h08FAb := tag08FABound B S hS) (h08IR := tag08IR B S hS) (hIN := tag08IN B S hS)
      (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
      (h44 := lemma_4_4_unconditional B.contains_terminal) (htor := torIndependentOfFlat B S hS)
      (hsymm := torIndependentSymm B S hS) (hN := properNoetherian B S hS)
      (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
      (hempty := supportEmpty B S hS)
      (hqs := affineQuasiSeparatedYoneda B S hS)
    (hZ := B.contains_terminal)

/-- **Corollary 1.4** (`cor:preservation`) , both equivalences, unconditional
    (`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae` with
    Theorem 1.3 and its other inputs proved) . -/
@[paper GL26 "cor:preservation"]
theorem isRelativelyPerfect_iff_transformOver_preserves_unconditional :
    RelativelyPerfectIffPreservesStatement B S hS :=
  Dbcoh.isRelativelyPerfect_iff_transformOver_preserves_of_isRelativelyPerfect_tfae (h312 :=
      Section6.proposition312_3_1 B S hS)
      (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS)
      (h08IK := tag08IK B S hS) (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS)
      (h08HP := tag08HP B S hS) (h073B := tag073B B S hS)
      (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
      (hle := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
      (hN := properNoetherian B S hS) (h08GK := properness08GK B S hS)
      (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
      (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IN := tag08IN B S hS)
      (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
      (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
      (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
      (h13 := isRelativelyPerfect_tfae_unconditional B S hS) (h08F3 := tag08F3 B S hS)
      (hsum := supportedDirectSums B S hS) (h0GFD := tag0GFD B S hS) (I := stepInputs B S hS)
      (hPQs := perfectQcohSupported B S hS) (h54 := lemma_5_4_unconditional)
      (h08I3 := tag08I3Perfect B S hS) (h06 := tag06UQ B S hS)
      (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS)
      (h09M8 := tag09M8 B S hS) (h09JB := tag09JB B S hS) (h073B2 := tag073BTwo B S hS)
      (hsrc := quasiCompactSource B S hS)


/-- **Proposition 6.8, (2) ⟹ (1)** (`prop:preservation_of_dbcoh`), unconditional:
`proposition_6_8_mpr_of_theorem_1_3` with Theorem 1.3 proved
(`isRelativelyPerfect_tfae_unconditional`). -/
theorem proposition_6_8_mpr_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : Statements.IsNoetherianSpace hZ S') (hf₁ : Statements.IsProperHom f₁)
    (hf₂ : Statements.IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Spaces.Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) :
    Spaces.IsRelativelyPerfect (pullback.fst f₁ f₂) E :=
  proposition_6_8_mpr_of_theorem_1_3 hZ (isRelativelyPerfect_tfae_unconditional B S hS) f₁ f₂ hS'
      hf₁ hf₂
    hEq hEpc h2

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`), unconditional, as stated: for a
Noetherian algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and a pseudo-coherent
`E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`
(`proposition_6_8_mp_unconditional` and `proposition_6_8_mpr_unconditional`). -/
theorem proposition_6_8_unconditional : Proposition68Statement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hf₂ _ hEq hEpc =>
    ⟨fun hrel A hA => proposition_6_8_mp_unconditional hZ f₁ f₂ hS' hf₁ hf₂ hEq hEpc hrel A hA,
      fun h2 => proposition_6_8_mpr_unconditional hZ f₁ f₂ hS' hf₁ hf₂ hEq hEpc h2⟩

end RelativeFM.SpacesVerified.Section6
