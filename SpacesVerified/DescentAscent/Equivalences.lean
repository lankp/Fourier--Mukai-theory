/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.DescentAscent.Theorem1013
import Spaces.DescentAscent.Lemma109
import SpacesVerified.BaseChangeAdjoints.Corollary94
import SpacesVerified.ReflexiveLocus
import SpacesVerified.RelPerfect
import SpacesVerified.Section6

/-!
# GL26 Lemma 10.9, Propositions 10.11 (1) and 10.12, Theorem 10.13 (1) ⇔ (2)

The `§10` results of `Spaces/DescentAscent/` with Corollary 9.4 proved
(`corollary_9_4_unconditional`) and every tagged input discharged:

* `lemma_10_9_unconditional`: **Lemma 10.9** (`lem:equivalences_induced`), as stated;
* `proposition_10_12_unconditional`: **Proposition 10.12** (`prop:ascending`), as stated;
* `proposition_10_11_one_of_lemma_9_2`: **Proposition 10.11 (1)** (`prop:descent`,
  `prop:descent1`), as stated, from **Lemma 9.2** (`lem:base_change_dualizing_complex`,
  `Spaces.BaseChangeAdjoints.Lemma92Statement`, open);
* `theorem_10_13_one_iff_two_of_lemma_9_2`: **Theorem 10.13** (`thm:descent_ascent`), (1) ⇔ (2),
  from Lemma 9.2.

The statements are those of `Spaces`; their deviations are recorded there.  Non-vacuity: the
hypotheses (Setup 2.20 with `K` pseudo-coherent and relatively perfect over both factors) hold for
`S' = h_S` affine Noetherian, `f₁ = f₂ = 𝟙` and `K = 0`
(`setup_hypotheses_satisfiable_unconditional`); `t = 𝟙` is quasi-affine, flat and surjective.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.SpacesVerified.BaseChangeAdjoints

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 10.9** (`lem:equivalences_induced`), unconditional.  Let `S'` be a Noetherian algebraic
space, `f_i : Y_i ⟶ S'` proper flat morphisms from Noetherian algebraic spaces and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over each `Y_i`.  Then `Φ_K` is fully faithful (an
equivalence) on `D_qc` iff it restricts to a fully faithful functor (an equivalence) on `D^b_coh`
iff it does so on `Perf`. -/
theorem lemma_10_9_unconditional : Spaces.DescentAscent.Lemma109Statement B S hS :=
  Spaces.DescentAscent.lemma_10_9_of_corollary_9_4 (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0E55 := Duality.tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (h08G8 := perfectPseudoCoherent B S hS)
    (h312 := Section6.proposition312_3_1 B S hS) (h08F4 := tag08F4 B S hS)
    (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h08FU := tag08FU2 B S hS) (h073B := tag073B B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (hN := properNoetherian B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
    (h08IN := tag08IN B S hS) (hO := structureSheafQcoh B S hS)
    (hLE := affinePushforwardLE B S hS) (hGE := pushforwardGE B S hS)
    (hGEt := perfectTensorGE B S hS) (hLEt := perfectTensorLE B S hS)
    (hpp := perfectPullback B S hS) (corollary_9_4_unconditional B S hS)

/-- **Proposition 10.12** (`prop:ascending`), unconditional: in Setup 2.20 with `S'`, `T`
Noetherian and `t : T ⟶ S'` quasi-affine, if `Φ_K` is fully faithful (an equivalence) on
`D^b_coh`, so is the transform `Φ_{K_T}` of the base change to `T`. -/
theorem proposition_10_12_unconditional : Spaces.DescentAscent.Proposition1012Statement B S hS :=
  Spaces.DescentAscent.proposition_10_12_of_corollary_9_4 (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0E55 := Duality.tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (h08G8 := perfectPseudoCoherent B S hS)
    (h312 := Section6.proposition312_3_1 B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h08FU := tag08FU2 B S hS) (h073B := tag073B B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (hN := properNoetherian B S hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hFA := tag08FA B S hS) (h08FAb := tag08FABound B S hS)
    (hIN := tag08IN B S hS) (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS) (hF := flatBaseChange B S hS)
    (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h32 := Section6.lemma32Statement B S hS)
    (h44 := lemma_4_4_unconditional) (corollary_9_4_unconditional B S hS)

/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), from **Lemma 9.2**
(`lem:base_change_dualizing_complex`, `h92`, open), every other input proved: in Setup 2.20 with
`S'`, `T` Noetherian and `t : T ⟶ S'` faithfully flat (flat and surjective) and quasi-affine, if
`Φ_{K_T}` is fully faithful (an equivalence) on `D^b_coh`, so is `Φ_K`. -/
theorem proposition_10_11_one_of_lemma_9_2
    (h92 : Spaces.BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS)
      (Duality.tag0E55 B S hS)) :
    Spaces.DescentAscent.Proposition1011OneStatement B S hS :=
  Spaces.DescentAscent.proposition_10_11_one_of_corollary_9_4 (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS)
    (h0E55 := Duality.tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS)
    (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS) (hIN := tag08IN B S hS)
    (hN := properNoetherian B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h08FAb := tag08FABound B S hS)
    (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (h44 := lemma_4_4_unconditional) (h92 := h92) (h08G8 := perfectPseudoCoherent B S hS)
    (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (h08FU := tag08FU2 B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    (corollary_9_4_unconditional B S hS)

/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2)**, from **Lemma 9.2**
(`lem:base_change_dualizing_complex`, `h92`, open), every other input proved: in Setup 2.20 with
`S'` Noetherian and `K` pseudo-coherent and relatively perfect over both factors, `Φ_K` is fully
faithful (an equivalence) on `D^b_coh` iff `Φ_{K_T}` is so for every quasi-affine `t : T ⟶ S'`
from a Noetherian space. -/
theorem theorem_10_13_one_iff_two_of_lemma_9_2
    (h92 : Spaces.BaseChangeAdjoints.Lemma92Statement (tag08F4 B S hS) (tag08FA B S hS)
      (Duality.tag0E55 B S hS))
    (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hKq : Spaces.Dqc _ K)
    (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  Spaces.DescentAscent.theorem_10_13_one_iff_two_of_corollary_9_4 (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (hPq := perfectQcoh B S hS)
    (h0E55 := Duality.tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h0A8A := tag0A8A B S hS) (h4 := tag08F4 B S hS)
    (h5 := tag08F5 B S hS) (hFA := tag08FA B S hS) (hIN := tag08IN B S hS)
    (hN := properNoetherian B S hS) (h073B := tag073B B S hS) (h073B2 := tag073BTwo B S hS)
    (hsrc := quasiCompactSource B S hS) (h08FAb := tag08FABound B S hS)
    (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (hex := flatPullbackExact B S hS) (hsupp := flatPullbackSupport B S hS)
    (hempty := supportEmpty B S hS) (h08IKp := properness08IK B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h62 := proposition_6_2_unconditional B S hS)
    (h44 := lemma_4_4_unconditional) (h92 := h92) (h08G8 := perfectPseudoCoherent B S hS)
    (h312 := Section6.proposition312_3_1 B S hS) (h08IK := tag08IK B S hS)
    (h08HP := tag08HP B S hS) (h08FU := tag08FU2 B S hS) (hqcs := openSubspaceQuasiCompact B S hS)
    (hiso := coherentOfIso B S hS) (hle := tensorIsLE B S hS)
    (hpt := perfectTensorPseudoCoherent B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    (h32 := Section6.lemma32Statement B S hS) (hfl := isFlatId B S hS) (hZ := hZ) (f₁ := f₁)
    (f₂ := f₂) (corollary_9_4_unconditional B S hS) hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 equiv

end RelativeFM.SpacesVerified.DescentAscent

#print axioms RelativeFM.SpacesVerified.DescentAscent.lemma_10_9_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.proposition_10_12_unconditional
#print axioms RelativeFM.SpacesVerified.DescentAscent.proposition_10_11_one_of_lemma_9_2
#print axioms RelativeFM.SpacesVerified.DescentAscent.theorem_10_13_one_iff_two_of_lemma_9_2
