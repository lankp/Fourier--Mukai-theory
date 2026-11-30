/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.ReflexiveLocus

/-!
# GL26 Proposition 10.5, Lemma 10.9 and Proposition 10.12 (fully faithful cases), unconditional

Guisado Villalgordo–Lank (GL26), §10, with every tagged input and every premise proved:

* **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
  `proposition_10_5_unconditional`: `Spaces.DescentAscent.proposition_10_5`;
* **Lemma 10.9** (`lem:equivalences_induced`), fully faithful case,
  `lemma_10_9_fullyFaithful_unconditional`: `Spaces.DescentAscent.lemma_10_9_fullyFaithful`, with
  Proposition 3.12 (3) ⇒ (1) (`Section6.proposition312_3_1`);
* **Proposition 10.12** (`prop:ascending`), fully faithful case,
  `proposition_10_12_fullyFaithful_unconditional`:
  `Spaces.DescentAscent.proposition_10_12_fullyFaithful`, with Proposition 3.12 (3) ⇒ (1),
  Lemma 4.4 (`lemma_4_4_unconditional`) and Lemma 3.2 (`Section6.lemma32Statement`).

The statements are those of `Spaces/DescentAscent/`, with the deviations from GL26 recorded there
(Proposition 10.5 is stated for every pair of adjunctions and every `K, K' ∈ D_qc`).
Non-vacuity: `setup_hypotheses_satisfiable_unconditional` (identities of the base space over an
affine locally Noetherian `S`, which are proper, flat and quasi-affine, and `K = 0`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeWeakApprox RelativeFM.FMCube

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BoxGeneration
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Duality RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Kernels RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.DescentAscent

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
unconditional.  Let `C` be a cube of algebraic spaces (Setup 2.20) with `f'₁`, `f'₂` flat and
`f'_i`, `g'_i`, `t_i`, `t'` quasi-compact and quasi-separated, and `K, K' ∈ D_qc(Y₁ ×_S Y₂)`.  For
every pair of adjunctions `Φ_K ⊣ Φ_{K'}` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`, the left
mate `λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of `α^{K'}` (Lemma 6.11) is an isomorphism
(`Spaces.DescentAscent.proposition_10_5` with every input proved). -/
theorem proposition_10_5_unconditional (C : FMCube (AlgebraicSpaces B S hS)) (hC : PushQcqs C)
    (hC' : PushQcqs (swapCube C)) {K K' : D B S hS C.Y₁₂} (hK : Spaces.Dqc C.Y₁₂ K)
    (hK' : Spaces.Dqc C.Y₁₂ K') (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom)
    (adj : PhiQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK ⊣
      PhiQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK')
    (adj' : PhiTQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC hK ⊣
      PhiTQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK') :
    IsIso ((mateEquiv adj adj').symm
      (alphaQc (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) hC' hK')) :=
  DescentAscent.proposition_10_5 (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS)
    (hFA := tag08FA B S hS) (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS)
    (h08IR := tag08IR B S hS) (hTF := torIndependentOfFlat B S hS)
    (hTS := torIndependentSymm B S hS) (hIN := tag08IN B S hS) C hC hC' hK hK' hfl₁ hfl₂ hqc hqs
    adj adj'

/-- **Lemma 10.9** (`lem:equivalences_induced`), **fully faithful case**, unconditional: for
`f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` proper flat morphisms of Noetherian algebraic spaces and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₁` and `Y₂`, `Φ_K` is fully faithful on
`D_qc` iff it restricts to a fully faithful functor on `D^b_coh` iff it restricts to a fully
faithful functor on `Perf` (`Spaces.DescentAscent.lemma_10_9_fullyFaithful` with every input
proved). -/
theorem lemma_10_9_fullyFaithful_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Spaces.Dqc Y₁) (Spaces.Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Spaces.Perf Y₁) (Spaces.Perf Y₂) (transformOver f₁ f₂ K)] :=
  DescentAscent.lemma_10_9_fullyFaithful (h06 := tag06UQ B S hS) (h08F3 := tag08F3 B S hS)
    (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0E55 := tag0E55 B S hS) (h0CR4 := tag0CR4 B S hS)
    (h08G8 := perfectPseudoCoherent B S hS) (h312 := Section6.proposition312_3_1 B S hS)
    (h08F4 := tag08F4 B S hS) (h08F5 := tag08F5 B S hS) (h08H4 := pseudoCoherentPullback B S hS)
    (h08IK := tag08IK B S hS) (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS)
    (h08HP := tag08HP B S hS) (h08FU := tag08FU2 B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hN := properNoetherian B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (h08FA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (h08IN := tag08IN B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS) (hZ := hZ) f₁ f₂ hS' hY₁ hY₂
    hf₁ hfl₁ hf₂ hfl₂ hK h1 h2

/-- **Proposition 10.12** (`prop:ascending`), **fully faithful case**, unconditional: in Setup
2.20 with `f₁`, `f₂` proper flat over a Noetherian `S'`, `T` Noetherian and `t : T ⟶ S'`
quasi-affine, for `K ∈ D_qc` pseudo-coherent and relatively perfect over each `Y_i`, if `Φ_K` is
fully faithful on `D^b_coh` then so is `Φ_{L(t')^*K}`
(`Spaces.DescentAscent.proposition_10_12_fullyFaithful` with every input proved). -/
theorem proposition_10_12_fullyFaithful_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace hZ S')
    (hT : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : IsQuasiAffineHom t)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Spaces.Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  DescentAscent.proposition_10_12_fullyFaithful (h06 := tag06UQ B S hS)
    (h08F3 := tag08F3 B S hS) (h09M8 := tag09M8 B S hS) (hsuppT := supportTriangulated B S hS)
    (h0AEC := tag0AEC B S hS) (h0AED := tag0AED B S hS) (h0E55 := tag0E55 B S hS)
    (h0CR4 := tag0CR4 B S hS) (h08G8 := perfectPseudoCoherent B S hS)
    (h312 := Section6.proposition312_3_1 B S hS) (h4 := tag08F4 B S hS) (h5 := tag08F5 B S hS)
    (h08H4 := pseudoCoherentPullback B S hS) (h08IK := tag08IK B S hS)
    (h08IKp := properness08IK B S hS) (hPq := perfectQcoh B S hS) (h08HP := tag08HP B S hS)
    (h08FU := tag08FU2 B S hS) (h073B := tag073B B S hS)
    (hqcs := openSubspaceQuasiCompact B S hS) (hiso := coherentOfIso B S hS)
    (hle := tensorIsLE B S hS) (hpt := perfectTensorPseudoCoherent B S hS)
    (hN := properNoetherian B S hS) (h08GK := properness08GK B S hS)
    (hps := properFiniteTypeSupport B S hS) (hft := coherentFiniteType B S hS)
    (hFA := tag08FA B S hS) (h08FAb := tag08FABound B S hS) (hIN := tag08IN B S hS)
    (hO := structureSheafQcoh B S hS) (hLE := affinePushforwardLE B S hS)
    (hGE := pushforwardGE B S hS) (hGEt := perfectTensorGE B S hS)
    (hLEt := perfectTensorLE B S hS) (hpp := perfectPullback B S hS)
    (hF := flatBaseChange B S hS) (hA := compIsoAgree B S hS) (h08IR := tag08IR B S hS)
    (hTF := torIndependentOfFlat B S hS) (hTS := torIndependentSymm B S hS)
    (h073B2 := tag073BTwo B S hS) (hsrc := quasiCompactSource B S hS)
    (h32 := Section6.lemma32Statement B S hS) (h44 := fun hZ => lemma_4_4_unconditional hZ)
    (hZ := hZ) f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq hKpc h1 h2 h

end RelativeFM.SpacesVerified
