/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.Coherence
import SpacesVerified.LP26Inputs
import SpacesVerified.PerfectLocality
import SpacesVerified.Properness
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperSupportDerivedPushforwardCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.RightTExactnessGeneral

/-!
# `D^b_coh` and integral transforms over algebraic spaces, unconditional: GL26 §6, second half

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`).  The seven tagged inputs of
`Spaces/Dbcoh/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`).  Three of them have the same statement as an input of
`Spaces/Properness/Inputs.lean` and are discharged by the same proof
(`SpacesVerified/Properness.lean`):

| input | Stacks | proved by |
|---|---|---|
| `TorIndependentOfIsFlatLeftInput` | 08IP | `Space.torIndependent_of_isFlat_left` |
| `ProperNoetherianInput` | 04ZK, 03ZM | `Space.isNoetherian_of_isProper` |
| `Tag08GKInput` | 08GK | `Space.derivedCategoryBBounded_derivedModulePushforward` |
| `ProperSupportOfIsProperInput` | 0CZD, 07TZ | `properFiniteTypeSupport` (same statement) |
| `CoherentFiniteTypeInput` | 03DL (8) | `coherentFiniteType` (same statement) |
| `TensorIsLEInput` | 06YU | `Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general` |
| `PerfectTensorPseudoCoherentInput` | 09J9 (2) | `perfectTensorPseudoCoherent` (same statement) |

(`Spaces/Dbcoh/Inputs.lean`'s `Tag08GKInput` is spelled with `derivedPushforward`, the one of
`Spaces/Properness/Inputs.lean` with the total right derived functor; each is discharged by the
AxiomMath declaration it names.)

Then, with every input proved: **Lemma 6.10** (`lem:tor_independent_cube`), **Lemma 6.12**
(`lem:pushforward_coherent_support_is_image`), **Lemma 6.13**
(`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`) and **Proposition 6.8,
(1) ⇒ (2)** (`prop:preservation_of_dbcoh`).  The statements are those of `Spaces/Dbcoh/`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/Dbcoh/Inputs.lean` -/

/-- **Stacks 08IP**, flat case, proved: a flat morphism is Tor independent of every morphism into
its target. -/
theorem torIndependentOfIsFlatLeft : Dbcoh.TorIndependentOfIsFlatLeftInput B S hS := by
  intro X Y' Y f g hf
  exact torIndependent_of_isFlat_left f g hf

/-- **Stacks 04ZK, 03ZM**, proved: an algebraic space proper over a Noetherian one is
Noetherian. -/
theorem properNoetherian : Dbcoh.ProperNoetherianInput B S hS := by
  intro hZ X Y hX hY hYN f hf
  exact isNoetherian_of_isProper hZ hX hY hYN f hf

/-- **Stacks 08GK**, proved (the `derivedPushforward` spelling). -/
theorem dbcoh08GK : Dbcoh.Tag08GKInput B S hS := by
  intro hZ X Y f hf hY E hE hsupp
  exact derivedCategoryBBounded_derivedModulePushforward B S hS hZ f hf hY E hE hsupp

/-- **Stacks 0CZD, 07TZ**, proved: the statement of `Properness.ProperFiniteTypeSupportInput`. -/
theorem properSupportOfIsProper : Dbcoh.ProperSupportOfIsProperInput B S hS :=
  properFiniteTypeSupport B S hS

/-- **Stacks 03DL (8)**, proved: the statement of `Properness.CoherentFiniteTypeInput`. -/
theorem dbcohCoherentFiniteType : Dbcoh.CoherentFiniteTypeInput B S hS :=
  coherentFiniteType B S hS

/-- **Stacks 06YU**, proved: `⊗^L` is right `t`-exact in both variables. -/
theorem tensorIsLE : Dbcoh.TensorIsLEInput B S hS := by
  intro X K L a b hK hL
  exact @Stacks.SheafOfModules.DerivedTensorProduct.isLE_tensor_general _ _ _ _ _ _ _
    (smallEtaleDerivedTensorProduct B S hS X) K L a b hK hL

/-- **Stacks 09J9 (2)**, perfect factor, proved: the statement of
`Properness.PerfectTensorPseudoCoherentInput`. -/
theorem dbcohPerfectTensorPseudoCoherent : Dbcoh.PerfectTensorPseudoCoherentInput B S hS :=
  perfectTensorPseudoCoherent B S hS

variable {B S hS}

/-! ### Lemma 6.10 -/

/-- **Lemma 6.10** (`lem:tor_independent_cube`), unconditional: for `f₁ : Y₁ ⟶ S'`,
`f₂ : Y₂ ⟶ S'` flat and `t : T ⟶ S'`, the six faces of the base-change cube are Tor-independent
squares (`Spaces.Dbcoh.lemma_6_10` with Stacks 08IP proved). -/
theorem lemma_6_10_unconditional {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
    {f₂ : Y₂ ⟶ S'} (hf₁ : IsFlatHom f₁) (hf₂ : IsFlatHom f₂) (t : T ⟶ S') :
    IsTorIndependentSquare (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) f₁ f₂ ∧
      IsTorIndependentSquare (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ t)
        (pullback.snd f₂ t) ∧
      IsTorIndependentSquare (pullback.fst f₁ t) (pullback.snd f₁ t) f₁ t ∧
      IsTorIndependentSquare (pullback.fst f₂ t) (pullback.snd f₂ t) f₂ t ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.fst f₁ f₂)
        (pullback.fst f₁ t) ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ f₂)
        (pullback.fst f₂ t) :=
  lemma_6_10 (torIndependentOfIsFlatLeft B S hS) hf₁ hf₂ t

/-! ### Lemma 6.12 -/

/-- **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`), unconditional: for
`f : Y ⟶ X` proper with `X` Noetherian and `Z ⊆ |Y|` closed,
`Rf_* D^b_{coh,Z}(Y) ⊆ D^b_{coh,f(Z)}(X)` (`Spaces.Dbcoh.lemma_6_12` with every input proved).
GL26 also assumes `f` flat; flatness is not used. -/
theorem lemma_6_12_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) {Z : Set (Pts Y)}
    (hZc : IsClosed Z) {E : D B S hS Y} (hE : DbCohSupported Y Z E) :
    DbCohSupported X (ptsMap f '' Z) ((push f).obj E) :=
  lemma_6_12 (tag08IK B S hS) (dbcoh08GK B S hS) (properSupportOfIsProper B S hS)
    (dbcohCoherentFiniteType B S hS) (properNoetherian B S hS) hZ f hX hf (tag0AFJ B S hS) hZc hE

/-! ### Lemma 6.13 -/

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`),
unconditional: for `K ∈ D(Y₁ ×_{S'} Y₂)`, `p ∉ (f₁ ∘ f₂')(Supp(K))` and a representative `x` of
`p`, `L(t')^*K` is relatively perfect over both factors of the fibre and its integral transform
vanishes (`Spaces.Dbcoh.lemma_6_13` with Stacks 08GF, 04K5 proved). -/
theorem lemma_6_13_unconditional {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom), IsZero ((fibreTransform f₁ f₂ x.hom K).obj E) :=
  lemma_6_13 f₁ f₂ (pullbackDisjoint B S hS) K p hp x hx

/-! ### Proposition 6.8, (1) ⇒ (2) -/

/-- **Proposition 6.8, (1) ⇒ (2)** (`prop:preservation_of_dbcoh`), unconditional: for `S'`
Noetherian, `f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
`p₁`-perfect, `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` (`Spaces.Dbcoh.proposition_6_8_mp` with every
input proved). -/
theorem proposition_6_8_mp_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Spaces.Dqc _ E) (hEpc : IsPseudoCoherent _ E)
    (hrel : Spaces.IsRelativelyPerfect (pullback.fst f₁ f₂) E) (A : D B S hS Y₁)
    (hA : DbCoh Y₁ A) : DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) :=
  proposition_6_8_mp (tag08F4 B S hS) (tag08F5 B S hS) (pseudoCoherentPullback B S hS)
    (tag08IK B S hS) (perfectQcoh B S hS) (tag08HP B S hS) (tag08FU2 B S hS) (tag073B B S hS)
    (openSubspaceQuasiCompact B S hS) (coherentOfIso B S hS) (tensorIsLE B S hS)
    (dbcohPerfectTensorPseudoCoherent B S hS) (properNoetherian B S hS) (dbcoh08GK B S hS)
    (properSupportOfIsProper B S hS) (dbcohCoherentFiniteType B S hS) hZ f₁ f₂ hS' hf₁ hf₂ hEq
    hEpc hrel A hA

end RelativeFM.SpacesVerified
