/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.Proposition93
import Spaces.Dbcoh.Lemma614
import Spaces.InternalHom.TensorHom

/-!
# GL26 Propositions 9.3 and 9.6 with GL26's hypotheses

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9,
**Proposition 9.3** (`prop:right_adjoint_pullback`) and **Proposition 9.6**
(`prop:left_adjoint_pullback`), in Setup 2.20 (`setup:fm_cube_pullback`): `t : T ⟶ S'` a
quasi-affine morphism of Noetherian algebraic spaces, `f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` proper and
flat, and the cube obtained by base change along `t` (`cubeMap f₁ f₂ t = t'`).

## What is proved

* `proposition_9_3` (`Proposition93Statement`): for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
  relatively perfect over `Y₂`, with `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})`, `Φ_{L(t')^*K'}` is right adjoint
  to `Φ_{L(t')^*K}` on `D_qc`; "in particular" both `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and
  `L(t')^*K' ∈ D^b_coh(Y₁ ×_{S'} Y₂ ×_{S'} T)` (bounded pseudo-coherent).
* `proposition_9_6` (`Proposition96Statement`): for `K` pseudo-coherent and relatively perfect over
  `Y₁`, with `K' = 𝐑𝓗om(K, (f'₂)^×𝒪_{Y₁})`, `Φ_{L(t')^*K'}` is left adjoint to `Φ_{L(t')^*K}` on
  `D_qc`, and `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.
* `nonempty_adjunction_of_isos`: an adjunction transfers to functors isomorphic to its functors
  after the inclusions.

## Proof

The forms `prop_9_3_of_lemma_9_2`, `prop_9_6_of_lemma92Statement`
(`Spaces/BaseChangeAdjoints/Proposition93.lean`) take as hypotheses on the fibered square
`(t', g'₁, f'₁, t₂)` (resp. `(t', g'₂, f'₂, t₁)`) that the four spaces are Noetherian, `f'ᵢ` is
proper and flat, `tᵢ` is quasi-affine, `θ_□` (Lemma 2.13) is invertible, `K ∈ D^b_coh` is
relatively perfect, and `L(t')^*K` is quasi-perfect (and pseudo-coherent) over the base-changed
factor.  Each is derived from GL26's hypotheses:

* the spaces of the cube are Noetherian: proper over the Noetherian `S'`, `T`
  (`ProperNoetherianInput`);
* `f'₁` is proper and flat and `t₂` quasi-affine, by base change;
* `θ_□` is invertible: flat base change, Stacks 08IR (`Mates.lemma_7_20_three_imp_one`), as `f'₁` is
  flat, hence Tor independent of `t₂`;
* `K ∈ D^b_coh`: `K` is pseudo-coherent, hence in `D^-_coh` (Stacks 08IK), and relatively perfect,
  hence bounded (Proposition 6.2, second clause; Remark 4.2 (1));
* `L(t')^*K` is relatively perfect over `Y₂ ×_{S'} T` (Theorem 6.16, (1) ⇒ (2),
  `Dbcoh.isRelPerfOverSnd_baseChangeKernel`) and pseudo-coherent (Stacks 08H4), hence
  `g'₁`-quasi-perfect (Proposition 6.2).

Boundedness is never obtained from pulling back along `t'`: `L(t')^*K` is bounded because it is
relatively perfect.  For 9.6 the face is `(t', g'₂, f'₂, t₁)` and `Y₁`, `Y₂` exchange roles.

The "in particular" clauses (GL26: "follows from Lemmas 5.15 and 5.3") are
`dbCoh_qcHom_upperTimes_structure` (`Proposition93.lean`): for `K'` with `p = f'₁` (resp. `f'₂`);
for `L(t')^*K'` with `p = g'₁` and `E = L(t')^*K` (pseudo-coherent and relatively perfect over
`Y₂ ×_{S'} T`), since `L(t')^*K' ≅ 𝐑𝓗om(L(t')^*K, (g'₁)^×𝒪)` by Lemma 9.2.

The right adjoint of `prop_9_3_of_lemma_9_2` is `A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A)`; the
integral transform `Φ_{L(t')^*K'}` of GL26 §2.3 is `A ↦ R(g'₂)_*(L(g'₁)^*A ⊗^L L(t')^*K')`
(`spanTransform`); they are identified by the symmetry of `⊗^L` (`tensorBraiding`).

## Rendering

`(f'₁)^×` (the right adjoint of `R(f'₁)_*`, Stacks 0E55) stands for GL26's `(f'₁)^!`: they are
isomorphic for the proper `f'₁` (Lemma 2.22).  `𝐑𝓗om` is `qcHom adjZ` for any coherator `adjZ`
(Lemma 2.11).  "`Φ_{L(t')^*K'}` is right adjoint to `Φ_{L(t')^*K}` on `D_qc`" is: for every pair of
functors on `D_qc` lifting the two integral transforms, there is an adjunction between them.

## Inputs

Tagged AxiomMath inputs, and the premises `Lemma92Statement` (Lemma 9.2, proved in `SpacesVerified`
as `lemma_9_2_unconditional`), `Properness.Proposition62Statement` (Proposition 6.2, `Properness.proposition_6_2`;
`SpacesVerified.proposition_6_2_unconditional`), `RelPerfect.Lemma44Statement` (Lemma 4.4, proved in
`SpacesVerified/RelPerfect.lean`), and for the "in particular" clauses `Reflexive.Lemma515Statement`
(Lemma 5.15, `SpacesVerified.Duality.lemma_5_15`) and `Reflexive.lemma_5_3_pseudoCoherentStatement`
(Lemma 5.3 (3), `lemma_5_3_pseudoCoherent_unconditional`).

## Non-vacuity

The hypotheses hold over an affine, locally Noetherian base with `S' = T = Y₁ = Y₂` the base space,
`t = f₁ = f₂ = 𝟙` and `K = 0` (`Statements.setup_hypotheses_satisfiable`); the functors `F`, `G`
exist (`transform`, and its analogue for the reverse span, lift the integral transforms to `D_qc`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The object of `Sp` (quasi-compact quasi-separated algebraic spaces) underlying a Noetherian
algebraic space. -/
abbrev spOfNoetherian {hZ : B.Contains (⊤_ Scheme.{u})} {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) : Mates.Sp B S hS hZ :=
  ⟨X, hX.1, hX.2.1⟩

/-- An adjunction `F₀ ⊣ G₀` between full subcategories transfers to any `F`, `G` that agree with
`F₀`, `G₀` after the (fully faithful) inclusions. -/
theorem nonempty_adjunction_of_isos {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {ι₁ : C₁ ⥤ D₁} {ι₂ : C₂ ⥤ D₂} (h₁ : ι₁.FullyFaithful)
    (h₂ : ι₂.FullyFaithful) {F F₀ : C₁ ⥤ C₂} {G G₀ : C₂ ⥤ C₁} (adj₀ : F₀ ⊣ G₀)
    (eF : F ⋙ ι₂ ≅ F₀ ⋙ ι₂) (eG : G ⋙ ι₁ ≅ G₀ ⋙ ι₁) : Nonempty (F ⊣ G) :=
  ⟨(adj₀.ofNatIsoLeft ((h₂.whiskeringRight _).preimageIso eF).symm).ofNatIsoRight
    ((h₁.whiskeringRight _).preimageIso eG).symm⟩

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`) **with GL26's hypotheses**: in Setup 2.20
(`setup:fm_cube_pullback`) with `t : T ⟶ S'` quasi-affine, `S'`, `T` Noetherian and `f₁`, `f₂`
proper and flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over `Y₂`,
and `K' := 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` (`f'₁ = pullback.snd f₁ f₂`; `𝐑𝓗om` for a coherator `adjZ`).
Then

1. `Φ_{L(t')^*K'}` is right adjoint to `Φ_{L(t')^*K}` on `D_qc`: for all functors `F`, `G` on
   `D_qc` lifting `Φ_{L(t')^*K} = fibreTransform f₁ f₂ t K` (from `Y₁ ×_{S'} T` to `Y₂ ×_{S'} T`)
   and `Φ_{L(t')^*K'} = spanTransform g'₁ g'₂ (L(t')^*K')` (from `Y₂ ×_{S'} T` to `Y₁ ×_{S'} T`),
   there is an adjunction `F ⊣ G`;
2. "in particular", for the kernel `K'` on `Y₁ ×_{S'} Y₂`: `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)`;
3. "in particular", for the kernel `L(t')^*K'` of the right adjoint, on
   `Y₁ ×_{S'} Y₂ ×_{S'} T`: `L(t')^*K' ∈ D^b_coh`.

(GL26's "the kernel of the right adjoint is a bounded pseudocoherent complex": clause 3 is the
literal reading, clause 2 what GL26's proof gives; at `t = 1` they agree.  `(f'₁)^× ≅ (f'₁)^!` by
Lemma 2.22, module docstring, "Rendering".) -/
def Proposition93Statement (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T → IsQuasiAffineHom t →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverSnd f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        (∀ (F : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory)
          (G : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
            spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
              (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
              (baseChangeKernel f₁ f₂ t ((qcHom adjZ K).obj
                ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
                  (QuasiPerfectRest.structureQcObj Y₂))).obj)) →
          Nonempty (F ⊣ G)) ∧
        DbCoh _ ((qcHom adjZ K).obj ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
          (QuasiPerfectRest.structureQcObj Y₂))).obj ∧
        DbCoh _ (baseChangeKernel f₁ f₂ t ((qcHom adjZ K).obj
          ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
            (QuasiPerfectRest.structureQcObj Y₂))).obj)

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`) **with GL26's hypotheses**: in Setup 2.20
(`setup:fm_cube_pullback`) with `t : T ⟶ S'` quasi-affine, `S'`, `T` Noetherian and `f₁`, `f₂`
proper and flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over `Y₁`,
and `K' := 𝐑𝓗om(K, (f'₂)^×𝒪_{Y₁})` (`f'₂ = pullback.fst f₁ f₂`; `𝐑𝓗om` for a coherator `adjZ`).
Then

1. `Φ_{L(t')^*K'}` is left adjoint to `Φ_{L(t')^*K}` on `D_qc`: for all functors `F`, `G` on
   `D_qc` lifting `Φ_{L(t')^*K'} = spanTransform g'₁ g'₂ (L(t')^*K')` (from `Y₂ ×_{S'} T` to
   `Y₁ ×_{S'} T`) and `Φ_{L(t')^*K} = fibreTransform f₁ f₂ t K`, there is an adjunction `F ⊣ G`;
2. `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.

(`(f'₂)^× ≅ (f'₂)^!` by Lemma 2.22, module docstring, "Rendering".) -/
def Proposition96Statement (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T → IsQuasiAffineHom t →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverFst f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        (∀ (F : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory)
          (G : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory),
          (F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙
            spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
              (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
              (baseChangeKernel f₁ f₂ t ((qcHom adjZ K).obj
                ((upperTimes h08FA h0E55 (pullback.fst f₁ f₂) hp).obj
                  (QuasiPerfectRest.structureQcObj Y₁))).obj)) →
          (G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ fibreTransform f₁ f₂ t K.obj) →
          Nonempty (F ⊣ G)) ∧
        DbCoh _ ((qcHom adjZ K).obj ((upperTimes h08FA h0E55 (pullback.fst f₁ f₂) hp).obj
          (QuasiPerfectRest.structureQcObj Y₁))).obj

variable (hassoc : Mates.PullTensorAssocInput B S hS)
  (hbraid : Mates.PullTensorBraidingInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hT : Mates.TensorHomDiagonalPerfectInput B S hS)
  (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (h08FA : Tag08FAInput B S hS) (h08F4 : Tag08F4Input B S hS)
  (h0E55 : Tag0E55Input B S hS) (h08F5 : Tag08F5Input B S hS) (h0A8A : Tag0A8AInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (h08IR : Mates.Tag08IRInput B S hS)
  (hA : BaseChange.CompIsoAgreeInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (hcoi : LP26.CoherentOfIsoInput B S hS) (hcoz : LP26.CoherentOfIsZeroInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS) (htr : QuasiPerfect.QcohTruncLEInput B S hS)
  (h09MB : LP26.Tag09MBInput B S hS) (hbd : LP26.PerfectBoundedAboveInput B S hS)
  (h0GFH : QuasiPerfect.Tag0GFHInput B S hS) (h0GFI : QuasiPerfect.Tag0GFIInput B S hS)
  (h04NX : Duality.Tag04NXInput B S hS) (hcounit : LP26.OpenImmersionCounitInput B S hS)
  (hres : LP26.EtaleRestrictionSupportInput B S hS) (hEDS : LP26.EDSOfComplSubsetInput B S hS)
  (h08GGu : LP26.Tag08GGUnitInput B S hS) (hdisj : LP26.PullbackDisjointInput B S hS)
  (h0AFJ : LP26.Tag0AFJInput B S hS) (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h0GFD : Supported.Tag0GFDInput B S hS)
  (h92 : Lemma92Statement h08F4 h08FA h0E55)
  (h62 : Properness.Proposition62Statement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ : B.Contains (⊤_ Scheme.{u}), RelPerfect.Lemma44Statement B S hS hZ)
  (h515 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    Reflexive.Lemma515Statement hZ h08FA h08F4 h0E55 hsrc)
  (h53 : ∀ hZ : B.Contains (⊤_ Scheme.{u}),
    Reflexive.lemma_5_3_pseudoCoherentStatement hZ h08FA h0E55 hO)

set_option maxHeartbeats 1000000 in
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb h08IR hA
  h08F4 h08F5 h073B h073B2 hsrc htor hsymm hN h08IKp h08H4 hcoi hcoz hO htr h09MB hbd h0GFH h0GFI
  h04NX hcounit hres hEDS h08GGu hdisj h0AFJ h92 h62 h44 h515 h53 in
/-- **Proposition 9.3** (`prop:right_adjoint_pullback`) with GL26's hypotheses
(`Proposition93Statement`).  The adjunction is `prop_9_3_of_lemma_9_2` on the face
`(t', g'₁, f'₁, t₂)` of the cube, its hypotheses derived from GL26's (module docstring); clause 2 is
`dbCoh_qcHom_upperTimes_structure` for `f'₁` (Lemmas 5.15, 5.3); clause 3 is the same for `g'₁` and
`L(t')^*K` (which is `g'₁`-perfect and pseudo-coherent), carried to `L(t')^*K'` by Lemma 9.2. -/
theorem proposition_9_3 : Proposition93Statement h08FA h0E55 := by
  intro hZ S' T Y₁ Y₂ f₁ f₂ t hS' hTN ht hf₁ hfl₁ hf₂ hfl₂ K hKpc hKrp hp Q adjZ
  -- the spaces of the cube are Noetherian
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hU₁ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hTN (isProperHom_snd hf₁)
  have hU₂ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hTN (isProperHom_snd hf₂)
  have hg'₁ : IsProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_snd (isProperHom_snd hf₁)
  have hY' := isNoetherianSpace_of_isProperHom hN hZ _ hU₂ hg'₁
  -- the face `(t', g'₁, f'₁, t₂)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let g : spOfNoetherian hU₂ ⟶ spOfNoetherian hY₂ := ObjectProperty.homMk (pullback.fst f₂ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₂ :=
    ObjectProperty.homMk (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  let q : spOfNoetherian hY' ⟶ spOfNoetherian hU₁ :=
    ObjectProperty.homMk (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hfl : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hg : IsQuasiAffineHom (pullback.fst f₂ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht
  -- `θ_□` is invertible: flat base change (Stacks 08IR)
  have hθ : IsIso ((Mates.lemma_2_13 hZ h08F4 h08FA).theta (Mates.commSq_of_isPullback sq)) :=
    Mates.lemma_7_20_three_imp_one h08F4 h08FA h08IR hA sq (htor f.hom g.hom hfl)
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (h62 hZ (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) K.obj
    (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).2 hKrp
  -- `L(t')^*K` is relatively perfect over `Y₂ ×_{S'} T` (Theorem 6.16) and pseudo-coherent
  -- (Stacks 08H4), hence `g'₁`-quasi-perfect (Proposition 6.2)
  have hKt : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
      (h44 hZ) htor hsymm hN f₁ f₂ t hS' hTN hf₁ hfl₁ hf₂ ht hKrp
  have hKtq : Dqc _ (baseChangeKernel f₁ f₂ t K.obj) := h08F4 _ K.obj K.property
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) := h08H4 _ K.obj hKpc
  have hK' : IsQuasiPerfect f'.hom ((pullQc h08F4 g'.hom).obj K).obj :=
    (h62 hZ _ hU₂ hY' hg'₁ _ (dminusCoh_of_isPseudoCoherent h08IKp hZ hY' hKtq hKtpc)).1.1 hKt
  let adjY' := coheratorAdj h0CR4 hZ _ hY'.1 hY'.2.1
  refine ⟨fun F G eF eG => ?_, ?_, ?_⟩
  · let adj₀ := prop_9_3_of_lemma_9_2 (hassoc := hassoc) (hbraid := hbraid) (h08IN := h08IN)
      (hT := hT) (h06 := h06) (h08F3 := h08F3) (h0AEC := h0AEC) (h0AED := h0AED)
      (h0CR4 := h0CR4) (h08FA := h08FA) (h08F4 := h08F4) (h0E55 := h0E55) (h08F5 := h08F5)
      (h0A8A := h0A8A) (hPq := hPq) (h09M8 := h09M8) (hsuppT := hsuppT) sq hθ adjZ adjY' q K h92
      hY₂ hW hU₂ hY' (isProperHom_snd hf₁) hfl hg hK hKrp hK'
    -- identify `F`, `G` with the functors of `adj₀`; `Φ_{L(t')^*K'}` up to the symmetry of `⊗^L`
    exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
      (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull f'.hom)
        (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push q.hom)))
  · -- `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)` (Lemmas 5.15, 5.3)
    exact dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hsrc hN h08IKp h62 hcoi hcoz hO
      h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS
      h08GGu hdisj h0AFJ h515 h53 (pullback.snd f₁ f₂) hY₂ hW (isProperHom_snd hf₁) hp adjZ K hKpc
      hKrp
  · -- `L(t')^*K' ≅ 𝐑𝓗om(L(t')^*K, (g'₁)^×𝒪) ∈ D^b_coh` (Lemma 9.2; Lemmas 5.15, 5.3 for `g'₁`)
    have h92K := h92 hZ sq hY₂ hW hU₂ hY' (isProperHom_snd hf₁) hfl hg hθ adjZ adjY' K hK hKrp
    have hD := dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hsrc hN h08IKp h62 hcoi hcoz hO
      h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS
      h08GGu hdisj h0AFJ h515 h53 f'.hom hU₂ hY' hg'₁ (Mates.isQcqsHom f') adjY'
      ((pullQc h08F4 g'.hom).obj K) hKtpc hKt
    exact (DbCoh _).prop_of_iso ((Dqc _).ι.mapIso (@asIso _ _ _ _ _ h92K).symm) hD

set_option maxHeartbeats 1000000 in
include hassoc hbraid h08IN hT h06 h08F3 h0AEC h0AED h0CR4 h0A8A hPq h09M8 hsuppT h08FAb h08IR hA
  h08F4 h08F5 h073B h073B2 hsrc htor hsymm hN h08IKp h08H4 hcoi hcoz hO htr h09MB hbd h0GFH h0GFI
  h04NX hcounit hres hEDS h08GGu hdisj h0AFJ h09JB hGEt hpt h0GFD h92 h62 h44 h515 h53 in
/-- **Proposition 9.6** (`prop:left_adjoint_pullback`) with GL26's hypotheses
(`Proposition96Statement`).  The adjunction is `prop_9_6_of_lemma92Statement` on the face
`(t', g'₂, f'₂, t₁)` of the cube, its hypotheses derived from GL26's (module docstring, with the
roles of `Y₁`, `Y₂` exchanged); clause 2 is `dbCoh_qcHom_upperTimes_structure` for `f'₂`
(Lemmas 5.15, 5.3). -/
theorem proposition_9_6 : Proposition96Statement h08FA h0E55 := by
  intro hZ S' T Y₁ Y₂ f₁ f₂ t hS' hTN ht hf₁ hfl₁ hf₂ hfl₂ K hKpc hKrp hp Q adjZ
  -- the spaces of the cube are Noetherian
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hU₁ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hTN (isProperHom_snd hf₁)
  have hU₂ := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hTN (isProperHom_snd hf₂)
  have hg'₂ : IsProperHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
    isProperHom_fst (isProperHom_snd hf₂)
  have hY' := isNoetherianSpace_of_isProperHom hN hZ _ hU₁ hg'₂
  -- the face `(t', g'₂, f'₂, t₁)` in `Sp`
  let f : spOfNoetherian hW ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ f₂)
  let g : spOfNoetherian hU₁ ⟶ spOfNoetherian hY₁ := ObjectProperty.homMk (pullback.fst f₁ t)
  let f' : spOfNoetherian hY' ⟶ spOfNoetherian hU₁ :=
    ObjectProperty.homMk (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
  let g' : spOfNoetherian hY' ⟶ spOfNoetherian hW := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  let q : spOfNoetherian hY' ⟶ spOfNoetherian hU₂ :=
    ObjectProperty.homMk (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
  have sq : IsPullback g'.hom f'.hom f.hom g.hom := isPullback_cubeMap_fst f₁ f₂ t
  have hfl : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  have hg : IsQuasiAffineHom (pullback.fst f₁ t) :=
    IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht
  -- `θ_□` is invertible: flat base change (Stacks 08IR)
  have hθ : IsIso ((Mates.lemma_2_13 hZ h08F4 h08FA).theta (Mates.commSq_of_isPullback sq)) :=
    Mates.lemma_7_20_three_imp_one h08F4 h08FA h08IR hA sq (htor f.hom g.hom hfl)
  -- `K ∈ D^b_coh`: pseudo-coherent and relatively perfect (Proposition 6.2)
  have hK : DbCoh _ K.obj := (h62 hZ (pullback.fst f₁ f₂) hY₁ hW (isProperHom_fst hf₂) K.obj
    (dminusCoh_of_isPseudoCoherent h08IKp hZ hW K.property hKpc)).2 hKrp
  -- `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` (Theorem 6.16) and pseudo-coherent
  -- (Stacks 08H4), hence `g'₂`-quasi-perfect (Proposition 6.2)
  have hKt : IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (baseChangeKernel f₁ f₂ t K.obj) :=
    isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
      (h44 hZ) htor hsymm hN f₁ f₂ t hS' hTN hf₁ hf₂ hfl₂ ht hKrp
  have hKtq : Dqc _ (baseChangeKernel f₁ f₂ t K.obj) := h08F4 _ K.obj K.property
  have hKtpc : IsPseudoCoherent _ (baseChangeKernel f₁ f₂ t K.obj) := h08H4 _ K.obj hKpc
  have hK' : IsQuasiPerfect f'.hom ((pullQc h08F4 g'.hom).obj K).obj :=
    (h62 hZ _ hU₁ hY' hg'₂ _ (dminusCoh_of_isPseudoCoherent h08IKp hZ hY' hKtq hKtpc)).1.1 hKt
  let adjY' := coheratorAdj h0CR4 hZ _ hY'.1 hY'.2.1
  refine ⟨fun F G eF eG => ?_, ?_⟩
  · let adj₀ := prop_9_6_of_lemma92Statement (hassoc := hassoc) (hbraid := hbraid)
      (h08IN := h08IN) (hT := hT) (h06 := h06) (h08F3 := h08F3) (h0AEC := h0AEC)
      (h0AED := h0AED) (h0CR4 := h0CR4) (h09JB := h09JB) (hGEt := hGEt) (hpt := hpt)
      (h0GFD := h0GFD) (h08FA := h08FA) (h08F4 := h08F4) (h0E55 := h0E55) (h08F5 := h08F5)
      (h0A8A := h0A8A) (h08FAb := h08FAb) (htr := htr) (hPq := hPq) (h09M8 := h09M8)
      (hsuppT := hsuppT) sq hθ adjZ adjY' q K h92 hY₁ hW hU₁ hY' (isProperHom_fst hf₂) hfl hg hK
      hKrp hK' hKtpc
    -- identify `F`, `G` with the functors of `adj₀`; `Φ_{L(t')^*K}` up to the symmetry of `⊗^L`
    exact nonempty_adjunction_of_isos (Dqc _).fullyFaithfulι (Dqc _).fullyFaithfulι adj₀ eF
      (eG ≪≫ Functor.isoWhiskerLeft ((Dqc _).ι ⋙ pull f'.hom)
        (Functor.isoWhiskerRight ((tensorBraiding _).app _).symm (push q.hom)))
  · -- `K' ∈ D^b_coh(Y₁ ×_{S'} Y₂)` (Lemmas 5.15, 5.3)
    exact dbCoh_qcHom_upperTimes_structure h08FA h08F4 h0E55 hsrc hN h08IKp h62 hcoi hcoz hO
      h08F5 h0A8A h08FAb htr hPq h09M8 h09MB hbd h0GFH h0GFI h04NX h073B hcounit hres hsuppT hEDS
      h08GGu hdisj h0AFJ h515 h53 (pullback.fst f₁ f₂) hY₁ hW (isProperHom_fst hf₂) hp adjZ K hKpc
      hKrp

end RelativeFM.Spaces.BaseChangeAdjoints
