/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.DescentAscent.Proposition1012
import Spaces.BaseChangeAdjoints.Corollary94
import Spaces.BaseChangeAdjoints.RelativeDual

/-!
# GL26 Proposition 10.11 (1): descent along a quasi-affine faithfully flat `t`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

## What is proved

* `phiQcIso`, `phiTQcIso`, `swapPhiQcIso`, `swapPhiTQcIso`: the transforms `Φ_K`, `Φ_{L(t')^*K}`
  of a cube (`PhiQc`, `PhiTQc`) are the transforms `BaseChangeAdjoints.transform` of Proposition
  9.3, and the right adjoint of Proposition 9.3 is `Φ_{K'}` of the exchanged cube.
* `isIso_map_counit_of_mates`: the categorical step for the counit (`eq:ff_descent2`).
* `descent_dqc`: if `Φ_{L(t')^*K}` is fully faithful (an equivalence) on `D_qc`, so is `Φ_K`,
  for `t` quasi-affine, flat and surjective.  GL26's proof: `Lt₁^*(η_E)` is the unit
  `η'_{Lt₁^*E}` up to the isomorphisms `α^{K'}` (Lemma 6.11) and `λ^K` (Proposition 10.5)
  (`eq:ff_descent1`), similarly for the counit (`eq:ff_descent2`), and `Lt_i^*` reflects
  isomorphisms (Lemma 2.14, `lem:faithfully_flat_is_conservative`).
* **`Proposition1011OneStatement`, `proposition_10_11_one_fullyFaithful`,
  `proposition_10_11_one_of_corollary_9_4`: Proposition 10.11 (1)** (`prop:descent`, case
  `prop:descent1`): the fully faithful case, and the equivalence case conditional on
  `Corollary94Statement` (which `BaseChangeAdjoints.corollary_9_4_of` derives from
  `Proposition93KernelStatement`).  Proof: Lemma 10.9 over `T` (`D^b_coh` ⇒ `D_qc`),
  `descent_dqc`, Lemma 10.9 over `S'` (`D_qc` ⇒ `D^b_coh`).

## What is used

Tagged AxiomMath inputs, and the premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44`
(Lemma 4.4), `h62` (Proposition 6.2), all proved in `SpacesVerified`, and `h92`
(`BaseChangeAdjoints.Lemma92Statement`, Lemma 9.2), which gives the adjunction
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` through Proposition 9.3 (`BaseChangeAdjoints.prop_9_3_of`).

## Deviations

* "Faithfully flat" is rendered as flat and surjective.
* GL26 argues with cones of the unit (counit) on `D^b_coh`; here the unit and counit are shown
  invertible on `D_qc` and Lemma 10.9 transfers the conclusion to `D^b_coh`, as in the proof of
  Proposition 10.12.
* Part (2) (`prop:descent2_closed`, closed points) is not in this file.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The transforms of a cube as `BaseChangeAdjoints.transform` -/

section Transforms

variable (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)

/-- `Φ_K` of a cube (`PhiQc`) is the transform `BaseChangeAdjoints.transform` along `f'₂`, `f'₁`
(componentwise the identity). -/
def phiQcIso : PhiQc h4 h5 hFA hC hK ≅
    BaseChangeAdjoints.transform h4 h5 hFA C.f'₂ C.f'₁ hC.qc_f'₁ hC.qs_f'₁ ⟨K, hK⟩ :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `Φ_{L(t')^*K}` of a cube (`PhiTQc`) is the transform along `g'₂`, `g'₁` of `L(t')^*K`. -/
def phiTQcIso : PhiTQc h4 h5 hFA hC hK ≅
    BaseChangeAdjoints.transform h4 h5 hFA C.g'₂ C.g'₁ hC.qc_g'₁ hC.qs_g'₁
      ((pullQc h4 C.t').obj ⟨K, hK⟩) :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The right adjoint of Proposition 9.3 in the order of its proof, `A ↦ R(p)_*(K' ⊗^L L(q)^*A)`,
is `Φ_{K'}` of the exchanged cube (`L(q)^*A ⊗^L K'`), through the symmetry of `⊗^L`. -/
def swapPhiQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc h4 C.f'₁ ⋙ tensorQc h5 K' ⋙ pushQc hFA C.f'₂ hC'.qc_f'₁ hC'.qs_f'₁ ≅
      PhiQc h4 h5 hFA hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc h4 C.f'₁) (Functor.isoWhiskerRight (braidQc h5 K') _) ≪≫
    (phiQcIso h4 h5 hFA hC' K'.property).symm

/-- The same for the base-changed kernels: `A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A)` is
`Φ_{L(t')^*K'}` of the exchanged cube. -/
def swapPhiTQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc h4 C.g'₁ ⋙ tensorQc h5 ((pullQc h4 C.t').obj K') ⋙
        pushQc hFA C.g'₂ hC'.qc_g'₁ hC'.qs_g'₁ ≅
      PhiTQc h4 h5 hFA hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc h4 C.g'₁) (Functor.isoWhiskerRight (braidQc h5 _) _) ≪≫
    (phiTQcIso h4 h5 hFA hC' K'.property).symm

end Transforms

/-! ### The counit through a mate -/

section CounitMate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂}

/-- If `α : R₁ ⋙ G ⟶ H ⋙ R₂` and its mate `G ⋙ L₂ ⟶ L₁ ⋙ H` are isomorphisms, then `H` carries
the counit of `L₁ ⊣ R₁` at `d` to an isomorphism as soon as the counit of `L₂ ⊣ R₂` at `H d` is one
(`mateEquiv_counit_symm`). -/
theorem isIso_map_counit_of_mates (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂)
    (hα : IsIso α) (hlam : IsIso ((mateEquiv adj₁ adj₂).symm α)) (d : D₁)
    (hε : IsIso (adj₂.counit.app (H.obj d))) : IsIso (H.map (adj₁.counit.app d)) := by
  have h := mateEquiv_counit_symm adj₁ adj₂ α d
  have : IsIso (L₂.map (α.app d) ≫ adj₂.counit.app (H.obj d)) := inferInstance
  rw [h] at this
  exact IsIso.of_isIso_comp_left (((mateEquiv adj₁ adj₂).symm α).app (R₁.obj d)) _

end CounitMate

/-! ### The statement of Proposition 10.11 (1) -/

/-- **Proposition 10.11 (1)** (`prop:descent`, case `prop:descent1`).  In Setup 2.20 (`S'`, `T`
Noetherian, `f_i` proper flat) with `t` quasi-affine and faithfully flat, let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  If
`Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an equivalence (`equiv = true`), on
`D^b_coh`, then so is `Φ_K`.  "Faithfully flat" is rendered as flat and surjective. -/
def Proposition1011OneStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    IsQuasiAffineHom t → IsFlatHom t → IsSurjective B S hS t.hom →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool, FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)

/-! ### Descent on `D_qc`, and Proposition 10.11 (1) -/

section Descent

variable (h06 : Tag06UQInput B S hS) (h08F3 : Supported.Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)
  (h0CR4 : Tag0CR4Input B S hS) (hassoc : PullTensorAssocInput B S hS)
  (hbraid : PullTensorBraidingInput B S hS) (hT : TensorHomDiagonalPerfectInput B S hS)
  (h0A8A : Tag0A8AInput B S hS)
  (h4 : Tag08F4Input B S hS) (h5 : Tag08F5Input B S hS) (hFA : Tag08FAInput B S hS)
  (hIN : Tag08INInput B S hS) (hN : ProperNoetherianInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h62 : Properness.Proposition62Statement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ, RelPerfect.Lemma44Statement B S hS hZ)
  (h92 : BaseChangeAdjoints.Lemma92Statement h4 hFA h0E55)
  (h08G8 : LP26.PerfectPseudoCoherentInput B S hS)
  (h312 : Properness.Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h08IK : LP26.Tag08IKInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
  (h08FU : LP26.Tag08FU2Input B S hS) (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS)
  (hiso : LP26.CoherentOfIsoInput B S hS) (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxHeartbeats 400000 in
-- the two adjunctions of Proposition 9.3 on the cube of Setup 2.20 are large terms
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 in
/-- **Descent of full faithfulness on `D_qc`** (GL26, proof of Proposition 10.11 (1)): in Setup 2.20
with `t` quasi-affine and faithfully flat, for `K ∈ D_qc` pseudo-coherent and relatively perfect
over `Y₂`, if `Φ_{L(t')^*K}` is fully faithful on `D_qc` so is `Φ_K`.  GL26's argument
(`eq:ff_descent1`): with the adjunctions `Φ_K ⊣ Φ_{K'}` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` of
Proposition 9.3 (the second from Lemma 9.2, `h92`), `Lt₁^*(η_E)` is identified with the unit
`η'_{Lt₁^*E}` up to the isomorphisms `α^{K'}` (Lemma 6.11) and `λ^K` (Proposition 10.5), and
`Lt₁^*` reflects isomorphisms (Lemma 2.14, `t₁` faithfully flat).  For equivalences the same
argument with the counit (`eq:ff_descent2`, `isIso_map_counit_of_mates`) and `t₂`. -/
theorem descent_dqc (hS' : IsNoetherianSpace hZ S') (hT' : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (Dqc _) (Dqc _) (fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT' (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT' (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom hN hZ
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ t)
  have := Dqc_isTriangulated h06 (pullback f₂ t)
  have := Dqc_isTriangulated h06 (pullback f₁ f₂)
  have := Dqc_isTriangulated h06 (pullback (pullback.snd f₁ t) (pullback.snd f₂ t))
  -- the cube and the exchanged cube
  have hC : PushQcqs (setupCube f₁ f₂ t) :=
    ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
      Kernels.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
      h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _,
      h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _⟩
  have hC' : PushQcqs (swapCube (setupCube f₁ f₂ t)) :=
    ⟨Kernels.isQuasiCompact_of_isProper (isProperHom_fst hf₂),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_fst hf₂),
      Kernels.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
      Kernels.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
      h073B hZ Y₂.2 hY₂.2.1 hY₂T.1 _, h073B2 hZ (pullback f₂ t).2 hY₂T.2.1 _,
      h073B hZ Y₁.2 hY₁.2.1 hY₁T.1 _, h073B2 hZ (pullback f₁ t).2 hY₁T.2.1 _⟩
  have hfl'₁ : IsFlatHom (pullback.snd f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hfl'₂ : IsFlatHom (pullback.fst f₁ f₂) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  have ht'qc := h073B hZ (pullback f₁ f₂).2 hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom
  have ht'qs := h073B2 hZ (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom
  -- the square of Proposition 9.3 at `t`, in `Sp`
  let Ysp : Sp B S hS hZ := ⟨pullback f₁ f₂, hW.1, hW.2.1⟩
  let Xsp : Sp B S hS hZ := ⟨Y₂, hY₂.1, hY₂.2.1⟩
  let X'sp : Sp B S hS hZ := ⟨pullback f₂ t, hY₂T.1, hY₂T.2.1⟩
  let Y'sp : Sp B S hS hZ := ⟨pullback (pullback.snd f₁ t) (pullback.snd f₂ t), hWT.1, hWT.2.1⟩
  let Wsp : Sp B S hS hZ := ⟨pullback f₁ t, hY₁T.1, hY₁T.2.1⟩
  let fsp : Ysp ⟶ Xsp := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let gsp : X'sp ⟶ Xsp := ObjectProperty.homMk (pullback.fst f₂ t)
  let f'sp : Y'sp ⟶ X'sp := ObjectProperty.homMk (pullback.snd _ _)
  let g'sp : Y'sp ⟶ Ysp := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  let qsp : Y'sp ⟶ Wsp := ObjectProperty.homMk (pullback.fst _ _)
  have sq : IsPullback g'sp.hom f'sp.hom fsp.hom gsp.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hflt₂ : IsFlatHom (pullback.fst f₂ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t).flip htfl
  have hθ := isIso_theta_of_isFlat h4 hFA h08IR hA hTF hTS sq hflt₂
  -- the kernels
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  let adjZ := coheratorAdj h0CR4 hZ _ hW.1 hW.2.1
  let adjZT := coheratorAdj h0CR4 hZ _ hWT.1 hWT.2.1
  let adjY₂ := coheratorAdj h0CR4 hZ Y₂ hY₂.1 hY₂.2.1
  let adjY₂T := coheratorAdj h0CR4 hZ (pullback f₂ t) hY₂T.1 hY₂T.2.1
  let K' := (qcHom adjZ Kq).obj
    ((upperTimes hFA h0E55 fsp).obj (QuasiPerfectRest.structureQcObj Y₂))
  -- `K`, `L(t')^*K` are quasi-perfect over `Y₂`, `Y₂ ×_{S'} T` (Proposition 6.2)
  have hKm : DminusCoh _ K := Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).1.1 h2
  have hKdb : DbCoh _ K := (h62 hZ _ hY₂ hW (isProperHom_snd hf₁) K hKm).2 h2
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hKTm : DminusCoh _ (baseChangeKernel f₁ f₂ t K) :=
    Properness.dminusCoh_of_isPseudoCoherent h08IKp hZ hWT (h4 _ K hKq) (h08H4 _ K hKpc)
  have hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (baseChangeKernel f₁ f₂ t K) :=
    (h62 hZ _ hY₂T hWT (isProperHom_snd (isProperHom_snd hf₁)) _ hKTm).1.1 h2T
  -- Proposition 9.3 over `S'`: `Φ_K ⊣ Φ_{K'}`
  have h512 := proposition_5_12 (hassoc := hassoc) (hbraid := hbraid) (h08F4 := h4)
    (h08F5 := h5) (h08FA := hFA) (h0E55 := h0E55) (h08IN := hIN) (hT := hT) (h0A8A := h0A8A)
    (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (hPq := hPq) fsp.hom (isQcqsHom fsp) hY₂.1 adjZ adjY₂ Kq hqp
    (QuasiPerfectRest.structureQcObj Y₂)
  have h512' : ∀ A, IsIso (tensorComparisonQc hassoc hbraid h4 h5 hFA hIN fsp.hom h0E55
      (isQcqsHom fsp) adjZ Kq (QuasiPerfectRest.structureQcObj Y₂) A) := fun A =>
    NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans hassoc hbraid h4 h5 hFA hIN fsp.hom
      h0E55 (isQcqsHom fsp) adjZ Kq (QuasiPerfectRest.structureQcObj Y₂)) A
  let adj₀ := BaseChangeAdjoints.transformAdjOfIso hassoc hbraid h4 h5 hFA hIN h0E55
    (pullback.fst f₁ f₂) fsp.hom (hp₂ := isQcqsHom fsp) adjZ Kq hC'.qc_f'₁ hC'.qs_f'₁ h512' K'
    (Iso.refl _)
  let adj : PhiQc h4 h5 hFA hC hKq ⊣ PhiQc h4 h5 hFA hC' K'.property :=
    (adj₀.ofNatIsoLeft (phiQcIso h4 h5 hFA hC hKq).symm).ofNatIsoRight
      (swapPhiQcIso h4 h5 hFA hC' K')
  -- Proposition 9.3 at `t` (Lemma 9.2, `h92`): `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}`
  have h92' := h92 hZ sq hY₂ hW hY₂T hWT (isProperHom_snd hf₁) hfl'₁
    (IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht)
    hθ adjZ adjZT Kq hKdb h2
  have h512T := proposition_5_12 (hassoc := hassoc) (hbraid := hbraid) (h08F4 := h4)
    (h08F5 := h5) (h08FA := hFA) (h0E55 := h0E55) (h08IN := hIN) (hT := hT) (h0A8A := h0A8A)
    (h06 := h06) (h08F3 := h08F3) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC)
    (h0AED := h0AED) (hPq := hPq) f'sp.hom (isQcqsHom f'sp) hY₂T.1 adjZT adjY₂T
    ((pullQc h4 g'sp.hom).obj Kq) hqpT (QuasiPerfectRest.structureQcObj X'sp.obj)
  have h512T' : ∀ A, IsIso (tensorComparisonQc hassoc hbraid h4 h5 hFA hIN f'sp.hom h0E55
      (isQcqsHom f'sp) adjZT ((pullQc h4 g'sp.hom).obj Kq)
      (QuasiPerfectRest.structureQcObj X'sp.obj) A) := fun A =>
    NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans hassoc hbraid h4 h5 hFA hIN f'sp.hom
      h0E55 (isQcqsHom f'sp) adjZT ((pullQc h4 g'sp.hom).obj Kq)
      (QuasiPerfectRest.structureQcObj X'sp.obj)) A
  let adj'₀ := BaseChangeAdjoints.prop_9_3_of hassoc hbraid h4 h5 hFA hIN h0E55 sq hθ adjZ adjZT
    qsp Kq h92' h512T'
  let adj' : PhiTQc h4 h5 hFA hC hKq ⊣ PhiTQc h4 h5 hFA hC' K'.property :=
    (adj'₀.ofNatIsoLeft (phiTQcIso h4 h5 hFA hC hKq).symm).ofNatIsoRight
      (swapPhiTQcIso h4 h5 hFA hC' K')
  -- `α^{K'}` (Lemma 6.11 for `K'`) and `λ^K` (Proposition 10.5) are isomorphisms
  obtain ⟨hα, -, -⟩ := lemma_10_2_qc_of_isFlat h4 h5 hFA hC' K'.property hF hA h08IR hTF hTS hIN
    hfl'₂ hfl'₁ ht'qc ht'qs
  have hlam := proposition_10_5 h4 h5 hFA hF hA h08IR hTF hTS hIN (setupCube f₁ f₂ t) hC hC' hKq
    K'.property hfl'₁ hfl'₂ ht'qc ht'qs adj adj'
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  let e' : PhiTQc h4 h5 hFA hC hKq ⋙ (Dqc (pullback f₂ t)).ι ≅
      (Dqc (pullback f₁ t)).ι ⋙ fibreTransform f₁ f₂ t K := Iso.refl _
  let e : PhiQc h4 h5 hFA hC hKq ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K := Iso.refl _
  have hflt₁ : IsFlatHom (pullback.fst f₁ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t).flip htfl
  have hst₁ : IsSurjective B S hS (pullback.fst f₁ t).hom :=
    isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₁ t).flip hts
  have hst₂ : IsSurjective B S hS (pullback.fst f₂ t).hom :=
    isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₂ t).flip hts
  -- if `Φ_{L(t')^*K}` is fully faithful, `Lt₁^*(η_E)` is invertible (`eq:ff_descent1`), hence `η_E`
  -- (Lemma 2.14)
  have hunit : (PhiTQc h4 h5 hFA hC hKq).Full → (PhiTQc h4 h5 hFA hC hKq).Faithful →
      IsIso adj.unit := fun _ _ => by
    have hη' : IsIso adj'.unit := adj'.unit_isIso_of_L_fully_faithful
    have hη : ∀ E, IsIso (adj.unit.app E) := fun E => by
      have hsq := unit_mateEquiv_symm adj adj' (alphaQc h4 h5 hFA hC' K'.property) E
      have h₁ : IsIso ((pullQcP h4 (swapCube (setupCube f₁ f₂ t)).t₂).map (adj.unit.app E) ≫
          (alphaQc h4 h5 hFA hC' K'.property).app _) :=
        (congrArg IsIso hsq).mpr (@IsIso.comp_isIso _ _ _ _ _ _ _
          (NatIso.isIso_app_of_isIso adj'.unit _)
          (@Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.isIso_app_of_isIso _ _)))
      have hαE : IsIso ((alphaQc h4 h5 hFA hC' K'.property).app
          ((PhiQc h4 h5 hFA hC hKq).obj E)) := NatIso.isIso_app_of_isIso _ _
      have h₂ : IsIso ((pullQcP h4 (swapCube (setupCube f₁ f₂ t)).t₂).map (adj.unit.app E)) :=
        @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hαE h₁
      have h₃ : IsIso ((pull (pullback.fst f₁ t)).map (adj.unit.app E).hom) :=
        @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₁ t)).ι
          ((pullQcP h4 (swapCube (setupCube f₁ f₂ t)).t₂).map (adj.unit.app E)) h₂
      have h₄ : IsIso (adj.unit.app E).hom := Conservative.lemma_2_14_isIso hex hsupp hempty h06
        (pullback.fst f₁ t) hflt₁ hst₁ _ E.property
        ((PhiQc h4 h5 hFA hC hKq ⋙ PhiQc h4 h5 hFA hC' K'.property).obj E).property h₃
      have : IsIso ((Dqc Y₁).ι.map (adj.unit.app E)) := h₄
      exact isIso_of_reflects_iso _ (Dqc Y₁).ι
    exact NatIso.isIso_of_isIso_app _
  refine ⟨fun hff => ?_, fun heq => ?_⟩
  · obtain ⟨_, _⟩ := (fullyFaithfulOn_iff_of_forall (fun X => X.property)
      (fun Y => Y.property)).1 ((fullyFaithfulOn_iff_of_iso e' le_rfl).1 hff)
    have := hunit inferInstance inferInstance
    exact (fullyFaithfulOn_iff_of_iso e le_rfl).2
      ((fullyFaithfulOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2
        ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩)
  · have hΦ' : (PhiTQc h4 h5 hFA hC hKq).IsEquivalence :=
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).1
        ((isEquivalenceOn_iff_of_iso e' le_rfl le_rfl).1 heq)
    have := hunit inferInstance inferInstance
    have hε' : ∀ Y, IsIso (adj'.counit.app Y) := fun Y =>
      adj'.isIso_counit_app_of_iso ((PhiTQc h4 h5 hFA hC hKq).objObjPreimageIso Y).symm
    -- `Lt₂^*(ε_A)` is invertible (`eq:ff_descent2`), hence `ε_A` (Lemma 2.14)
    have hε : ∀ A, IsIso (adj.counit.app A) := fun A => by
      have h₂ := isIso_map_counit_of_mates adj adj' (alphaQc h4 h5 hFA hC' K'.property) hα hlam A
        (hε' _)
      have h₃ : IsIso ((pull (pullback.fst f₂ t)).map (adj.counit.app A).hom) :=
        @Functor.map_isIso _ _ _ _ _ _ (Dqc (pullback f₂ t)).ι
          ((pullQcP h4 (swapCube (setupCube f₁ f₂ t)).t₁).map (adj.counit.app A)) h₂
      have h₄ : IsIso (adj.counit.app A).hom := Conservative.lemma_2_14_isIso hex hsupp hempty h06
        (pullback.fst f₂ t) hflt₂ hst₂ _
        ((PhiQc h4 h5 hFA hC' K'.property ⋙ PhiQc h4 h5 hFA hC hKq).obj A).property A.property h₃
      have : IsIso ((Dqc Y₂).ι.map (adj.counit.app A)) := h₄
      exact isIso_of_reflects_iso _ (Dqc Y₂).ι
    have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
    exact (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).2
      ((isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property)).2
        adj.toEquivalence.isEquivalence_functor)


set_option synthInstance.maxHeartbeats 400000 in
-- instances on the triangulated subcategories `D_qc` of the fibre products
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), both cases: the fully faithful
case, and the equivalence case from Corollary 9.4.  Proof: Lemma 10.9 over `T` for `L(t')^*K`
(`D^b_coh` ⇒ `D_qc`, which needs no Corollary 9.4), the descent on `D_qc` (`descent_dqc`), and
Lemma 10.9 over `S'` (`D_qc` ⇒ `D^b_coh`; for equivalences this is where Corollary 9.4 enters).
`L(t')^*K` is pseudo-coherent (Stacks 08H4) and relatively perfect over each `Y_i ×_{S'} T`
(`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`). -/
theorem proposition_10_11_one_core (hS' : IsNoetherianSpace hZ S') (hT' : IsNoetherianSpace hZ T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) ∧
    (BaseChangeAdjoints.Corollary94Statement B S hS →
      IsEquivalenceOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ t) hT' (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₂ t) hT' (isProperHom_snd hf₂)
  have hbase := lemma_10_9_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
  have hfl₁T : IsFlatHom (pullback.snd f₁ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t) hfl₁
  have hfl₂T : IsFlatHom (pullback.snd f₂ t) :=
    Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t) hfl₂
  have h1T := isRelPerfOverFst_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hf₂ hfl₂ ht h1
  have h2T := isRelPerfOverSnd_baseChangeKernel h4 h5 hFA h08FAb h08IR hIN hZ h073B h073B2 hsrc
    (h44 hZ) hTF hTS hN f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hTl := lemma_10_9_core h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55 h0CR4 h08G8 h312 h4 h5
    h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK hps hft hFA h08FAb hIN hO
    hLE hGE hGEt hLEt hpp hZ (pullback.snd f₁ t) (pullback.snd f₂ t) hT' hY₁T hY₂T
    (isProperHom_snd hf₁) hfl₁T (isProperHom_snd hf₂) hfl₂T (h4 _ K hKq) (h08H4 _ K hKpc) h1T h2T
  have hdesc := descent_dqc h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
    h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
    h08H4 h62 h44 h92 hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h2
  exact ⟨fun h => (hbase.1.out 1 2).1 (hdesc.1 ((hTl.1.out 1 2).2 h)),
    fun h94 h => ((hbase.2.2 h94).out 1 2).1 (hdesc.2 (hTl.2.1 h))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), **fully faithful case**: in
Setup 2.20 with `t` quasi-affine and faithfully flat, for `K ∈ D_qc` pseudo-coherent and
relatively perfect over each `Y_i`, if `Φ_{L(t')^*K}` is fully faithful on `D^b_coh` then so is
`Φ_K`.  From tagged AxiomMath inputs and the premises `h312` (Proposition 3.12 (3) ⇒ (1)), `h44`
(Lemma 4.4), `h62` (Proposition 6.2) and `h92` (Lemma 9.2). -/
theorem proposition_10_11_one_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hT' : IsNoetherianSpace hZ T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : IsQuasiAffineHom t) (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hKpc : IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (h : FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K)) :
    FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) :=
  (proposition_10_11_one_core h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
      h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt hpp hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h1 h2).1 h

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp in
/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), as stated, **conditional on
Corollary 9.4** (used only for "an equivalence"); the fully faithful case is
`proposition_10_11_one_fullyFaithful`. -/
theorem proposition_10_11_one_of_corollary_9_4
    (h94 : BaseChangeAdjoints.Corollary94Statement B S hS) : Proposition1011OneStatement B S hS :=
  fun hZ _ _ _ _ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts _ hKq hKpc h1 h2 equiv h => by
    have hc := proposition_10_11_one_core h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc
      hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty
      h08IKp h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE
      hGE hGEt hLEt hpp hZ f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h1 h2
    cases equiv
    · exact hc.1 h
    · exact hc.2 h94 h

end Descent

end RelativeFM.Spaces.DescentAscent
