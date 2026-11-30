/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.DescentAscent.Proposition1011Two
import Spaces.Statements.NonVacuity
import Spaces.Conservative.NonVacuity

/-!
# GL26 Theorem 10.13 and Theorem 1.6

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Theorem 10.13** (`thm:descent_ascent`), and its introductory form **Theorem 1.6**
(`introthm:descent_ascent`).

## What is proved

* `theorem_10_13_one_iff_two_fullyFaithful`, `theorem_10_13_one_iff_two_of_corollary_9_4`: items
  (1) ⇔ (2) (`thm:descent_ascent1`, `thm:descent_ascent2`).  (1) ⇒ (2) is Proposition 10.12, as in
  GL26; (2) ⇒ (1) is Proposition 10.11 (1) at `t = 𝟙 S'` (quasi-affine, flat and surjective).
* **`theorem_10_13_of`: Theorem 10.13**, as stated (`Statements.theorem_10_13Statement`), and
  **`theorem_1_6_of`: Theorem 1.6** (`Statements.theorem_1_6Statement`), for "fully faithful" and
  "an equivalence":
  * (1) ⇔ (2) as above;
  * (2) ⇒ (3): a representative `Spec k ⟶ S'` is quasi-affine (Stacks 09TF,
    `Points.Representative.isQuasiAffineHom_hom`) and `Spec k` is Noetherian;
  * (3) ⇒ (1): Proposition 10.11 (2) (`proposition_10_11_two_of`);
  * (3) ⇒ (4): every closed point has a representative of finite type (`hfin`);
  * (4) ⇒ (3): Lemma 12.2 (`h122`, independence of the representative, on `D_qc`) with Lemma 10.9
    over `Spec k` (`lemma_10_9_representative`) on both fibres.  GL26 argues directly with
    Proposition 10.12 and Proposition 10.11 (1) over `Spec k`, which is the proof of Lemma 12.2.

## What is used

Tagged AxiomMath inputs; the premises `h312`, `h44`, `h62`, `h29`, `h32` (proved in
`SpacesVerified`), `h92` (Lemma 9.2), `h94` (Corollary 9.4), `h122` (Lemma 12.2) and `hfin`
(`Points.ClosedPointFiniteTypeStatement`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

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
  (h32 : Conservative.Lemma32Statement B S hS) (hfl : IsFlatIdInput B S hS)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS) (h08FV1 : Tag08FVOneInput B S hS)
  (h29 : Points.lemma_2_9Statement B S hS) (hfin : Points.ClosedPointFiniteTypeStatement B S hS)
  (h122 : lemma_12_2Statement B S hS)
  (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl in
/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2), fully faithful case**: in Setup 2.20,
for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, `Φ_K` is
fully faithful on `D^b_coh` iff `Φ_{L(t')^*K}` is, for every quasi-affine `t : T ⟶ S'` from a
Noetherian `T`.  (1) ⇒ (2): Proposition 10.12; (2) ⇒ (1): Proposition 10.11 (1) at `t = 𝟙 S'`. -/
theorem theorem_10_13_one_iff_two_fullyFaithful (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FullyFaithfulOn (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  ⟨fun h _ t hT ht => proposition_10_12_fullyFaithful h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55
      h0CR4 h08G8 h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK
      hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 hZ f₁
      f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq hKpc h1 h2 h,
    fun h => proposition_10_11_one_fullyFaithful h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55
      h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex
      hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps
      hft hO hLE hGE hGEt hLEt hpp hZ f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ hfl₂
      (isQuasiAffineHom_id S') (isFlatHom_id B S hS hfl S') (Conservative.isSurjective_id S') hKq
      hKpc h1 h2 (h S' (𝟙 S') hS' (isQuasiAffineHom_id S'))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl in
/-- **Theorem 10.13** (`thm:descent_ascent`), **(1) ⇔ (2)**, for "fully faithful"
(`equiv = false`) and "an equivalence" (`equiv = true`), **conditional on Corollary 9.4**
(`h94`, used only for equivalences): the first two entries of the list of
`Statements.theorem_10_13Statement` are equivalent. -/
theorem theorem_10_13_one_iff_two_of_corollary_9_4
    (h94 : BaseChangeAdjoints.Corollary94Statement B S hS) (hS' : IsNoetherianSpace hZ S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ↔
      ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
        IsQuasiAffineHom t → FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) :=
  ⟨fun h _ t hT ht => proposition_10_12_of_corollary_9_4 h06 h08F3 h09M8 hsuppT h0AEC h0AED h0E55
      h0CR4 h08G8 h312 h4 h5 h08H4 h08IK h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN h08GK
      hps hft hFA h08FAb hIN hO hLE hGE hGEt hLEt hpp hF hA h08IR hTF hTS h073B2 hsrc h32 h44 h94 hZ
      f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht K hKq hKpc h1 h2 equiv h,
    fun h => proposition_10_11_one_of_corollary_9_4 h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55
      h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex
      hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps
      hft hO hLE hGE hGEt hLEt hpp h94 hZ f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ hfl₂
      (isQuasiAffineHom_id S') (isFlatHom_id B S hS hfl S') (Conservative.isSurjective_id S') K hKq
      hKpc h1 h2 equiv (h S' (𝟙 S') hS' (isQuasiAffineHom_id S'))⟩

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hqs h08FV1 h29
  hfin h122 in
/-- **Theorem 10.13** (`thm:descent_ascent`), as stated (`Statements.theorem_10_13Statement`),
for "fully faithful" and "an equivalence", conditional on Corollary 9.4 (`h94`), Lemma 12.2
(`h122`) and `hfin` (module docstring). -/
theorem theorem_10_13_of (h94 : BaseChangeAdjoints.Corollary94Statement B S hS) :
    theorem_10_13Statement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 equiv => by
    have hL := fun x : Representative _ => lemma_10_9_representative h06 h08F3 h09M8 hsuppT h0AEC
      h0AED hPq h0E55 h0CR4 h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb h08IR hTF hTS h08IKp h08H4 h44
      h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp hqs hZ
      f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2 x
    have hfibre : ∀ x : Representative _,
        FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ x.hom K) ↔
          FFOrEquivOn equiv (Dqc _) (Dqc _) (fibreTransform f₁ f₂ x.hom K) := fun x => by
      cases equiv
      · exact ((hL x).1.out 1 2).symm
      · exact (((hL x).2.2 h94).out 1 2).symm
    tfae_have 1 ↔ 2 := theorem_10_13_one_iff_two_of_corollary_9_4 h06 h08F3 h09M8 hsuppT h0AEC
      h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA
      h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso
      hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hZ f₁ f₂ h94 hS' hf₁ hfl₁ hf₂ hfl₂ hKq
      hKpc h1 h2 equiv
    tfae_have 2 → 3 := fun h x _ _ => h x.space x.hom (isNoetherianSpace_space hqs hZ x)
      (Points.Representative.isQuasiAffineHom_hom hS'.2.1 x)
    tfae_have 3 → 1 := proposition_10_11_two_of h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4
      hassoc hbraid hT h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp
      hempty h08IKp h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft
      hO hLE hGE hGEt hLEt hpp hqs h08FV1 h29 hfin h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1
      h2 equiv
    tfae_have 3 → 4 := fun h p hp => by
      obtain ⟨x, hx, hxft⟩ := hfin hZ hS' p hp
      exact ⟨x, hx, h x (by rw [hx]; exact hp) hxft⟩
    tfae_have 4 → 3 := fun h x hx _ => by
      obtain ⟨y, hy, hyf⟩ := h x.point hx
      exact (hfibre x).2 ((h122 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hKq hKpc h1 h2 equiv y x hy).1
        ((hfibre y).1 hyf))
    tfae_finish

include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT h0A8A h4 h5 hFA hIN hN
  h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp h08H4 h62 h44 h92 h08G8 h312
  h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt hLEt hpp h32 hfl hqs h08FV1 h29
  hfin h122 in
/-- **Theorem 1.6** (`introthm:descent_ascent`), as stated (`Statements.theorem_1_6Statement`):
Theorem 10.13 without its item (2), for `K ∈ D^b_coh` (`theorem_10_13_of`). -/
theorem theorem_1_6_of (h94 : BaseChangeAdjoints.Corollary94Statement B S hS) :
    theorem_1_6Statement B S hS :=
  fun hZ _ _ _ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK h1 h2 equiv => by
    have h := theorem_10_13_of h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq h0E55 h0CR4 hassoc hbraid hT
      h0A8A h4 h5 hFA hIN hN h073B h073B2 hsrc h08FAb hF hA h08IR hTF hTS hex hsupp hempty h08IKp
      h08H4 h62 h44 h92 h08G8 h312 h08IK h08HP h08FU hqcs hiso hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt hpp h32 hfl hqs h08FV1 h29 hfin h122 h94 hZ f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK.1.2 hK.2 h1
      h2 equiv
    tfae_have 1 ↔ 2 := h.out 1 3
    tfae_have 1 ↔ 3 := h.out 1 4
    tfae_finish

end RelativeFM.Spaces.DescentAscent
