/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Dbcoh.Reflecting
import Spaces.Dbcoh.Lemma614
import Spaces.Points.QuasiAffine
import Spaces.Conservative.NonVacuity

/-!
# GL26 Theorem 6.16: relative perfectness of a bounded pseudo-coherent kernel and base change

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`): in
Setup 2.20 (`setup:fm_cube_pullback`: `S` Noetherian, `f_i : Y_i ⟶ S` proper and flat) let
`K ∈ D^b_coh(Y₁ ×_S Y₂)`.  The following are equivalent:

1. `K` is relatively perfect over `Y₁` (resp. `Y₂`);
2. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for every quasi-affine
   morphism `t : T ⟶ S` from a Noetherian algebraic space;
3. `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k` (resp. `Y₂ ×_S Spec k`) for all
   morphisms `t : Spec k ⟶ S` from a field;
4. for each closed point `p ∈ |S|`, the same for all `t : Spec k ⟶ S` representing `p`;
5. for each closed point `p ∈ |S|`, the same for some `t : Spec k ⟶ S` representing `p`;
6. `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp. `Y₂ ×_S T`) for some faithfully flat
   morphism `t : T ⟶ S` of Noetherian algebraic spaces.

(GL26's labels: `…_affine1`, `…_affine2`, `…_affine3`, `…_affine3_closed`,
`…_affine3_closed_some`, `…_affine4`.)

## What is proved

* `thm_6_16_fst`, `thm_6_16_snd`, `thm_6_16`: the equivalence of the six conditions,
  from GL26 Proposition 6.2 (`h62 : Properness.Proposition62Statement`, proved by
  `Properness.proposition_6_2`), which enters
  only through (5) ⇒ (1) (Proposition 6.15 (3), `prop_6_15_3_fst`, `prop_6_15_3_snd`).
* **Without Proposition 6.2**: (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5) and (1) ⇔ (6)
  (`thm_6_16_fst_of_one`, `thm_6_16_snd_of_one`, `thm_6_16_fst_one_iff_six`,
  `thm_6_16_snd_one_iff_six`), from tagged AxiomMath inputs and the statements `h44` (GL26
  Lemma 4.4), proved in `SpacesVerified`.
* `isQuasiAffineHom_hom`: a morphism `Spec k ⟶ X` from a field to a quasi-separated algebraic
  space is quasi-affine (GL26 Lemma 2.19, `Points.lemma_2_19`; GL26 cites Stacks 09TF here).

## Proof, and the differences from GL26's

* (1) ⇒ (2): `isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`
  (Proposition 4.5 for the tor-independent face of the cube, `Spaces/Dbcoh/Lemma614.lean`).
  GL26 uses Lemma 6.14 with Corollary 1.4.
* (2) ⇒ (3): `Spec k` is a Noetherian algebraic space and `t` is quasi-affine, `S` being
  quasi-separated (Lemma 2.19).
* (3) ⇒ (4) ⇒ (5): clear (every point has a representative).
* (5) ⇒ (1): Proposition 6.15 (3).
* (1) ⇒ (6): `t = 𝟙_S`, which is quasi-affine, flat and surjective, and (1) ⇒ (2).  (GL26 proves
  (5) ⇒ (6) by the same choice.)
* (6) ⇒ (1): Proposition 6.15 (1).

"Faithfully flat" is "flat and surjective on points" (AxiomMath's `IsFlat`, `IsSurjective`); a
morphism from a field is a `Statements.Representative`.

## Hypotheses

Over `Y₁` only `f₁` proper and `f₂` proper and flat are used (over `Y₂` symmetrically);
`thm_6_16` is stated in Setup 2.20.  Inputs: those of `Spaces/Dbcoh/Reflecting.lean` and
`Spaces/Dbcoh/Lemma614.lean`, and `Conservative.QuasiAffineCompInput` (Stacks 03WN, for
Lemma 2.19).

## Non-vacuity

`Spaces/Dbcoh/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A morphism from a field to a quasi-separated algebraic space is quasi-affine** (GL26
Lemma 2.19, `lem:quasi_affine_diagonal`, for the affine scheme `Spec k`; Stacks 09TF in GL26's
proof of Theorem 6.16). -/
theorem isQuasiAffineHom_hom (hZ : B.Contains (⊤_ Scheme.{u}))
    (hcomp : Conservative.QuasiAffineCompInput B (⊤_ Scheme.{u}) hZ)
    {X : AlgebraicSpaces B S hS} (hX : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (x : Representative X) : IsQuasiAffineHom x.hom :=
  Points.lemma_2_19 hZ hcomp hX (x.siteObject B S hS X.1)
    (inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of x.carrier)))) x.hom

section Theorem

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  -- Proposition 6.15 (1)
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS)
  (hempty : LP26.SupportEmptyInput B S hS)
  -- (1) ⇒ (2)
  (h08FA : Tag08FAInput B S hS) (h08FAb : LP26.Tag08FABoundInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (h08IN : BaseChange.Tag08INInput B S hS)
  (h073B : LP26.Tag073BInput B S hS) (h073B2 : LP26.Tag073BTwoInput B S hS)
  (hsrc : LP26.QuasiCompactSourceInput B S hS) (h44 : Lemma44Statement B S hS hZ)
  (htor : Mates.TorIndependentOfFlatInput B S hS) (hsymm : Mates.TorIndependentSymmInput B S hS)
  (hN : ProperNoetherianInput B S hS)
  -- (2) ⇒ (3)
  (hcomp : Conservative.QuasiAffineCompInput B (⊤_ Scheme.{u}) hZ)
  (hqs : Supported.AffineQuasiSeparatedInput B S hS)
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

include h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN hcomp hqs in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat, if `K` is relatively perfect over `Y₁`, then
`L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for every quasi-affine `t : T ⟶ S'` from a
Noetherian algebraic space, and for every `t : Spec k ⟶ S'` from a field. -/
theorem thm_6_16_fst_of_one (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      IsQuasiAffineHom t →
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)
    (isQuasiAffineHom_hom hZ hcomp hS'.2.1 x)⟩

include h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN hcomp hqs in
/-- **Theorem 6.16, (1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (5), over `Y₂`**, without Proposition 6.2: as
`thm_6_16_fst_of_one`, for `f₁` proper and flat and `f₂` proper. -/
theorem thm_6_16_snd_of_one (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    (∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T → IsQuasiAffineHom t →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) ∧
      ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K) := by
  have h₂ : ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T →
      IsQuasiAffineHom t →
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
    fun _ t hT ht => isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht hK
  exact ⟨h₂, fun x => h₂ _ x.hom (isNoetherianSpace_space hqs hZ x)
    (isQuasiAffineHom_hom hZ hcomp hS'.2.1 x)⟩

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm
  hN in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₁`**
(`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), without Proposition 6.2: for
`S'` Noetherian, `f₁` proper, `f₂` proper and flat and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, `K` is relatively
perfect over `Y₁` iff `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T` for some faithfully flat
`t : T ⟶ S'` of Noetherian algebraic spaces.  "⇒": `t = 𝟙`; "⇐": Proposition 6.15 (1). -/
theorem thm_6_16_fst_one_iff_six (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverFst f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      Conservative.isSurjective_id S',
      isRelPerfOverFst_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ (𝟙 S') hS' hS' hf₁ hf₂ hfl₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      prop_6_15_1_fst h08F4 h08F5 hex hsupp hempty f₁ f₂ t ht hts hK h⟩

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm
  hN in
/-- **Theorem 6.16, (1) ⇔ (6), over `Y₂`**, without Proposition 6.2: as `thm_6_16_fst_one_iff_six`,
for `f₁` proper and flat and `f₂` proper. -/
theorem thm_6_16_snd_one_iff_six (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : Dqc _ K) :
    IsRelPerfOverSnd f₁ f₂ K ↔
      ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace hZ T ∧ IsFlatHom t ∧
        IsSurjective B S hS t.hom ∧
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) :=
  ⟨fun h => ⟨S', 𝟙 S', hS', isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      Conservative.isSurjective_id S',
      isRelPerfOverSnd_baseChangeKernel h08F4 h08F5 h08FA h08FAb h08IR h08IN hZ h073B h073B2 hsrc
        h44 htor hsymm hN f₁ f₂ (𝟙 S') hS' hS' hf₁ hfl₁ hf₂ (isQuasiAffineHom_id S') h⟩,
    fun ⟨_, t, _, ht, hts, h⟩ =>
      prop_6_15_1_snd h08F4 h08F5 hex hsupp hempty f₁ f₂ t ht hts hK h⟩

/-! ### The equivalence of the six conditions -/

variable (h312 : Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h312c : Proposition312SomeClosedStatement B S hS)
  (h62 : Proposition62Statement (B := B) (S := S) (hS := hS))
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hps : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)
  (hF : BaseChange.FlatBaseChangeInput B S hS) (hpp : LP26.PerfectPullbackInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hcomp hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₁`, from Proposition 6.2 (`h62`, proved; used only for (5) ⇒ (1); `h44`, `h312`, `h312c` are
proved in `SpacesVerified`).  Let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the
theorem for `Y₁` are equivalent (module docstring, in GL26's order).  GL26 assumes also `f₁`
flat (Setup 2.20); not used over `Y₁`. -/
theorem thm_6_16_fst (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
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
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (thm_6_16_fst_of_one hZ h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
      hcomp hqs f₁ f₂ hS' hf₁ hf₂ hfl₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hqs hZ x) (isQuasiAffineHom_hom hZ hcomp hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp => (exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := prop_6_15_3_fst h312 h312c h62 h08IK h08GK hps hft hpct h08FA h08F5 h08FAb hPq
    h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs f₁ f₂ hS' hf₁ hf₂ hfl₂ hK
  tfae_have 1 ↔ 6 :=
    thm_6_16_fst_one_iff_six hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ hS' hf₁ hf₂ hfl₂ hK.1.2
  tfae_finish

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hcomp hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), over
`Y₂`, from Proposition 6.2 (`h62`, proved; used only for (5) ⇒ (1)).  Let `S'` be a Noetherian
algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The six conditions of the theorem for `Y₂` are equivalent. -/
theorem thm_6_16_snd (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K) :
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
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (baseChangeKernel f₁ f₂ t K)] := by
  tfae_have 1 → 2 := fun h =>
    (thm_6_16_snd_of_one hZ h08F4 h08F5 h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
      hcomp hqs f₁ f₂ hS' hf₁ hfl₁ hf₂ h).1
  tfae_have 2 → 3 := fun h x =>
    h _ x.hom (isNoetherianSpace_space hqs hZ x) (isQuasiAffineHom_hom hZ hcomp hS'.2.1 x)
  tfae_have 3 → 4 := fun h _ _ x _ => h x
  tfae_have 4 → 5 := fun h p hp => (exists_represents p).imp fun x hx => ⟨hx, h p hp x hx⟩
  tfae_have 5 → 1 := prop_6_15_3_snd h312 h312c h62 h08IK h08GK hps hft hpct h08FA h08F5 h08FAb hPq
    h08IN hO hLE hGE hGEt hLEt hF hpp h08H4 hZ hN hqs f₁ f₂ hS' hf₁ hfl₁ hf₂ hK
  tfae_have 1 ↔ 6 :=
    thm_6_16_snd_one_iff_six hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B
      h073B2 hsrc h44 htor hsymm hN f₁ f₂ hS' hf₁ hfl₁ hf₂ hK.1.2
  tfae_finish

include h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44 htor hsymm hN
  hcomp hqs h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt hLEt hF hpp h08H4 in
/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`),
from Proposition 6.2 (`h62 : Properness.Proposition62Statement`, proved; used only for
(5) ⇒ (1), through Proposition 6.15 (3)).  In Setup 2.20 (`setup:fm_cube_pullback`: `S'`
Noetherian, `f_i : Y_i ⟶ S'` proper and flat) let `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  Then the following
are equivalent, for `Y₁` and (resp.) for `Y₂`:

1. `K` is relatively perfect over `Y_i`;
2. `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T` for every quasi-affine morphism
   `t : T ⟶ S'` from a Noetherian algebraic space;
3. `L(t')^*K` is relatively perfect over `Y_i ×_{S'} Spec k` for all morphisms `t : Spec k ⟶ S'`
   from a field;
4. for each closed point `p ∈ |S'|`, the same for all `t : Spec k ⟶ S'` representing `p`;
5. for each closed point `p ∈ |S'|`, the same for some `t : Spec k ⟶ S'` representing `p`;
6. `L(t')^*K` is relatively perfect over `Y_i ×_{S'} T` for some faithfully flat morphism
   `t : T ⟶ S'` of Noetherian algebraic spaces. -/
theorem thm_6_16 (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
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
  ⟨thm_6_16_fst hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44
      htor hsymm hN hcomp hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
      hLEt hF hpp h08H4 hS' hf₁ hf₂ hfl₂ hK,
    thm_6_16_snd hZ h08F4 h08F5 hex hsupp hempty h08FA h08FAb h08IR h08IN h073B h073B2 hsrc h44
      htor hsymm hN hcomp hqs f₁ f₂ h312 h312c h62 h08IK h08GK hps hft hpct hPq hO hLE hGE hGEt
      hLEt hF hpp h08H4 hS' hf₁ hfl₁ hf₂ hK⟩

end Theorem

end RelativeFM.Spaces.Dbcoh
