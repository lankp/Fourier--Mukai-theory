/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Openness.Remark27
import Spaces.Equivalences.BoundedBelow
import Spaces.BaseChangeAdjoints.Transform

/-!
# GL26 Remark 2.7 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.7** (`rem:rel_perfect_is_free`): let `f_i : Y_i ⟶ S'` be proper morphisms of Noetherian
algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K` induces an equivalence on any of
`D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.

## What is proved

`remark_2_7 : Statements.remark_2_6Statement → Statements.remark_2_7Statement`, GL26's argument:
`Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is exact and preserves coproducts (it is a left adjoint,
`BaseChangeAdjoints.transformAdj`), so by Remark 2.6 (`h26`) an equivalence on `D^-_coh`, `D^b_coh`
or `Perf` gives an equivalence on `D_qc`; the case of `D_qc` is `Openness.remark_2_7_dqc`
(Corollary 1.4 and Lemma 6.1).

## Rendering

`Φ_K` on `D(𝒪)` is `Statements.transformOver f₁ f₂ K`; its restriction to `D_qc` is
`BaseChangeAdjoints.transform` (`DescentAscent.transformDqcIso`), and "induces an equivalence on
`𝒮`" for the two is the same statement (`DescentAscent.isEquivalenceOn_iff_of_iso`).

## Assumptions

Premises: `h26` (GL26 Remark 2.6, `Equivalences.remark_2_6`), `h14` (GL26 Corollary 1.4), `h61`
(GL26 Lemma 6.1).  The remaining hypotheses are the tagged AxiomMath inputs of
`Openness.remark_2_7_dqc` and of `BaseChangeAdjoints.transformAdj`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Openness RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

set_option maxHeartbeats 400000 in
-- `Φ_K = Rp₂_* ∘ (- ⊗ K) ∘ Lp₁^*` on `D_qc`, its shift structure and its right adjoint are large
set_option synthInstance.maxHeartbeats 400000 in
-- the shift structure of `Φ_K` (as in `lemma_10_9_core`)
/-- **Remark 2.7** (`rem:rel_perfect_is_free`), from Remark 2.6 (`h26`), Corollary 1.4 (`h14`) and
Lemma 6.1 (`h61`): for `f_i : Y_i ⟶ S'` proper morphisms of Noetherian algebraic spaces and
`K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `Φ_K` induces an equivalence on `D_qc`, `D^-_coh`, `D^b_coh` or
`Perf`, then `K` is relatively perfect over each `Y_i`.  GL26's argument: `Φ_K` is an exact left
adjoint on `D_qc`, so Remark 2.6 applies and reduces to the case of `D_qc`
(`Openness.remark_2_7_dqc`). -/
theorem remark_2_7 (h26 : remark_2_6Statement (B := B) (S := S) (hS := hS))
    (h14 : Corollary14Statement B S hS) (h61 : Lemma61Statement B S hS)
    (hpush : ProperPushforwardMinusCohInput B S hS) (h06 : Tag06UQInput B S hS)
    (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h08F4 : Tag08F4Input B S hS)
    (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
    (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
    (h08IK : LP26.Tag08IKInput B S hS) (h08IKp : Properness.Tag08IKInput B S hS)
    (hPq : LP26.PerfectQcohInput B S hS) (h08HP : LP26.Tag08HPInput B S hS)
    (h08FU : LP26.Tag08FU2Input B S hS) (h073B : LP26.Tag073BInput B S hS)
    (hqcs : LP26.OpenSubspaceQuasiCompactInput B S hS) (hiso : LP26.CoherentOfIsoInput B S hS)
    (hle : TensorIsLEInput B S hS) (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
    (hN : ProperNoetherianInput B S hS) (hGEt : PerfectTensorGEInput B S hS)
    (hLEt : PerfectTensorLEInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
    (h0E55 : Duality.Tag0E55Input B S hS) (h0CR4 : Tag0CR4Input B S hS) :
    remark_2_7Statement (B := B) (S := S) (hS := hS) := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK h
  have hW := isNoetherianSpace_of_isProperHom hN hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have := Dqc_isTriangulated h06 Y₁
  have := Dqc_isTriangulated h06 Y₂
  have := Dqc_isTriangulated h06 (pullback f₁ f₂)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  have : (DminusCoh Y₂).IsClosedUnderIsomorphisms := ⟨fun e h => dminusCoh_of_iso hiso e h⟩
  have hKq : Dqc _ K := Properness.dqc_of_dminusCoh hK
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  -- `Φ_K` on `D_qc`: exact, and a left adjoint
  let F := pullQc h08F4 (pullback.fst f₁ f₂) ⋙ tensorQcRight h08F5 Kq ⋙
    pushQc h08FA (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let adj : F ⊣ _ := transformAdj h08F4 h08F5 h08FA h0E55 (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) hp₁.qc hp₁.qs hp₂ (coheratorAdj h0CR4 hZ _ hW.1 hW.2.1) Kq
  have hcop : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) F := fun I =>
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  let e := transformDqcIso h08F4 h08F5 h08FA f₁ f₂ hp₂.qc hp₂.qs Kq
  have h26' := h26 hZ hY₁ hY₂ F hcop
  have e₁ : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ↔ F.IsEquivalence :=
    (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))
  have hFe : F.IsEquivalence := by
    rcases h with h | h | h | h
    · exact e₁.1 h
    · exact (h26'.out 1 2).2 ((isEquivalenceOn_iff_of_iso e
        (fun _ h => Properness.dqc_of_dminusCoh h) (fun _ h => Properness.dqc_of_dminusCoh h)).1 h)
    · exact (h26'.out 1 3).2 ((isEquivalenceOn_iff_of_iso e dbCoh_le_dqc dbCoh_le_dqc).1 h)
    · exact (h26'.out 1 4).2
        ((isEquivalenceOn_iff_of_iso e (perf_le_dqc hPq) (perf_le_dqc hPq)).1 h)
  exact remark_2_7_dqc h14 h61 hpush h06 h09M8 hsuppT h0AEC h0AED h08F4 h08F5 h08FA h08H4 h08IK
    h08IKp hPq h08HP h08FU h073B hqcs hiso hle hpt hN hGEt hLEt hO hZ f₁ f₂ hS' hf₁ hf₂ hK
    (e₁.2 hFe)

end RelativeFM.Spaces.Equivalences
