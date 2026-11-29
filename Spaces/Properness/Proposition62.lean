/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Properness.Lemma57

/-!
# GL26 Proposition 6.2 (`prop:stacky_all_coincide`) over algebraic spaces: what is proved

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`), **Proposition 6.2**
(`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces
and `E ∈ D^-_coh(Y)`.  Then `E` is `f`-perfect iff it is `f`-quasi-perfect, and in that case `E`
has bounded cohomology.

## What is proved

* `proposition_6_2_mp_of_proposition_3_12`: **`f`-perfect ⇒ `f`-quasi-perfect, and then `E` is
  bounded** (`E ∈ D^b_coh(Y)`), from Proposition 3.12, (3) ⇒ (1) (`Proposition312_3_1Statement`)
  through Lemma 5.7, exactly as GL26 argues: `E ∈ D^-_coh(Y)` is pseudo-coherent (Stacks 08IK),
  and an `f`-perfect object lies in `D^b_qc(Y)` (Remark 4.2 (1)).
* `isPseudoCoherent_of_dminusCoh`, `dqc_of_dminusCoh`: on a Noetherian space, `D^-_coh ⊆ D_qc` and
  every object of `D^-_coh` is pseudo-coherent (Stacks 08IK).
* `Proposition62Statement`: the paper's statement, as a `Prop`.

## What is not proved here (open, recorded in `results/COVERAGE.md`)

**The converse, `f`-quasi-perfect ⇒ `f`-perfect.**  GL26's proof base-changes along an affine
étale chart `s : U ⟶ X` and uses, on `Y ×_X U ⟶ U`: GL26 Lemma A.7
(`lem:pullback_compact_generator`; `L(s')^* Perf(Y)` generates `D_qc(Y ×_X U)`), Theorem 5.18
(`thm:adjoint_dqc_for_f-quasi-perfect`; the right adjoint of `E ⊗^L Lf^*(-)`), Lemma 5.10
(`lem:Ballard_relative_perf_implies_dual_is_such`), Lemma 2.22 (`f^! ≅ f^×` for proper `f`) and
Lemma 6.1.  Lemmas A.7, 5.10 and Theorem 5.18 are not yet formalized over spaces (COVERAGE), so
the converse is not attempted here.  Hence "in such a case" (boundedness) is proved only for the
`f`-perfect side, which is the case GL26's proof treats ("the last claim follows from the fact `E`
is pseudocoherent and `f`-perfect").

## Differences from GL26

* Conditional on Proposition 3.12, (3) ⇒ (1) (as Lemma 5.7 is), otherwise tagged inputs only.
* `E ∈ D^-_coh(Y)` is `DminusCoh Y E` (bounded above, all cohomology sheaves quasi-coherent and
  coherent); "bounded cohomology" is `DbCoh Y E` (`D^b_qc` and pseudo-coherent), which on a
  Noetherian space is `D^b_coh` (Stacks 08IK, `derivedCategoryBBounded_isCoherent_iff`).

## Assumptions

Those of `lemma_5_7_of_proposition_3_12` (`Spaces/Properness/Lemma57.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
open RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^-_coh(Y) ⊆ D_qc(Y)`: coherent modules are quasi-coherent. -/
theorem dqc_of_dminusCoh {Y : AlgebraicSpaces B S hS} {E : D B S hS Y} (hE : DminusCoh Y E) :
    Dqc Y E := fun i => (hE.2 i).1

/-- **Stacks 08IK**: on a Noetherian algebraic space every object of `D^-_coh` is
pseudo-coherent. -/
theorem isPseudoCoherent_of_dminusCoh (h08IK : Tag08IKInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace hZ Y)
    {E : D B S hS Y} (hE : DminusCoh Y E) : IsPseudoCoherent Y E :=
  (h08IK hZ Y hY ⟨E, dqc_of_dminusCoh hE⟩).2
    ⟨hE.1, fun i =>
      { toIsQuasicoherentOnSite := (hE.2 i).1, toIsCoherentOnSite := (hE.2 i).2 }⟩

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), the paper's statement: for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and `E ∈ D^-_coh(Y)`, `E` is `f`-perfect iff
it is `f`-quasi-perfect, and then `E` has bounded cohomology (`E ∈ D^b_coh(Y)`).  **Not proved**
(the converse is open; module docstring); `proposition_6_2_mp_of_proposition_3_12` is the
forward implication with the boundedness. -/
def Proposition62Statement : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X),
    IsNoetherianSpace hZ X → IsNoetherianSpace hZ Y → IsProperHom f →
    ∀ E : D B S hS Y, DminusCoh Y E →
      (IsRelativelyPerfect f E ↔ IsQuasiPerfect f E) ∧
        (IsRelativelyPerfect f E → DbCoh Y E)

variable (h312 : Proposition312_3_1Statement (B := B) (S := S) (hS := hS))
  (h08IK : Tag08IKInput B S hS) (h08GK : Tag08GKInput B S hS)
  (hsupp : ProperFiniteTypeSupportInput B S hS) (hft : CoherentFiniteTypeInput B S hS)
  (hpct : PerfectTensorPseudoCoherentInput B S hS)
  (h08FA : Tag08FAInput B S hS) (h08F5 : Tag08F5Input B S hS)
  (h08FAb : LP26.Tag08FABoundInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS) (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : AffinePushforwardLEInput B S hS) (hGE : PushforwardGEInput B S hS)
  (hGEt : PerfectTensorGEInput B S hS) (hLEt : PerfectTensorLEInput B S hS)

include h312 h08IK h08GK hsupp hft hpct h08FA h08F5 h08FAb hPq h08IN hO hLE hGE hGEt hLEt in
/-- **Proposition 6.2** (`prop:stacky_all_coincide`), **forward implication and boundedness**,
from Proposition 3.12, (3) ⇒ (1): for a proper morphism `f : Y ⟶ X` of Noetherian algebraic
spaces and an `f`-perfect `E ∈ D^-_coh(Y)`, `E` is `f`-quasi-perfect and has bounded cohomology
(`E ∈ D^b_coh(Y)`).  GL26's argument: `E` is pseudo-coherent (Stacks 08IK) and Lemma 5.7 applies;
an `f`-perfect object is bounded (Remark 4.2 (1)).  The converse is open (module docstring). -/
theorem proposition_6_2_mp_of_proposition_3_12 (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y} (hE : DminusCoh Y E)
    (hrp : IsRelativelyPerfect f E) : IsQuasiPerfect f E ∧ DbCoh Y E := by
  have hpc := isPseudoCoherent_of_dminusCoh h08IK hZ hY hE
  exact ⟨lemma_5_7_of_proposition_3_12 h312 h08IK h08GK hsupp hft hpct h08FA h08F5 h08FAb hPq
      h08IN hO hLE hGE hGEt hLEt hZ f hX hY hf hpc hrp,
    remark_4_2_1 hO f hrp, hpc⟩

end RelativeFM.Spaces.Properness
