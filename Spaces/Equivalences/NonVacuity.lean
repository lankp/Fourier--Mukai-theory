/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Equivalences.Compact
import Spaces.Equivalences.BoundedBelow
import Spaces.Statements.NonVacuity

/-!
# Non-vacuity of the statements of `Spaces/Equivalences/` (GL26 Remark 2.6)

CLAUDE.md, verification step 5: every hypothesis-carrying notion of `Spaces/Equivalences/` is
satisfiable.

* `homBoundedBelow P`, `homologicallyFinite P` (`Intrinsic.lean`): a zero object has both
  properties (`homBoundedBelow_of_isZero`, `homologicallyFinite_of_isZero`).
* "`Φ` restricts to an equivalence `P → Q`" (`Statements.IsEquivalenceOn`), "`Φ` is an
  equivalence", "`Φ` commutes with shifts", "`Φ` preserves coproducts": the identity functor of
  `D_qc(Y)` (`Statements.isEquivalenceOn_id`; Mathlib's instances for `𝟭`).  So the hypotheses of
  `isEquivalenceOn_perf_of_isEquivalence`, `isEquivalence_of_isEquivalenceOn_perf` and
  `isEquivalenceOn_dbCoh_of_dminusCoh` hold for `Y₁ = Y₂` Noetherian and `Φ = 𝟭`
  (`nonVacuity_remark_2_6`); Noetherian algebraic spaces exist
  (`Statements.setup_hypotheses_satisfiable`).
* The premise `Dbcoh.Lemma61Statement` is GL26 Lemma 6.1 (proved,
  `Dbcoh.lemma61Statement_of_lemma_6_1`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Categorical

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

/-- A zero object is bounded below relative to every `P`. -/
theorem homBoundedBelow_of_isZero (P : ObjectProperty C) {X : C} (hX : IsZero X) :
    homBoundedBelow P X :=
  fun _ _ => ⟨0, fun _ _ g => hX.eq_of_tgt g 0⟩

/-- A zero object is homologically finite relative to every `P`. -/
theorem homologicallyFinite_of_isZero (P : ObjectProperty C) {E : C} (hE : IsZero E) :
    homologicallyFinite P E :=
  fun _ _ => ⟨0, fun t _ g => ((shiftFunctor C t).map_isZero hE).eq_of_src g 0⟩

end Categorical

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Remark 2.6**: the identity functor of `D_qc(Y)` is an equivalence and
restricts to an equivalence on `D^-_coh`, `D^b_coh` and `Perf`. -/
theorem nonVacuity_remark_2_6 (Y : AlgebraicSpaces B S hS) :
    (𝟭 (Dqc Y).FullSubcategory).IsEquivalence ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => DminusCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => DminusCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => DbCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => DbCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory => Perf Y A.obj)
        (fun A : (Dqc Y).FullSubcategory => Perf Y A.obj) (𝟭 _) :=
  ⟨inferInstance, isEquivalenceOn_id _, isEquivalenceOn_id _, isEquivalenceOn_id _⟩

end RelativeFM.Spaces.Equivalences
