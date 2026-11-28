/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.Conservative
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.FlatSurjectiveMonomorphism
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectEtaleLocalSliceRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.FpqcDescent
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherentCohomologyUnconditional

/-!
# Locality of perfectness over algebraic spaces, unconditional: GL26 Lemmas 3.5, 3.7, 3.8

Guisado Villalgordo–Lank (GL26), §3.  The five tagged inputs of
`Spaces/PerfectLocality/Inputs.lean` are proved here by the AxiomMath/Stacks declarations they name
(commit `f56a316`):

| input | Stacks | proved by (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `PerfectEtaleCoveringInput` | 08G5, 04LX | `isPerfect_of_isEtaleCovering` |
| `PseudoCoherentPullbackInput` | 08H4 | `isPseudoCoherent_smallEtaleDerivedModulePullback` |
| `Tag0DL1Input` | 0DL1 | `isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering` |
| `FpqcOfFlatSurjectiveInput` | 03MQ | `isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective` |
| `Tag08JLInput` | 08JL | `derivedCategoryB_of_isPseudoCoherent_unconditional` |

`Tag0DL1Input` and `FpqcOfFlatSurjectiveInput` state AxiomMath's theorems with the index universe
set to `0`; the discharges are AxiomMath's theorems at that universe.

Then **Lemma 3.5** (`lem:perfect_etale_local`), **Lemma 3.7** (`lem:pseudocoherent_fpqc_local`,
pseudo-coherence) and **Lemma 3.8** (`lem:fibre_bounded_representative`) with every input proved;
the statements are those of `Spaces/PerfectLocality/`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.PerfectLocality ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `Spaces/PerfectLocality/Inputs.lean` -/

/-- **Stacks 08G5, 04LX**, proved: perfectness is étale local. -/
theorem perfectEtaleCovering : PerfectLocality.PerfectEtaleCoveringInput B S hS := by
  intro I X Yi f hcov E hE
  exact AlgebraicGeometry.Space.isPerfect_of_isEtaleCovering B S hS Yi f hcov E hE

/-- **Stacks 08H4** for spaces, proved: derived pullback preserves pseudo-coherence. -/
theorem pseudoCoherentPullback : PerfectLocality.PseudoCoherentPullbackInput B S hS := by
  intro X Y f E hE
  exact AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E hE

/-- **Stacks 0DL1**, proved: pseudo-coherence descends along fpqc coverings. -/
theorem tag0DL1 : PerfectLocality.Tag0DL1Input B S hS := by
  intro I X Xi f hf E hE m
  exact AlgebraicGeometry.Space.isPseudoCoherentFrom_iff_forall_derivedPullback_of_isFpqcCovering
    B S hS f hf E hE m

/-- **Stacks 03MQ**, proved: a quasi-compact flat surjection is an fpqc covering. -/
theorem fpqcOfFlatSurjective : PerfectLocality.FpqcOfFlatSurjectiveInput B S hS := by
  intro X Y f I _ hqc hflat hsurj
  exact AlgebraicGeometry.Space.isFpqcCovering_of_isQuasiCompact_of_isFlat_of_isSurjective B S hS f
    hqc hflat hsurj

/-- **Stacks 08JL**, proved: a pseudo-coherent object has quasi-coherent cohomology. -/
theorem tag08JL : PerfectLocality.Tag08JLInput B S hS := by
  intro F hF E hE
  exact AlgebraicGeometry.Space.derivedCategoryB_of_isPseudoCoherent_unconditional B S hS F hF E hE

variable {B S hS}

/-! ### Lemma 3.5 -/

/-- **Lemma 3.5** (`lem:perfect_etale_local`), unconditional: for `X` quasi-compact
quasi-separated, `E` is perfect iff `Ls^*E` is perfect for some étale presentation `s : U ⟶ X`
(`Spaces.PerfectLocality.lemma_3_5` with 08G5 and 08H6 proved). -/
theorem lemma_3_5_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : D B S hS X) :
    Spaces.Perf X E ↔ ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s ∧ Spaces.Perf U ((pull s).obj E) :=
  PerfectLocality.lemma_3_5 (perfectEtaleCovering B S hS) (perfectPullback B S hS) hZ
    (tag073B B S hS) (tag073BTwo B S hS) hXqc hXqs E

/-- **Lemma 3.5** (`lem:perfect_etale_local`), the "every presentation" form, unconditional. -/
theorem lemma_3_5_forall_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : D B S hS X) :
    Spaces.Perf X E ↔ ∀ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
      IsEtalePresentation s → Spaces.Perf U ((pull s).obj E) :=
  PerfectLocality.lemma_3_5_forall (perfectEtaleCovering B S hS) (perfectPullback B S hS) hZ
    (tag073B B S hS) (tag073BTwo B S hS) hXqc hXqs E

/-! ### Lemma 3.7 -/

/-- **Lemma 3.7** (`lem:pseudocoherent_fpqc_local`), pseudo-coherence, unconditional: for
`f : Y ⟶ X` a flat surjective morphism of Noetherian algebraic spaces and `E ∈ D_qc(X)`, `E` is
pseudo-coherent iff `Lf^*E` is (`Spaces.PerfectLocality.lemma_3_7` with 0DL1, 03MQ, 08FU, 08H4 and
073B proved). -/
theorem lemma_3_7_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Spaces.Dqc X E) :
    IsPseudoCoherent X E ↔ IsPseudoCoherent Y ((pull f).obj E) :=
  PerfectLocality.lemma_3_7 (tag0DL1 B S hS) (fpqcOfFlatSurjective B S hS) (tag08FU2 B S hS)
    (pseudoCoherentPullback B S hS) (tag073B B S hS) hZ hX hY f hf hs E hE

/-! ### Lemma 3.8 -/

/-- **Lemma 3.8** (`lem:fibre_bounded_representative`), unconditional: for `E` pseudo-coherent and
a point `p`, `Li^*E ∈ D^b_coh` for some representative `i` of `p` iff for every representative
(`Spaces.PerfectLocality.lemma_3_8` with its inputs proved). -/
theorem lemma_3_8_unconditional {X : AlgebraicSpaces B S hS} (p : Pts X) (E : D B S hS X)
    (hE : IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) :=
  PerfectLocality.lemma_3_8 (flatPullbackExact B S hS) (flatPullbackSupport B S hS)
    (supportEmpty B S hS) (flatOfSmooth B S hS) (tag08F4 B S hS) (pseudoCoherentPullback B S hS)
    (tag08JL B S hS) p E hE

/-! ### Non-vacuity -/

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.5**, unconditional (`Spaces.PerfectLocality.nonVacuity_lemma_3_5`). -/
theorem nonVacuity_lemma_3_5_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 ∧
      (∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ baseSpace B S hS), IsEtalePresentation s) ∧
      Spaces.Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) :=
  PerfectLocality.nonVacuity_lemma_3_5 B S hS (affineQuasiSeparated B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) hZ

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.7**, unconditional (`Spaces.PerfectLocality.nonVacuity_lemma_3_7`). -/
theorem nonVacuity_lemma_3_7_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsFlatHom (𝟙 (baseSpace B S hS)) ∧
      IsSurjective B S hS (𝟙 (baseSpace B S hS) : baseSpace B S hS ⟶ _).hom ∧
      Spaces.Dqc (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      IsPseudoCoherent (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) ∧
      Spaces.Perf (baseSpace B S hS) (0 : D B S hS (baseSpace B S hS)) :=
  PerfectLocality.nonVacuity_lemma_3_7 B S hS (affineQuasiSeparated B S hS) (flatOfSmooth B S hS) hZ

end RelativeFM.SpacesVerified
