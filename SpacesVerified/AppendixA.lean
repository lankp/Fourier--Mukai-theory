/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Conservative
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.LP26Inputs
import SpacesVerified.Supported

/-!
# GL26 Appendix A over algebraic spaces, unconditional: Lemmas A.2, A.3, A.7, A.8, A.9

Guisado Villalgordo–Lank (GL26), Appendix A.  The results of `Spaces/AppendixA/` use only tagged
inputs that are already proved in `SpacesVerified` (`Discharge.lean`, `LP26Inputs.lean`,
`Supported.lean`, `Detecting.lean`); here they are stated with those inputs filled in:

* **Lemma A.2** (`lem:support_for_pullback`): `lemma_A_2_unconditional`;
* **Lemma A.3** (`lem:support_for_pushforward`): `lemma_A_3_unconditional`;
* **Lemma A.7** (`lem:pullback_compact_generator`) **for every quasi-affine `f`**:
  `lemma_A_7_unconditional`, from `Spaces.AppendixA.lemma_A_7_of_conservative` and GL26
  Lemma 3.2 (`lemma_3_2_unconditional`, `SpacesVerified/Conservative.lean`);
* **Lemma A.8** (`lem:etale_nbhd_preferred_class`): `lemma_A_8_unconditional`;
* **Lemma A.9** (`lem:preferred_eq_class`): `pec_of_qcqs_unconditional`.

The triangulated-subcategory instances `(qcohDerived X).IsTriangulated` and
`(CohomologySupportedOn … T).IsTriangulated`, which the `Spaces` statements take as instance
arguments, are the local instances `isTriangulated_qcohDerived'`, `isTriangulated_support'`
(`SpacesVerified/Supported.lean`, Stacks 06UQ).  The statements are otherwise those of
`Spaces/AppendixA/`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.SpacesVerified

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard Space.smallEtaleRingedSite_hasSheafify

attribute [local instance] pointTopology

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

open RelativeFM.Spaces RelativeFM.Spaces.Supported RelativeFM.Spaces.LP26
  RelativeFM.Spaces.AppendixA

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma A.2** (`lem:support_for_pullback`), unconditional: for `f : Y ⟶ X`, `j : U ⟶ X` and
`Z = |X| ∖ |U|`, `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)` (`Spaces.AppendixA.lemma_A_2` with
Stacks 08F4, 08GF proved).  None of GL26's hypotheses on `f`, `X`, `Y`, `j` is needed. -/
theorem lemma_A_2_unconditional {Y X U : AlgebraicSpaces B S hS} (f : Y ⟶ X) (j : U ⟶ X)
    (E : D B S hS X) (hE : Spaces.Dqc X E)
    (hEZ : CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS U.1 j.hom))ᶜ E) :
    Spaces.Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2
        (pointsMap B S hS Y.1 f.hom ⁻¹' (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)
        ((pull f).obj E) :=
  lemma_A_2 (tag08F4 B S hS) (pullbackSupport B S hS) f j E hE hEZ

/-- **Lemma A.3** (`lem:support_for_pushforward`), unconditional: for `f : Y ⟶ X` with `Y`
quasi-compact quasi-separated and `X` quasi-separated, `j : U ⟶ X` an open immersion and
`Z = |X| ∖ |U|`, `Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)` (`Spaces.AppendixA.lemma_A_3` with its
inputs proved). -/
theorem lemma_A_3_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X U : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (f : Y ⟶ X) (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (E : D B S hS Y) (hE : Spaces.Dqc Y E)
    (hEZ : CohomologySupportedOn B S hS Y.1 Y.2
      (pointsMap B S hS Y.1 f.hom ⁻¹' (Set.range (pointsMap B S hS U.1 j.hom))ᶜ) E) :
    Spaces.Dqc X ((push f).obj E) ∧
      CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS U.1 j.hom))ᶜ
        ((push f).obj E) :=
  lemma_A_3 (tag08FA B S hS) (tag0AFJ B S hS) (tag073B B S hS) (tag073BTwo B S hS) hZ hYqc hYqs
    hXqs f j hj E hE hEZ

/-- **Lemma A.7** (`lem:pullback_compact_generator`), unconditional, **for every quasi-affine
`f`**: for `f : Y ⟶ X` quasi-affine between quasi-compact quasi-separated algebraic spaces and
`W ⊆ |X|` closed with quasi-compact complement, if `G` is a compact generator of `D_{qc,W}(X)`
then `Lf^*G` is a compact generator of `D_{qc,f⁻¹(W)}(Y)`.
(`Spaces.AppendixA.lemma_A_7_of_conservative`, with conservativity of `Rf_*` on `D_qc(Y)` from
GL26 Lemma 3.2, `lemma_3_2_unconditional`.) -/
theorem lemma_A_7_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ (tag08F4 B S hS) (pullbackSupport B S hS) f W).obj G) ∧
      IsPaperGenerator ((pullZ (tag08F4 B S hS) (pullbackSupport B S hS) f W).obj G) :=
  lemma_A_7_of_conservative (tag08FA B S hS) (tag08F4 B S hS) (tag0AFJ B S hS)
    (pullbackSupport B S hS) (tag073B B S hS) (tag073BTwo B S hS) (perfectPullback B S hS)
    (compactComplPreimage B S hS) (tag0AED B S hS) hZ hYqc hYqs hXqc hXqs f
    (fun E hE h => lemma_3_2_unconditional hZ f hf hYqc hYqs hXqs E hE h) W hW hWc G hGc hGg

/-- **Lemma A.8** (`lem:etale_nbhd_preferred_class`), unconditional: for an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces, if `U` and `Y` satisfy
P.E.C. then so does `X` (`Spaces.AppendixA.pec_of_isElementaryDistinguishedSquare`, the proof of GL26, with its inputs
proved). -/
theorem lemma_A_8_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V)
    (hU : PEC (edsOpenSpace hsq)) (hV : PEC (edsEtaleSpace hsq)) : PEC X :=
  pec_of_isElementaryDistinguishedSquare (tag08FA B S hS) (tag08F4 B S hS) (tag0AFJ B S hS) (pullbackSupport B S hS)
    (pullbackDisjoint B S hS) (etaleRestrictionSupport B S hS) (openImmersionCounit B S hS)
    (perfectPullback B S hS) (tag08F3 B S hS) (supportedDirectSums B S hS) (tag0AEC B S hS)
    (tag0AED B S hS) tag079Q tag0A8G rightAdjointCoproducts (quasiCompactSource B S hS)
    (compactComplPreimage B S hS) (tag08GGUnit B S hS) (tag08GGCounit B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) (tag08FABound B S hS) (tag08FB B S hS) (flatBaseChange B S hS)
    (supportEmpty B S hS) (tag0GFD B S hS) (perfectBoundedAboveSupported B S hS)
    (openSubspaceQuasiCompact B S hS) hZ hsq hXqc hXqs hUqc hUqs hVqc hVqs hU hV

/-- **Lemma A.9** (`lem:preferred_eq_class`), unconditional: any quasi-compact quasi-separated
algebraic space satisfies P.E.C. (`Spaces.AppendixA.pec_of_qcqs`, the proof of GL26 by the
induction principle Stacks 09IT, with its inputs proved). -/
theorem pec_of_qcqs_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : PEC X :=
  pec_of_qcqs (tag08FA B S hS) (tag08F4 B S hS) (tag0AFJ B S hS) (pullbackSupport B S hS)
    (pullbackDisjoint B S hS) (etaleRestrictionSupport B S hS) (openImmersionCounit B S hS)
    (perfectPullback B S hS) (tag08F3 B S hS) (supportedDirectSums B S hS) (tag0AEC B S hS)
    (tag0AED B S hS) tag079Q tag0A8G rightAdjointCoproducts (quasiCompactSource B S hS)
    (compactComplPreimage B S hS) (tag08GGUnit B S hS) (tag08GGCounit B S hS) (tag073B B S hS)
    (tag073BTwo B S hS) (tag08FABound B S hS) (tag08FB B S hS) (flatBaseChange B S hS)
    (supportEmpty B S hS) (tag0GFD B S hS) (perfectBoundedAboveSupported B S hS)
    (openSubspaceQuasiCompact B S hS) (edsOfComplSubset B S hS) (tag09IT B S hS)
    (rangeOpenSubspace B S hS) (unitLocusList B S hS) (koszulRestrict B S hS) (vanishesWhereUnit B S hS)
    (koszulCompact B S hS) (koszulQcoh B S hS) (koszulDetection B S hS)
    (perfectQcohSupported B S hS) hZ X hXqc hXqs

end RelativeFM.SpacesVerified
