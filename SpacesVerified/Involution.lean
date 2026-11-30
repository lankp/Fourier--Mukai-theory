/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.ReflexiveLocus
import SpacesVerified.QuasiPerfect
import SpacesVerified.Properness

/-!
# GL26 Lemma 8.5 (`lem:involution_for_f_perfect`), with Lemma 5.15 the only premise

Guisado Villalgordo–Lank (GL26), §8, **Lemma 8.5**: for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E` an `f`-perfect pseudo-coherent complex on `Y`, the canonical
morphism `E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism; in fact `E` is derived
`f^!𝒪_X`-reflexive.

`lemma_8_5_of_lemma_5_15` is `Spaces.Reflexive.lemma_8_5` with every tagged input proved and two of
its three premises discharged:

* **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): `gl26_lemma_5_7_unconditional`;
* **Lemma 5.3, claim (3)** (`lem:quasi-perfect_bounded`): `lemma_5_3_pseudoCoherent_unconditional`.

The remaining premise is the statement of **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`,
`Reflexive.Lemma515Statement`: `f^!` preserves `D^+_coh`), which is not yet proved.  The
statement is otherwise that of `Spaces.Reflexive.lemma_8_5`, with its deviations from GL26
(module docstring of `Spaces/Reflexive/Involution.lean`): `f` is separated of finite presentation,
as `f^!` requires, and flatness is not assumed.

Non-vacuity: `lemma_8_5_hypotheses_satisfiable_unconditional` (`f = 𝟙` of the base space over an
affine locally Noetherian `S`, `E = 0`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Reflexive

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`), given **Lemma 5.15**
(`lem:upper_shriek_coherent_cohomology`), with every other input proved: let `f : Y ⟶ X` be a
proper morphism of Noetherian algebraic spaces, separated of finite presentation (GL26: proper
flat; flatness is not needed), and `f = p ∘ j` a Nagata compactification defining `f^!`.  If `E`
is an `f`-perfect pseudo-coherent complex on `Y`, then the canonical morphism
`E ⟶ R𝓗om(R𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism; in fact `E` is derived
`f^!𝒪_X`-reflexive.  (`Spaces.Reflexive.lemma_8_5` with Lemma 5.7
(`gl26_lemma_5_7_unconditional`), Lemma 5.3 (3) (`lemma_5_3_pseudoCoherent_unconditional`) and
all tagged inputs proved.) -/
theorem lemma_8_5_of_lemma_5_15 (hZ : B.Contains (⊤_ Scheme.{u}))
    (h515 : Lemma515Statement hZ (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
      (quasiCompactSource B S hS))
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom hZ f)
    (hfp : IsProperHom f) (c : Compactification f) {E : D B S hS Y}
    (hrp : IsRelativelyPerfect f E) (hpc : IsPseudoCoherent Y E) :
    IsIso (reflexMap E ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
        (quasiCompactSource B S hS) c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (QuasiPerfectRest.structureQcObj X)).obj) ∧
      IsDerivedReflexive E ((upperShriek (tag08FA B S hS) (tag08F4 B S hS) (tag0E55 B S hS)
        (quasiCompactSource B S hS) c hf.noetherian_target.1
        hf.noetherian_target.2.1).obj (QuasiPerfectRest.structureQcObj X)).obj :=
  Reflexive.lemma_8_5 (hcoi := coherentOfIso B S hS) (hcoz := coherentOfIsZero B S hS) hZ
    (h08FA := tag08FA B S hS) (h08F4 := tag08F4 B S hS) (h0E55 := tag0E55 B S hS)
    (hqcs := quasiCompactSource B S hS) (h08F5 := tag08F5 B S hS)
    (hO := structureSheafQcoh B S hS) (h0A8A := tag0A8A B S hS) (h0CR4 := tag0CR4 B S hS)
    (h08FAb := tag08FABound B S hS) (htr := qcohTruncLE B S hS) (hPq := perfectQcoh B S hS)
    (h09M8 := tag09M8 B S hS) (h09MB := tag09MB B S hS) (hbd := perfectBoundedAbove B S hS)
    (h0GFH := tag0GFH B S hS) (h0GFI := tag0GFIQuasiPerfect B S hS) (h04NX := tag04NX B S hS)
    (h073B := tag073B B S hS) (hcounit := openImmersionCounit B S hS)
    (hres := etaleRestrictionSupport B S hS) (hsuppT := supportTriangulated B S hS)
    (hEDS := edsOfComplSubset B S hS) (h08GGu := tag08GGUnit B S hS)
    (hdisj := pullbackDisjoint B S hS) (h0AFJ := tag0AFJ B S hS) (h08IN := tag08IN B S hS)
    (hassoc := pullTensorAssoc B S hS) (hbraid := pullTensorBraiding B S hS)
    (hT := tensorHomDiagonalPerfect B S hS) (h06 := tag06UQ B S hS) (h0AEC := tag0AEC B S hS)
    (h0AED := tag0AED B S hS) (h0GFD := tag0GFD B S hS)
    (h57 := gl26_lemma_5_7_unconditional)
    (h53 := fun f hf hXqc _ hE hpc hY hω =>
      lemma_5_3_pseudoCoherent_unconditional f hf hXqc hE hpc hY hω)
    (h515 := h515) hf hfp c hrp hpc

open ZeroObject in
variable (B S hS) in
/-- **Non-vacuity of Lemma 8.5**, unconditional: over an affine, locally Noetherian base scheme
`S`, `f = 𝟙` of the base space is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a Nagata
compactification, and `E = 0` is `f`-perfect and pseudo-coherent
(`Spaces.Reflexive.lemma_8_5_hypotheses_satisfiable` with its inputs proved). -/
theorem lemma_8_5_hypotheses_satisfiable_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      Nonempty (Compactification (𝟙 (baseSpace B S hS))) ∧
      Spaces.IsRelativelyPerfect (𝟙 (baseSpace B S hS)) 0 ∧
        IsPseudoCoherent (baseSpace B S hS) 0 :=
  Reflexive.lemma_8_5_hypotheses_satisfiable B S hS (tag06LT B S hS)
    (isQuasiCompactOfIsIso B S hS) (universallyClosedOfIsIso B S hS)
    (affineQuasiSeparated B S hS) hZ

end RelativeFM.SpacesVerified
