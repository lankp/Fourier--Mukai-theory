/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.UpperTimes
import Spaces.InternalHom.Pullback
import Spaces.BoxGeneration.Lemma54
import Spaces.QuasiPerfectRest.StructureQc

/-!
# GL26 Lemma 9.2 (`lem:base_change_relative_dualizing_complex`): base change for relative duals

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`), **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`):
for a fibered square of Noetherian algebraic spaces `g' : X' ⟶ X`, `f' : X' ⟶ S'`, `f : X ⟶ S`,
`g : S' ⟶ S` with `f` proper and flat, `g` quasi-affine and `E ∈ D^b_coh(X)` `f`-perfect, the
canonical morphism

`θ_E : L(g')^* 𝐑𝓗om(E, f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, L(g')^* f^!𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^!𝒪_{S'})`

(the pullback–Hom morphism of Stacks 08JF, then `𝐑𝓗om(1, β_{f,g}(𝒪_S))`) is an isomorphism.
(In this file the spaces are named as in `UpperTimes.lean`: `f : Y ⟶ X`, `g : X' ⟶ X`.)

## What is proved

* `relativeDualBaseChange … E`, **the morphism `θ_E`**, for a fibered square of quasi-compact
  quasi-separated spaces with invertible `θ_□`, coherators of `Y`, `Y'` (GL26 Lemma 2.11:
  `𝐑𝓗om = qcHom`) and any `E ∈ D_qc(Y)`: GL26's composite, with `f^× ≅ f^!` (Lemma 2.22), the
  first morphism `InternalHom.qcHomPullbackMap` (GL26 Lemma 2.16) and the second
  `𝐑𝓗om(1, -)` of `betaStructure`, i.e. of `β_{f,g}(𝒪_S)` (`upperTimesBeta`) followed by
  `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`.
* `isIso_relativeDualBaseChange_iff`: **given Lemma 9.1 at `𝒪_S`, `θ_E` is an isomorphism iff the
  pullback–Hom morphism `L(g')^*𝐑𝓗om(E, f^×𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, L(g')^*f^×𝒪_S)` is.**
* `lemma_9_2_perfect`: **Lemma 9.2 for `E` perfect**, from Lemma 9.1 at `𝒪_S` and GL26
  Lemma 2.16 (1); `lemma_9_2_perfect_of`: the same with Lemma 9.1 replaced by the hypotheses of
  `lemma_9_1_of`.

## What is not proved

Lemma 9.2 for `E ∈ D^b_coh` `f`-perfect and `g` quasi-affine.  By `isIso_relativeDualBaseChange_iff`
it is equivalent (given Lemma 9.1) to the invertibility of the pullback–Hom morphism at
`(E, f^×𝒪_S)`; GL26 Lemma 2.16 gives this only for `E` perfect or `g'` of finite Tor dimension,
and GL26's proof for `f`-perfect `E` goes through the duality isomorphisms of Stacks 0GG5 and
their compatibility with base change (0H9A, 0E5L), which are not formalized here.

## Inputs

Those of `UpperTimes.lean`; for the perfect case `Spaces.Tag0A8AInput` and
`Spaces.Tag08I3PerfectInput` (Lemma 2.16 (1)).

## Non-vacuity

`Spaces/BaseChangeAdjoints/NonVacuity.lean`; coherators exist for quasi-compact quasi-separated
spaces (Stacks 0CR4, `coheratorAdj`) and the zero object is perfect.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.QuasiPerfectRest

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

variable (h08F4 : Tag08F4Input B S hS)

/-- `Lg^*𝒪_X ≅ 𝒪_{X'}` in `D_qc(X')` (AxiomMath's `derivedPullbackUnitIsoGeneral`). -/
def pullStructureQcIso {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X) :
    (pullQc h08F4 g).obj (structureQcObj X) ≅ structureQcObj X' :=
  ObjectProperty.isoMk _ (pullUnitIso g)

variable (h08FA : Tag08FAInput B S hS) (h0E55 : Duality.Tag0E55Input B S hS)

variable {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((lemma_2_13 hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- `L(g')^* f^×𝒪_S ⟶ (f')^×𝒪_{S'}`: the base change morphism `β_{f,g}(𝒪_S)` of Lemma 9.1
(`upperTimesBeta`) followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`. -/
def betaStructure :
    (pullQc h08F4 g'.hom).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)) ⟶
      (upperTimes h08FA h0E55 f').obj (structureQcObj X'.obj) :=
  (upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj) ≫
    (upperTimes h08FA h0E55 f').map (pullStructureQcIso h08F4 g.hom).hom

/-- **The morphism `θ_E` of Lemma 9.2** (`lem:base_change_relative_dualizing_complex`,
`eq:base_change_relative_dual`): `L(g')^* 𝐑𝓗om(E, f^×𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{S'})`, the
pullback–Hom morphism of GL26 Lemma 2.16 (`qcHomPullbackMap`, Stacks 08JF) followed by
`𝐑𝓗om(L(g')^*E, -)` of `betaStructure`.  (`f^× ≅ f^!` for proper `f`, Lemma 2.22.) -/
def relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    (pullQc h08F4 g'.hom).obj
        ((qcHom adjY E).obj ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj))) ⟶
      (qcHom adjY' ((pullQc h08F4 g'.hom).obj E)).obj
        ((upperTimes h08FA h0E55 f').obj (structureQcObj X'.obj)) :=
  qcHomPullbackMap h08F4 g'.hom adjY adjY' E
      ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj)) ≫
    (qcHom adjY' ((pullQc h08F4 g'.hom).obj E)).map (betaStructure h08F4 h08FA h0E55 sq hθ)

/-- If `β_{f,g}(𝒪_S)` is invertible (Lemma 9.1), so is `betaStructure`. -/
theorem isIso_betaStructure
    (hβ : IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj))) :
    IsIso (betaStructure h08F4 h08FA h0E55 sq hθ) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ hβ
    (Iso.isIso_hom ((upperTimes h08FA h0E55 f').mapIso (pullStructureQcIso h08F4 g.hom)))

/-- **The reduction of Lemma 9.2 to the pullback–Hom morphism**: given Lemma 9.1 at `𝒪_S`
(`hβ`), the morphism `θ_E` is an isomorphism if and only if the canonical morphism
`L(g')^* 𝐑𝓗om(E, f^×𝒪_S) ⟶ 𝐑𝓗om(L(g')^*E, L(g')^* f^×𝒪_S)` of GL26 Lemma 2.16
(`qcHomPullbackMap`, Stacks 08JF) is. -/
theorem isIso_relativeDualBaseChange_iff (E : (Dqc Y.obj).FullSubcategory)
    (hβ : IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj))) :
    IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E) ↔
      IsIso (qcHomPullbackMap h08F4 g'.hom adjY adjY' E
        ((upperTimes h08FA h0E55 f).obj (structureQcObj X.obj))) := by
  have h2 : IsIso ((qcHom adjY' ((pullQc h08F4 g'.hom).obj E)).map
      (betaStructure h08F4 h08FA h0E55 sq hθ)) :=
    haveI := isIso_betaStructure h08F4 h08FA h0E55 sq hθ hβ
    Functor.map_isIso _ _
  constructor
  · intro h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 h
  · intro h
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h h2

variable (h0A8A : Tag0A8AInput B S hS) (h08I3 : Tag08I3PerfectInput B S hS)

include h0A8A h08I3 in
/-- **Lemma 9.2 for `E` perfect** (`lem:base_change_relative_dualizing_complex`), given
Lemma 9.1 at `𝒪_S` (`hβ`): for a fibered square of quasi-compact quasi-separated algebraic
spaces with invertible `θ_□` and `E ∈ D_qc(Y)` perfect, `θ_E` is an isomorphism.  The
pullback–Hom morphism is invertible by GL26 Lemma 2.16 (1).  GL26 assumes `E ∈ D^b_coh`
`f`-perfect and `g` quasi-affine instead of `E` perfect; that case is not proved (module
docstring). -/
theorem lemma_9_2_perfect (E : (Dqc Y.obj).FullSubcategory) (hE : Perf Y.obj E.obj)
    (hβ : IsIso ((upperTimesBeta h08F4 h08FA h0E55 sq hθ).app (structureQcObj X.obj))) :
    IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E) :=
  (isIso_relativeDualBaseChange_iff h08F4 h08FA h0E55 sq hθ adjY adjY' E hβ).2
    (lemma_2_16_perfect h08F4 h0A8A h08I3 g'.hom adjY adjY' E _ hE)

variable (h08IR : Tag08IRInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hTF : TorIndependentOfFlatInput B S hS) (hsrc : LP26.QuasiCompactSourceInput B S hS)
  (haffqs : Supported.AffineQuasiSeparatedInput B S hS)
  (hex : Conservative.FlatPullbackExactInput B S hS)
  (hsupp : Conservative.FlatPullbackSupportInput B S hS) (hempty : LP26.SupportEmptyInput B S hS)
  (h06UQ : Tag06UQInput B S hS)

include h0A8A h08I3 h08IR hA hTF hsrc haffqs hex hsupp hempty h06UQ in
/-- **Lemma 9.2 for `E` perfect** (`lem:base_change_relative_dualizing_complex`), with
Lemma 9.1 supplied by `lemma_9_1_of`: for a fibered square of quasi-compact quasi-separated
algebraic spaces with `S`, `S'` Noetherian and `f` flat whose base changes satisfy
`EtaleChartBaseChange` and `AffineBaseChange` (as for `f` proper, flat, of finite presentation),
and `E ∈ D_qc(Y)` perfect, `θ_E` is an isomorphism. -/
theorem lemma_9_2_perfect_of (hXN : IsNoetherian B S hS hZ X.obj.1)
    (hX'N : IsNoetherian B S hS hZ X'.obj.1) (hfl : IsFlat B S hS f.hom.hom)
    (hét : EtaleChartBaseChange h08F4 h08FA h0E55 f)
    (haff : AffineBaseChange h08F4 h08FA h0E55 f) (E : (Dqc Y.obj).FullSubcategory)
    (hE : Perf Y.obj E.obj) :
    IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E) :=
  lemma_9_2_perfect h08F4 h08FA h0E55 sq hθ adjY adjY' h0A8A h08I3 E hE
    (lemma_9_1_of h08F4 h08FA h0E55 h08IR hA hTF hsrc haffqs hex hsupp hempty h06UQ sq hXN hX'N
      hfl hét haff hθ _)

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`), the statement: for a fibered
square `g' : Y' ⟶ Y`, `f' : Y' ⟶ X'` of `f : Y ⟶ X` and `g : X' ⟶ X` of Noetherian algebraic
spaces with `f` proper and flat and `g` quasi-affine, and `E ∈ D^b_coh(Y)` `f`-perfect, the
canonical morphism `θ_E : L(g')^* 𝐑𝓗om(E, f^!𝒪_X) ⟶ 𝐑𝓗om(L(g')^*E, (f')^!𝒪_{X'})`
(`relativeDualBaseChange`) is an isomorphism.  The spaces are named as in this file (GL26:
`X ⟶ S`, `S' ⟶ S`); `f^! = f^×` (Lemma 2.22); the morphism is defined for every invertible `θ_□`
(flat base change, which holds here since `f` is flat) and every pair of coherators, and the
statement quantifies over them.  Proved for `E` perfect (`lemma_9_2_perfect_of`); open in
general (module docstring).  A premise of GL26 Proposition 10.11
(`DescentAscent.proposition_10_11_one_fullyFaithful`). -/
def Lemma92Statement (h08F4 : Tag08F4Input B S hS) (h08FA : Tag08FAInput B S hS)
    (h0E55 : Duality.Tag0E55Input B S hS) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom),
    Statements.IsNoetherianSpace hZ X.obj → Statements.IsNoetherianSpace hZ Y.obj →
    Statements.IsNoetherianSpace hZ X'.obj → Statements.IsNoetherianSpace hZ Y'.obj →
    Statements.IsProperHom f.hom → Statements.IsFlatHom f.hom →
    Statements.IsQuasiAffineHom g.hom →
    ∀ (hθ : IsIso ((lemma_2_13 hZ h08F4 h08FA).theta (commSq_of_isPullback sq)))
      {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
      {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')
      (E : (Dqc Y.obj).FullSubcategory), DbCoh Y.obj E.obj → IsRelativelyPerfect f.hom E.obj →
      IsIso (relativeDualBaseChange h08F4 h08FA h0E55 sq hθ adjY adjY' E)

end RelativeFM.Spaces.BaseChangeAdjoints
