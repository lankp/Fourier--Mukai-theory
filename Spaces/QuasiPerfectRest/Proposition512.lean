/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.QuasiPerfectRest.SmallCoproducts
import Spaces.QuasiPerfect.Neeman53
import Spaces.Mates.Monoidal
import Spaces.Stacks.Bridges
import StacksFrontier.Homology.Devissage.CompactGeneratedNatTransLocallySmall
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import Spaces.Perfectness.Affine

/-!
# GL26 Proposition 5.12: the reduction to perfect `B`

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): let `f : Y ⟶ X`
be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect.  For all `G, B ∈ D_qc(X)` there is an isomorphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`.

**Status: conditional on the perfect case.**  `proposition_5_12_of` proves that the canonical
morphism `prop512Phi` is an isomorphism for all `G, B`, from `Prop512PerfectStatement` (the same
for `B` perfect), which is stated here as a target and not proved.

## The canonical morphism

As in GL26: the counit `Rf_*(𝐑𝓗om(E, f^×G) ⊗^L E) ⟶ G` of `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`
(`pushTensorQcHomAdj`, Lemma 5.11) tensored with `B`, composed with the inverse of the projection
formula (Stacks 08IN, `projIsoQc`, after the symmetry and associativity of `⊗^L`), is
`prop512Psi`; its adjunct is `prop512Phi`, a natural transformation in `B` between
`prop512Source G = (B ↦ 𝐑𝓗om(E, f^×G) ⊗^L Lf^*B)` and
`prop512Target G = (B ↦ 𝐑𝓗om(E, f^×(G ⊗^L B)))`.  Its component at `B` is
`η ≫ 𝐑𝓗om(E, f^×(-)).map (prop512Psi.app B)`, i.e. `homEquiv (prop512Psi.app B)`
(Mathlib's `Adjunction.homEquiv_unit`).

## What is proved (GL26's second step)

Both sides are triangulated functors of `B` (AxiomMath's exactness of `⊗^L` and `Lf^*`; the right
adjoint `𝐑𝓗om(E, f^×(-))` of a triangulated functor is triangulated, Mathlib's
`Adjunction.isTriangulated_rightAdjoint`) and preserve small (`Type u`-indexed) coproducts (left
adjoints, and Lemma 5.11 for `𝐑𝓗om(E, f^×(-))`, `E` being `f`-quasi-perfect).  A compact generator
`P` of `D_qc(X)` (Stacks 09IY) is perfect with all its shifts (09M8), and AxiomMath's dévissage
`StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`
(Stacks 09SN, for the `LocallySmall` category `D_qc(X)`; no compatibility of the morphism with the
shifts is needed) gives invertibility everywhere from invertibility at the `P⟦n⟧`.

## What is open (GL26's first step)

`Prop512PerfectStatement`: invertibility for `B` perfect.  GL26 identifies `Hom(A, -)` of the
canonical morphism with a chain of isomorphisms (Stacks 08JJ, Lemma 2.16, the projection formula,
tensor/hom).  Making that identification formal needs the coherence of AxiomMath's 08JJ and
evaluation maps with the monoidal structure of `D_qc` (for instance, that perfect objects are
dualizable in `Mates.monoidalDqc`), which is in neither the tree nor AxiomMath.

## Rendering

* `𝐑𝓗om(E, -) = qcHom adjY E` for a coherator `adjY` of `Y` (Lemma 2.11); `f^×` is
  `Duality.upperTimes`; `f` satisfies `IsQcqsHom` and `X` is quasi-compact, as in Lemma 5.11.  A
  coherator `adjX` of `X` is also an argument (it exists, `coheratorAdj`; it is used only to see
  that `G ⊗^L -` preserves coproducts).
* GL26 says "there exists an isomorphism"; the Lean statement proves that the canonical morphism
  is one, naturally in `B`.

## Inputs

AxiomMath theorems only, as tagged inputs already in the tree: those of Lemma 5.11
(`Tag06UQInput`, `Tag08F3Input`, `Tag08F5Input`, `Tag08FAInput`, `Tag0E55Input`,
`LP26.Tag09M8Input`, `SupportTriangulatedInput`, `Tag0AECInput`, `Tag0AEDInput`,
`LP26.PerfectQcohInput`), `Tag08F4Input` and `BaseChange.Tag08INInput`.  The dévissage is an
AxiomMath theorem of the `Spaces` closure (`scripts/axiommath/spaces-imports.txt`).

## Non-vacuity

The hypotheses of `proposition_5_12_of` other than the target hold for `f = 𝟙` on an affine space
and `E = 0` (`lemma_5_10_nonVacuity`, `lemma_5_11_nonVacuity`: `IsQcqsHom`, quasi-compactness,
coherators, `IsQuasiPerfect 𝟙 0`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfectRest

open RelativeFM.Spaces RelativeFM.Spaces.Duality RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (hZ : B.Contains (⊤_ Scheme.{u}))
  (h08F4 : Tag08F4Input B S hS) (h08F5 : Tag08F5Input B S hS) (h08FA : Tag08FAInput B S hS)
  (h0E55 : Tag0E55Input B S hS)



section Shifts

variable {X : AlgebraicSpaces B S hS}

/-- `M ⊗^L -` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_right`). -/
instance tensorObj_commShift (M : D B S hS X) : ((tensor X).obj M).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_right M

/-- `M ⊗^L -` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_right`). -/
instance tensorObj_isTriangulated (M : D B S hS X) : ((tensor X).obj M).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_right M

variable [(Dqc X).IsTriangulated]

instance tensorQc_commShift (M : (Dqc X).FullSubcategory) : (tensorQc h08F5 M).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (tensor X).obj M.obj)
    fun F => h08F5 X M.obj F.obj M.property F.property

instance tensorQc_isTriangulated (M : (Dqc X).FullSubcategory) :
    (tensorQc h08F5 M).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (tensor X).obj M.obj)
    fun F => h08F5 X M.obj F.obj M.property F.property

/-- `- ⊗^L E` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_left`). -/
instance tensorFlipObj_commShift (E : D B S hS X) : ((tensor X).flip.obj E).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_left E

/-- `- ⊗^L E` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_left`). -/
instance tensorFlipObj_isTriangulated (E : D B S hS X) :
    ((tensor X).flip.obj E).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_left E

instance tensorQcRight_commShift (E : (Dqc X).FullSubcategory) :
    (tensorQcRight h08F5 E).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (tensor X).flip.obj E.obj)
    fun F => h08F5 X F.obj E.obj F.property E.property

instance tensorQcRight_isTriangulated (E : (Dqc X).FullSubcategory) :
    (tensorQcRight h08F5 E).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (tensor X).flip.obj E.obj)
    fun F => h08F5 X F.obj E.obj F.property E.property

variable {Y : AlgebraicSpaces B S hS} [(Dqc Y).IsTriangulated] (f : Y ⟶ X)

instance pullQc_commShift : (pullQc h08F4 f).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc Y) ((Dqc X).ι ⋙ pull f) fun E => h08F4 f E.obj E.property

instance pullQc_isTriangulated : (pullQc h08F4 f).IsTriangulated :=
  haveI : (pull f).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  ObjectProperty.isTriangulated_lift (Dqc Y) ((Dqc X).ι ⋙ pull f) fun E => h08F4 f E.obj E.property

instance pushQc_commShift (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) : (pushQc h08FA f hfqc hfqs).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc Y).ι ⋙ push f)
    fun E => h08FA f hfqc hfqs E.obj E.property

instance pushQc_isTriangulated (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) : (pushQc h08FA f hfqc hfqs).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc Y).ι ⋙ push f)
    fun E => h08FA f hfqc hfqs E.obj E.property

end Shifts


/-! ### Natural isomorphisms of `⊗^L` on `D_qc` -/

section TensorQc

variable {X : AlgebraicSpaces B S hS}

/-- The symmetry `M ⊗^L - ≅ - ⊗^L M` on `D_qc(X)` (`tensorBraiding`). -/
def braidQc (M : (Dqc X).FullSubcategory) : tensorQc h08F5 M ≅ tensorQcRight h08F5 M :=
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ (((tensorBraiding X).app M.obj).app P.obj))
    (fun p => ObjectProperty.hom_ext _ (((tensorBraiding X).app M.obj).hom.naturality p.hom))

/-- The associator `(- ⊗^L M) ⊗^L E ≅ - ⊗^L (M ⊗^L E)` on `D_qc(X)` (`tensorAssoc`). -/
def assocQc (M E : (Dqc X).FullSubcategory) :
    tensorQcRight h08F5 M ⋙ tensorQcRight h08F5 E ≅
      tensorQcRight h08F5 ((tensorQcRight h08F5 E).obj M) :=
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ ((tensorAssoc M.obj E.obj).app P.obj))
    (fun p => ObjectProperty.hom_ext _ ((tensorAssoc M.obj E.obj).hom.naturality p.hom))

/-- `- ⊗^L g : - ⊗^L G ⟶ - ⊗^L G'` on `D_qc(X)`. -/
def tensorQcRightMap {G G' : (Dqc X).FullSubcategory} (g : G ⟶ G') :
    tensorQcRight h08F5 G ⟶ tensorQcRight h08F5 G' where
  app P := ObjectProperty.homMk (((tensor X).flip.map g.hom).app P.obj)
  naturality _ _ p := ObjectProperty.hom_ext _ (((tensor X).flip.map g.hom).naturality p.hom)

end TensorQc

/-! ### The two sides of Proposition 5.12 and the canonical morphism -/

section Canonical

variable (h08IN : BaseChange.Tag08INInput B S hS)
variable {hZ} {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
  {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory)

/-- `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)`. -/
abbrev rhomUpper : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  upperTimes h08FA h0E55 f hf ⋙ qcHom adjY E

/-- The source `B ↦ 𝐑𝓗om(E, f^×G) ⊗^L Lf^*B` of the canonical morphism of Proposition 5.12. -/
def prop512Source (G : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  pullQc h08F4 f ⋙ tensorQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)

/-- The target `B ↦ 𝐑𝓗om(E, f^×(G ⊗^L B))` of the canonical morphism of Proposition 5.12. -/
def prop512Target (G : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  tensorQc h08F5 G ⋙ rhomUpper h08FA h0E55 f hf adjY E

/-- The morphism `Rf_*((𝐑𝓗om(E, f^×G) ⊗^L Lf^*B) ⊗^L E) ⟶ G ⊗^L B` of GL26's proof, natural in
`B`: the symmetry and associativity of `⊗^L`, the inverse of the projection formula (Stacks 08IN,
`projIsoQc`), the counit `Rf_*(𝐑𝓗om(E, f^×G) ⊗^L E) ⟶ G` of `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))`
tensored with `B`, and the symmetry. -/
def prop512Psi (G : (Dqc X).FullSubcategory) :
    prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G ⋙
        (tensorQcRight h08F5 E ⋙ pushQc h08FA f hf.qc hf.qs) ⟶ tensorQc h08F5 G :=
  Functor.whiskerLeft (pullQc h08F4 f) (Functor.whiskerRight
      (Functor.isoWhiskerRight (braidQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G))
        (tensorQcRight h08F5 E) ≪≫ assocQc h08F5 _ E).hom (pushQc h08FA f hf.qc hf.qs)) ≫
    (projIsoQc f h08IN h08F4 h08F5 h08FA hf.qc hf.qs _).inv ≫
    tensorQcRightMap h08F5
      ((pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E).counit.app G) ≫
    (braidQc h08F5 G).inv

/-- **The canonical morphism of Proposition 5.12**
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`, natural in `B`: the adjunct of
`prop512Psi` under `Rf_*(- ⊗^L E) ⊣ 𝐑𝓗om(E, f^×(-))` (GL26: "by adjunctions, this determines the
desired morphism"). -/
def prop512Phi (G : (Dqc X).FullSubcategory) :
    prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G ⟶
      prop512Target h08F5 h08FA h0E55 f hf adjY E G :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft _ (pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E).unit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (prop512Psi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G) _


section Structure

variable [(Dqc X).IsTriangulated] [(Dqc Y).IsTriangulated]

/-- `𝐑𝓗om(E, f^×(-))` commutes with the shifts: the structure induced, as a right adjoint, from
that of `Rf_*(- ⊗^L E)` (Mathlib's `Adjunction.rightAdjointCommShift`). -/
@[instance_reducible]
def rhomUpperCommShift : (rhomUpper h08FA h0E55 f hf adjY E).CommShift ℤ :=
  (pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E).rightAdjointCommShift ℤ

/-- `𝐑𝓗om(E, f^×(-))` is triangulated, as the right adjoint of the triangulated `Rf_*(- ⊗^L E)`
(Mathlib's `Adjunction.isTriangulated_rightAdjoint`). -/
theorem rhomUpper_isTriangulated :
    letI := rhomUpperCommShift h08F5 h08FA h0E55 f hf adjY E
    (rhomUpper h08FA h0E55 f hf adjY E).IsTriangulated := by
  letI := rhomUpperCommShift h08F5 h08FA h0E55 f hf adjY E
  have := (pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E).commShift_of_leftAdjoint ℤ
  exact (pushTensorQcHomAdj h08F5 h08FA h0E55 f hf adjY E).isTriangulated_rightAdjoint

instance prop512Source_commShift (G : (Dqc X).FullSubcategory) :
    (prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G).CommShift ℤ :=
  inferInstanceAs ((pullQc h08F4 f ⋙
    tensorQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)).CommShift ℤ)

instance prop512Source_isTriangulated (G : (Dqc X).FullSubcategory) :
    (prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G).IsTriangulated :=
  inferInstanceAs ((pullQc h08F4 f ⋙
    tensorQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)).IsTriangulated)

instance prop512Target_commShift (G : (Dqc X).FullSubcategory) :
    (prop512Target h08F5 h08FA h0E55 f hf adjY E G).CommShift ℤ :=
  letI := rhomUpperCommShift h08F5 h08FA h0E55 f hf adjY E
  inferInstanceAs ((tensorQc h08F5 G ⋙ rhomUpper h08FA h0E55 f hf adjY E).CommShift ℤ)

instance prop512Target_isTriangulated (G : (Dqc X).FullSubcategory) :
    (prop512Target h08F5 h08FA h0E55 f hf adjY E G).IsTriangulated :=
  letI := rhomUpperCommShift h08F5 h08FA h0E55 f hf adjY E
  haveI := rhomUpper_isTriangulated h08F5 h08FA h0E55 f hf adjY E
  inferInstanceAs ((tensorQc h08F5 G ⋙ rhomUpper h08FA h0E55 f hf adjY E).IsTriangulated)

end Structure


section Devissage

variable [(Dqc X).IsTriangulated] [(Dqc Y).IsTriangulated]
  [HasCoproducts.{u} (Dqc X).FullSubcategory]

/-- The dévissage step for `prop512Phi` (AxiomMath's
`isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN for the
`LocallySmall` category `D_qc(X)`): if both sides preserve small coproducts and `prop512Phi` is
invertible at every shift of a compact weak generator `P` of `D_qc(X)`, it is invertible. -/
theorem isIso_prop512Phi_of_generator (G : (Dqc X).FullSubcategory)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G)]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (prop512Target h08F5 h08FA h0E55 f hf adjY E G)]
    (P : (Dqc X).FullSubcategory) (hPc : IsCompactObject.{u} P)
    (hgen : (ObjectProperty.singleton P).IsWeakTriangulatedGenerator)
    (hτ : ∀ n : ℤ, IsIso ((prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G).app (P⟦n⟧))) :
    IsIso (prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G) := by
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => P) = ObjectProperty.singleton P := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  have hgen' : ∀ K : (Dqc X).FullSubcategory,
      ((ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => P)).shiftClosure ℤ).rightOrthogonal K →
        IsZero K := by
    rw [heq]
    exact hgen
  have : ∀ K, IsIso ((prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G).app K) := fun K =>
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      (prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G) (fun _ : PUnit.{u + 1} => P)
      (fun _ => hPc) hgen' (fun _ n => hτ n) K
  exact NatIso.isIso_of_isIso_app _

end Devissage

end Canonical


/-! ### From perfect `B` to all `B` -/

section Main

open RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported RelativeWeakApprox

variable (h06 : Tag06UQInput B S hS) (h08F3 : Tag08F3Input B S hS)
  (h09M8 : LP26.Tag09M8Input B S hS) (hsuppT : SupportTriangulatedInput B S hS)
  (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (hPq : LP26.PerfectQcohInput B S hS)
  (h08IN : BaseChange.Tag08INInput B S hS)

/-- **The perfect case of Proposition 5.12** (statement only; module docstring): for `f : Y ⟶ X`
a morphism of quasi-compact quasi-separated algebraic spaces, `E ∈ D_qc(Y)` `f`-quasi-perfect,
`G ∈ D_qc(X)` and `B ∈ Perf(X)`, the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` (`prop512Phi`) is an isomorphism.  GL26's
first step (the Hom chain through Stacks 08JJ, Lemma 2.16 and the projection formula). -/
def Prop512PerfectStatement : Prop :=
  ∀ {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (_hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory) (_hE : IsQuasiPerfect f E.obj)
    (G P : (Dqc X).FullSubcategory) (_hP : Perf X P.obj),
    IsIso ((prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G).app P)

set_option maxRecDepth 8000 in
variable {hZ} in
include h06 h08F3 h09M8 hsuppT h0AEC h0AED hPq in
/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), **conditional
on its perfect case** (`Prop512PerfectStatement`): let `f : Y ⟶ X` be a morphism of quasi-compact
quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect.  Then for all `G, B ∈ D_qc(X)`
the canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism (as a
natural transformation in `B`).

GL26's second step: both sides are triangulated functors of `B` preserving small coproducts
(`𝐑𝓗om(E, f^×(-))` by Lemma 5.11), so the morphism is invertible on the localizing subcategory
generated by `Perf(X)`, which is `D_qc(X)` (a compact generator, Stacks 09IY; AxiomMath's
dévissage `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN, for
the `LocallySmall` category `D_qc(X)`). -/
theorem proposition_5_12_of (hperf : Prop512PerfectStatement hZ h08F4 h08F5 h08FA h0E55 h08IN)
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) (G : (Dqc X).FullSubcategory) :
    IsIso (prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G) := by
  have := Dqc_isTriangulated h06 X
  have := Dqc_isTriangulated h06 Y
  have : HasCoproducts.{u} (Dqc X).FullSubcategory := h08F3 X.1 X.2
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory := h08F3 Y.1 Y.2
  -- small coproducts
  have hR := (lemma_5_11 (h06 := h06) (h08F3 := h08F3) (h08F5 := h08F5) (h08FA := h08FA)
    (h0E55 := h0E55) (h09M8 := h09M8) (hsuppT := hsuppT) (h0AEC := h0AEC) (h0AED := h0AED)
    (hPq := hPq) f hf adjY E hXqc).1 hE
  have : PreservesColimitsOfSize.{u, u} (pullQc h08F4 f) :=
    (pullQcPushQcAdj h08F4 h08FA f hf.qc hf.qs).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u}
      (tensorQcRight h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)) :=
    (tensorQcRightQcHomAdj h08F5 adjY
      ((rhomUpper h08FA h0E55 f hf adjY E).obj G)).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (tensorQcRight h08F5 G) :=
    (tensorQcRightQcHomAdj h08F5 adjX G).leftAdjoint_preservesColimits
  have hS : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (prop512Source h08F4 h08F5 h08FA h0E55 f hf adjY E G) := fun J =>
    have : PreservesColimitsOfShape (Discrete J)
        (tensorQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)) :=
      preservesColimitsOfShape_of_natIso (braidQc h08F5 _).symm
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (pullQc h08F4 f ⋙ tensorQc h08F5 ((rhomUpper h08FA h0E55 f hf adjY E).obj G)))
  have hT : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (prop512Target h08F5 h08FA h0E55 f hf adjY E G) := fun J =>
    have : PreservesColimitsOfShape (Discrete J) (tensorQc h08F5 G) :=
      preservesColimitsOfShape_of_natIso (braidQc h08F5 G).symm
    have := hR J
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (tensorQc h08F5 G ⋙ rhomUpper h08FA h0E55 f hf adjY E))
  -- a compact generator of `D_qc(X)` (Stacks 09IY), perfect with its shifts (09M8)
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc h06 hsuppT h0AEC h0AED h09M8 X hXqc hZ hf.tgtQs
  let P' : (Dqc X).FullSubcategory := P
  have hpaper : RelativeWeakApprox.IsPaperGenerator P' := by
    intro K hK
    refine IsZero.of_full_of_faithful_of_isZero (Dqc X).ι K (hP.2 K.obj K.property fun n g => ?_)
    have h := congrArg (fun φ => φ.hom)
      (hK n (ObjectProperty.homMk (((Dqc X).ι.commShiftIso n).hom.app P' ≫ g)))
    change ((Dqc X).ι.commShiftIso n).hom.app P' ≫ g = 0 at h
    calc g = ((Dqc X).ι.commShiftIso n).inv.app P' ≫
          (((Dqc X).ι.commShiftIso n).hom.app P' ≫ g) := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = 0 := by rw [h, comp_zero]
  have hτ : ∀ n : ℤ, IsIso
      ((prop512Phi h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G).app (P'⟦n⟧)) := by
    intro n
    have hc : SumUniverse.IsCompactAb.{u} (P'⟦n⟧) := sumUniverse_isCompactAb_shift
      ((Stacks.isCompactObject_iff_sumUniverse_isCompactAb P').1 hP.1) n
    have hp : Perf X (P'⟦n⟧).obj := (isCompactAb_iff_perf h09M8 hXqc hf.tgtQs (P'⟦n⟧)).1 hc
    exact hperf f hf hXqc adjY E hE G (P'⟦n⟧) hp
  exact isIso_prop512Phi_of_generator h08F4 h08F5 h08FA h0E55 h08IN f hf adjY E G P' hP.1
    ((Stacks.isWeakTriangulatedGenerator_singleton_iff P').2 hpaper) hτ

end Main

end RelativeFM.Spaces.QuasiPerfectRest
