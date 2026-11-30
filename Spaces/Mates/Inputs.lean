/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChange.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward

/-!
# Tagged AxiomMath inputs of `Spaces/Mates/`: Tor independence (GL26 §7.2); coherence of 07A4; 0E4Q

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), Lemmas 7.19, 7.20, 7.21.  Conventions of
`Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each input is a
`Prop` whose statement is the AxiomMath statement verbatim, discharged in `SpacesVerified` by the
AxiomMath declaration named in its docstring.

Tor independence of two algebraic spaces over a third (Stacks 08IP) is AxiomMath's *definition*
`AlgebraicGeometry.Space.TorIndependent`, whose module
`StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence` is imported here (one module beyond the
previous import closure of `Spaces`; added to `scripts/axiommath/spaces-imports.txt`).

| input | Stacks | AxiomMath declaration | AxiomMath file |
|---|---|---|---|
| `Tag08IRInput` | 08IR | `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` | `Spaces/SmallEtaleDerivedTorIndependentBaseChange.lean` |
| `TorIndependentOfFlatInput` | (a flat morphism is Tor independent of every morphism; cf. 08IP) | `AlgebraicGeometry.Space.torIndependent_of_isFlat_left` | `Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean` |
| `TorIndependentSymmInput` | (08IP is symmetric) | `AlgebraicGeometry.Space.TorIndependent.symm` | `Spaces/TorIndependenceComp.lean` |
| `PullTensorAssocInput` | 07A4 with 0FPT (the isomorphism of 07A4 is compatible with the associators of `⊗^L`) | `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity` | `Spaces/SmallEtaleDerivedPullbackTensorCoherence.lean` |
| `TorIndependentCompRightInput` | (Tor independence along a horizontal composition; cf. 08IQ) | `AlgebraicGeometry.Space.torIndependent_comp_right_of_isPullback` | `Spaces/TorIndependenceComp.lean` |
| `PullTensorCompInput` | 07A4 with 0D6D (the isomorphism of 07A4 is compatible with the composition isomorphisms of `L(-)^*`) | `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp` | `Spaces/SmallEtaleDerivedPullbackTensorComp.lean` |
| `PullTensorBraidingInput` | 07A4 with 0FPT (the isomorphism of 07A4 is compatible with the commutativity constraints of `⊗^L`) | `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding` | `Spaces/AffineChartwiseBaseChangeTensorRight.lean` |
| `TensorHomDiagonalPerfectInput` | 0E4Q (1) (`P ⊗^L R𝓗om(M, K) ⟶ R𝓗om(M, P ⊗^L K)` is invertible for `M` perfect) | `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect` | `Spaces/Perfect/SmallEtaleDerivedDualExactPairing.lean` |

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

`PullTensorAssocInput` (wave 14) is used by GL26 Lemma 2.13, monoidal part
(`Spaces/Mates/MonoidalPull.lean`); `PullTensorCompInput` by the monoidality of the composition
isomorphisms `d_{f,g}` (`Spaces/BaseChangeAdjoints/MonoidalBaseChange.lean`); `PullTensorBraidingInput` by its symmetric part
(`Spaces/Mates/BraidedPull.lean`); `TensorHomDiagonalPerfectInput` by the dualizability of perfect
objects (`Spaces/Mates/Dualizable.lean`, Stacks 0FPV).  The import closures of the modules of the
last two are outside the closure of `Spaces` (8 297 and 7 080 modules more, with
`MilnorPatching.Relative`); the definitions they are stated with are in the closure
(`CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal`, one module more, Mathlib imports
only), except AxiomMath's `DerivedTensorProduct.braiding`, written out by its body
(`derivedTensorBraiding`).

The import closures of the four AxiomMath modules are outside the closure of `Spaces`: the first
adds 4 377 modules and contains `MilnorPatching.Relative`; `TorIndependenceComp` adds 1 049
modules.

**Spelling.**  As in `Spaces/BaseChange/Inputs.lean`: `smallEtaleDerivedModuleBaseChangeMap B S hS
f g f' g' sq.w E` is written out by its body `Stacks.CategoryTheory.BaseChange.map …` with
`smallEtaleDerivedModulePullbackCompIso` written `moduleCompIso` (the body copied in
`Spaces/BaseChange/Inputs.lean`), `QcohDerived B S hS X` is `Dqc X`, and the `Spaces` names
`D`, `pull`, `pullPushAdj` stand for the AxiomMath declarations of which they are abbreviations.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR** (Tor independent base change) for algebraic spaces: for a cartesian square
`g' ≫ f = f' ≫ g` with `f : X ⟶ Y` quasi-compact and quasi-separated and `X`, `Y'` Tor
independent over `Y`, the base change map `Lg^* Rf_* E ⟶ Rf'_* L(g')^* E` is an isomorphism for
every `E ∈ D_qc(X)`.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`
(`Spaces/SmallEtaleDerivedTorIndependentBaseChange.lean`), verbatim, with
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E` written out by its body as in
`BaseChange.FlatBaseChangeInput`, and `QcohDerived B S hS X` by `Dqc X`. -/
def Tag08IRInput : Prop :=
  ∀ {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (_hfqc : IsQuasiCompact B S hS f.hom)
    (_hfqs : IsQuasiSeparated B S hS f.hom)
    (_hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)
    (E : D B S hS X) (_hE : Dqc X E),
    IsIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w)) E)

/-- **A flat morphism is Tor independent of every morphism into its target** (Stacks 08IP).
AxiomMath: `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`
(`Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean`), verbatim. -/
def TorIndependentOfFlatInput : Prop :=
  ∀ {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (_hf : IsFlat B S hS f.hom),
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom

/-- **Tor independence is symmetric** (Stacks 08IP).  AxiomMath:
`AlgebraicGeometry.Space.TorIndependent.symm` (`Spaces/TorIndependenceComp.lean`), verbatim. -/
def TorIndependentSymmInput : Prop :=
  ∀ {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {hG : IsAlgebraicSpace B S hS G} {hH : IsAlgebraicSpace B S hS H} {f : F ⟶ H} {g : G ⟶ H}
    (_h : TorIndependent hF hG hH f g), TorIndependent hG hF hH g f

/-- **Tor independence along a horizontal composition**: for a cartesian square `X' = X ×_Y Y'`
with `f : X ⟶ Y` and `h : Y' ⟶ Y` Tor independent, and with the base change `f' : X' ⟶ Y'` Tor
independent of `h' : Y'' ⟶ Y'`, the morphisms `f` and `h ∘ h'` are Tor independent.  AxiomMath:
`AlgebraicGeometry.Space.torIndependent_comp_right_of_isPullback`
(`Spaces/TorIndependenceComp.lean`), verbatim. -/
def TorIndependentCompRightInput : Prop :=
  ∀ {X Y Y' Y'' X' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (h : Y' ⟶ Y) (h' : Y'' ⟶ Y')
    (g : X' ⟶ X) (f' : X' ⟶ Y') (_sq : IsPullback g.hom f'.hom f.hom h.hom)
    (_hfh : TorIndependent X.2 Y'.2 Y.2 f.hom h.hom)
    (_hf'h' : TorIndependent X'.2 Y''.2 Y'.2 f'.hom h'.hom),
    TorIndependent X.2 Y''.2 Y.2 f.hom (h'.hom ≫ h.hom)

/-- **Stacks 07A4 is compatible with the associators of `⊗^L`** (Stacks 0FPT), for a morphism
`g : X' ⟶ X` of algebraic spaces: the two isomorphisms
`Lg^*((A ⊗^L A') ⊗^L A'') ≅ Lg^*A ⊗^L (Lg^*A' ⊗^L Lg^*A'')` agree.  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`
(`Spaces/SmallEtaleDerivedPullbackTensorCoherence.lean`), verbatim, with AxiomMath's abbreviation
`smallEtaleDerivedTensorAssociator X A A' A''` (defined in that file) written out by its body
`(smallEtaleDerivedTensorProduct B S hS X).associatorGeneral A A' A''`.  The import closure of
that module is outside the closure of `Spaces` (7 113 modules more, with
`MilnorPatching.Relative`). -/
def PullTensorAssocInput : Prop :=
  ∀ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (A A' A'' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))),
    (smallEtaleDerivedModulePullback B S hS g).map
          ((smallEtaleDerivedTensorProduct B S hS X).associatorGeneral A A' A'').hom ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app
          (A, ((smallEtaleDerivedTensor B S hS X).obj A').obj A'') ≫
        ((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g).obj A)).map
            ((smallEtaleDerivedPullbackTensorIso g).hom.app (A', A'')) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app
          (((smallEtaleDerivedTensor B S hS X).obj A).obj A', A'') ≫
        ((smallEtaleDerivedTensor B S hS X').map
          ((smallEtaleDerivedPullbackTensorIso g).hom.app (A, A'))).app
            ((smallEtaleDerivedModulePullback B S hS g).obj A'') ≫
        ((smallEtaleDerivedTensorProduct B S hS X').associatorGeneral
          ((smallEtaleDerivedModulePullback B S hS g).obj A)
          ((smallEtaleDerivedModulePullback B S hS g).obj A')
          ((smallEtaleDerivedModulePullback B S hS g).obj A'')).hom

/-- **The commutativity constraint `K ⊗^L L ≅ L ⊗^L K`** on `D(𝒪_X)`: the body of AxiomMath's
`Stacks.SheafOfModules.DerivedTensorProduct.braiding` at `smallEtaleDerivedTensorProduct B S hS X`
(`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Braiding.lean`, whose import
closure is outside that of `Spaces`): the braiding of the symmetric monoidal structure of
Stacks 0FPT, conjugated by the comparison `monoidalTensorIso` of its tensor product with `⊗^L`. -/
abbrev derivedTensorBraiding (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensor B S hS X).obj K).obj L ≅
      ((smallEtaleDerivedTensor B S hS X).obj L).obj K :=
  (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app K).app L).symm ≪≫
    @BraidedCategory.braiding _ _
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
        (smallEtaleRingedSite B S hS X.1 X.2).O)
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
        (smallEtaleRingedSite B S hS X.1 X.2).O).toBraidedCategory K L ≪≫
    ((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app L).app K

/-- **Stacks 07A4 is compatible with the commutativity constraints of `⊗^L`** (Stacks 0FPT), for
a morphism `g : X' ⟶ X` of algebraic spaces: the two isomorphisms
`Lg^*(A ⊗^L A') ≅ Lg^*A' ⊗^L Lg^*A` agree.  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`
(`Spaces/AffineChartwiseBaseChangeTensorRight.lean`), verbatim, with
`(smallEtaleDerivedTensorProduct B S hS X).braiding A A'` written out by its body
(`derivedTensorBraiding`). -/
def PullTensorBraidingInput : Prop :=
  ∀ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (A A' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))),
    (smallEtaleDerivedModulePullback B S hS g).map (derivedTensorBraiding B S hS X A A').hom ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (A', A) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (A, A') ≫
        (derivedTensorBraiding B S hS X'
          ((smallEtaleDerivedModulePullback B S hS g).obj A)
          ((smallEtaleDerivedModulePullback B S hS g).obj A')).hom

/-- **Stacks 0E4Q (1)** for algebraic spaces: for `M ∈ D(𝒪_X)` perfect and any `P`, `K`, the
tensor–Hom diagonal `P ⊗^L R𝓗om(M, K) ⟶ R𝓗om(M, P ⊗^L K)` (the adjoint, for
`- ⊗^L M ⊣ R𝓗om(M, -)`, of the associator followed by `P ⊗^L -` of the evaluation) is an
isomorphism.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`
(`Spaces/Perfect/SmallEtaleDerivedDualExactPairing.lean`), verbatim, with AxiomMath's
abbreviation `smallEtaleDerivedTensorAssociator X` written out by its body as in
`PullTensorAssocInput`. -/
def TensorHomDiagonalPerfectInput : Prop :=
  ∀ (X : AlgebraicSpaces B S hS)
    (P M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (_hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M),
    IsIso (CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
      (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedSheafHom B S hS X)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
      (fun A A' A'' => (smallEtaleDerivedTensorProduct B S hS X).associatorGeneral A A' A'')
      P M K)

/-- **Stacks 07A4 is compatible with composition** (with the composition isomorphisms of Stacks
0D6D), for morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` of algebraic spaces: the compositor
`c : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` carries the isomorphism of 07A4 for `f ≫ g` to `Lf^*` of the one
for `g`, followed by the one for `f` and `c` in each tensor factor.  In the language of
`Spaces/Mates/MonoidalPull.lean`: `c` is compatible with the comparison morphisms `δ` of the
monoidal functors `Lg^* ⋙ Lf^*` and `L(f ≫ g)^*` (`BaseChangeAdjoints.isMonoidal_moduleCompIso_hom`).  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`
(`Spaces/SmallEtaleDerivedPullbackTensorComp.lean`), verbatim, with
`smallEtaleDerivedModulePullbackCompIso B S hS f g` written out by its body
`BaseChange.moduleCompIso f g` (as in `Spaces/BaseChange/Inputs.lean`, where the body is checked to
agree by `rfl`).  The import closure of that module contains `MilnorPatching.Relative` (through
`AlgebraicGeometry.Descent.ModuleBaseChange`). -/
def PullTensorCompInput : Prop :=
  ∀ {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
    Functor.whiskerLeft (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Z))
          (BaseChange.moduleCompIso f g).hom ≫
        (smallEtaleDerivedPullbackTensorIso (f ≫ g)).hom =
      Functor.whiskerRight (smallEtaleDerivedPullbackTensorIso g).hom
          (smallEtaleDerivedModulePullback B S hS f) ≫
        Functor.whiskerLeft ((smallEtaleDerivedModulePullback B S hS g).prod
            (smallEtaleDerivedModulePullback B S hS g))
          (smallEtaleDerivedPullbackTensorIso f).hom ≫
        Functor.whiskerRight
          (NatTrans.prod (BaseChange.moduleCompIso f g).hom (BaseChange.moduleCompIso f g).hom)
          (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))

end RelativeFM.Spaces.Mates
