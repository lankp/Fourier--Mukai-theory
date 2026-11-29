/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChange.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence

/-!
# Tagged AxiomMath inputs of GL26 §7.2 over algebraic spaces: Tor independence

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
| `TorIndependentCompRightInput` | (Tor independence along a horizontal composition; cf. 08IQ) | `AlgebraicGeometry.Space.torIndependent_comp_right_of_isPullback` | `Spaces/TorIndependenceComp.lean` |

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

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

end RelativeFM.Spaces.Mates
