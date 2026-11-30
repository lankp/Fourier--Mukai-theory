/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChange.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree

/-!
# Tagged AxiomMath inputs of `Spaces/Elliptic/` (GL26 §11)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11
(`sec:autoequivalence`).  Conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2,
`results/STACKS_POLICY.md`): each input is a `Prop` whose statement is the AxiomMath statement
verbatim, discharged in `SpacesVerified` by the AxiomMath declaration named in its docstring.

| input | Stacks | AxiomMath declaration | AxiomMath file |
|---|---|---|---|
| `PullUnitCompInput` | 0D6D at `𝒪[0]` | `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp` | `Spaces/SmallEtaleDerivedPullbackUnitComp.lean` |

(path relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

The other AxiomMath results used by `Spaces/Elliptic/` are either inputs already present (Stacks
08IR, `Mates.Tag08IRInput`; symmetry of 08IP, `Mates.TorIndependentSymmInput`; flatness of an
identity, `Statements.IsFlatIdInput`), or theorems inside the `Spaces` import closure, used
directly (Stacks 0CTQ, `AlgebraicGeometry.Space.torIndependent_baseChange_product_of_isFlat`).

The module of `PullUnitCompInput` is outside the import closure of `Spaces` (3 258 modules more,
with `MilnorPatching.Relative`).  Its statement mentions only `smallEtaleDerivedModulePullback`,
`smallEtaleDerivedModulePullbackUnitIso` (both in the closure; the second in
`Spaces/SmallEtaleDerivedPullbackLocallyFree.lean`, imported here) and
`smallEtaleDerivedModulePullbackCompIso`, written out by its body `BaseChange.moduleCompIso`
(`Spaces/BaseChange/Inputs.lean`).

**Spelling.**  As in `Spaces/BaseChange/Inputs.lean`: the statement is elaborated in the instance
environment of `Spaces` (`SheafOfModules.instAbelian`), and `pull` stands for
`smallEtaleDerivedModulePullback B S hS`, of which it is an abbreviation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The identifications `L(-)^*(𝒪[0]) ≅ 𝒪[0]` are compatible with composition** (Stacks 0D6D
at the structure sheaf): for `f : X ⟶ Y` and `g : Y ⟶ Z`, the composition isomorphism
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` at `𝒪_Z[0]` followed by `L(f ≫ g)^*𝒪_Z[0] ≅ 𝒪_X[0]` is `Lf^*` of
`Lg^*𝒪_Z[0] ≅ 𝒪_Y[0]` followed by `Lf^*𝒪_Y[0] ≅ 𝒪_X[0]`.  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`
(`Spaces/SmallEtaleDerivedPullbackUnitComp.lean`), verbatim, with
`smallEtaleDerivedModulePullbackCompIso B S hS f g` written out by its body `moduleCompIso f g`. -/
def PullUnitCompInput : Prop :=
  ∀ {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
    (moduleCompIso f g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z))) ≫
      (smallEtaleDerivedModulePullbackUnitIso (f ≫ g)).hom =
    (smallEtaleDerivedModulePullback B S hS f).map (smallEtaleDerivedModulePullbackUnitIso g).hom ≫
      (smallEtaleDerivedModulePullbackUnitIso f).hom

end RelativeFM.Spaces.Elliptic
