/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Mates.Inputs

/-!
# Tagged AxiomMath inputs for GL26 §9 (base change of relative duals)

Conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each
input is a `Prop` whose statement is the AxiomMath statement verbatim, discharged in
`SpacesVerified` by the AxiomMath declaration named in its docstring.

| input | Stacks | AxiomMath declaration | AxiomMath file |
|---|---|---|---|
| `PullTensorCompInput` | 07A4 with 0D6D (the isomorphism of 07A4 is compatible with composition) | `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp` | `Spaces/SmallEtaleDerivedPullbackTensorComp.lean` |

(path relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  The import
closure of that module contains `MilnorPatching.Relative` (through
`AlgebraicGeometry.Descent.ModuleBaseChange`), so it is outside the `Spaces` import list.

**Spelling.**  As in `Spaces/BaseChange/Inputs.lean`: AxiomMath's
`smallEtaleDerivedModulePullbackCompIso B S hS f g`, whose module is outside the closure, is written
out by its body `BaseChange.moduleCompIso f g` (checked there to agree by `rfl`); the statement is
elaborated in the instance environment of `Spaces`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 07A4 is compatible with composition** (with the composition isomorphisms of Stacks
0D6D), for morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` of algebraic spaces: the compositor
`c : Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` carries the isomorphism of 07A4 for `f ≫ g` to `Lf^*` of the one
for `g`, followed by the one for `f` and `c` in each tensor factor.  In the language of
`Spaces/Mates/MonoidalPull.lean`: `c` is compatible with the comparison morphisms `δ` of the
monoidal functors `Lg^* ⋙ Lf^*` and `L(f ≫ g)^*` (`isMonoidal_moduleCompIso_hom`).  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`
(`Spaces/SmallEtaleDerivedPullbackTensorComp.lean`), verbatim, with
`smallEtaleDerivedModulePullbackCompIso B S hS f g` written out by its body
`BaseChange.moduleCompIso f g`. -/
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

end RelativeFM.Spaces.BaseChangeAdjoints
