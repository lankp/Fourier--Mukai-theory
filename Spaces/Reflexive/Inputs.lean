/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Reflexive.Basic

/-!
# Tagged AxiomMath inputs for GL26 §8 (derived reflexivity)

Conventions of `Spaces/AxiomMathInputs.lean` (CLAUDE.md rule 2, `results/STACKS_POLICY.md`): each
input is a `Prop` whose statement is the AxiomMath statement verbatim, discharged in
`SpacesVerified` by the AxiomMath declaration named in its docstring.

| input | Stacks | AxiomMath declaration | AxiomMath file |
|---|---|---|---|
| `EtalePullbackSheafHomInput` | 08JB via 04LX (GL26's citation) | `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale` | `Spaces/SmallEtaleDerivedPullbackSheafHomMapEtaleIso.lean` |
| `PullTensorBraidingInput` | 07A4, 0FPT | `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding` | `Spaces/AffineChartwiseBaseChangeTensorRight.lean` |

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  Both modules
have `MilnorPatching.Relative` in their import closure, so they are outside the `Spaces` import
list; their statements only use names of the closure, except for
`Stacks.SheafOfModules.DerivedTensorProduct.braiding`, which is written by its body
(`derivedTensorBraiding` below; its module `CategoryTheory/Sites/Cohomology/DerivedTensor/
Braiding.lean` is outside the list as well).

**Spelling.**  As in `Spaces/InternalHom/Inputs.lean`, the statements are elaborated in the
instance environment of `Spaces`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The commutativity constraint `K ⊗^L L ≅ L ⊗^L K` of the derived tensor product of an
algebraic space (Stacks 0FPT): verbatim the body of AxiomMath's
`Stacks.SheafOfModules.DerivedTensorProduct.braiding (smallEtaleDerivedTensorProduct B S hS X)`
(`CategoryTheory/Sites/Cohomology/DerivedTensor/Braiding.lean`, outside the import list).  It is
the component of `Spaces.tensorBraiding` (`derivedTensorBraiding_hom`). -/
def derivedTensorBraiding (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedTensorProduct B S hS X).tensor.obj K).obj L ≅
      ((smallEtaleDerivedTensorProduct B S hS X).tensor.obj L).obj K :=
  (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app K).app L).symm ≪≫
    @BraidedCategory.braiding _ _
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
        (smallEtaleRingedSite B S hS X.1 X.2).O)
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
        (smallEtaleRingedSite B S hS X.1 X.2).O).toBraidedCategory K L ≪≫
    ((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app L).app K

variable {B S hS} in
/-- `derivedTensorBraiding` is the symmetry `braid` of `Spaces/Reflexive/Basic.lean`
(the component of `Spaces.tensorBraiding`). -/
theorem derivedTensorBraiding_hom {X : AlgebraicSpaces B S hS} (K L : D B S hS X) :
    (derivedTensorBraiding B S hS X K L).hom = (braid K L).hom :=
  rfl

/-- **Stacks 08JB via 04LX** (GL26's citation in Lemma 8.3): for an étale morphism `a : X' ⟶ X`
of algebraic spaces, the map `La^*R𝓗om(M, K) ⟶ R𝓗om(La^*M, La^*K)` of Stacks 08I3 is an
isomorphism for all `M, K`.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`
(`Spaces/SmallEtaleDerivedPullbackSheafHomMapEtaleIso.lean`), verbatim. -/
def EtalePullbackSheafHomInput : Prop :=
  ∀ {X X' : AlgebraicSpaces B S hS} (a : X' ⟶ X) (_ha : IsEtale B S hS a.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))),
    IsIso (smallEtaleDerivedPullbackSheafHomMap a M K)

/-- **Stacks 07A4 and 0FPT**: the isomorphism `Lg^*(A ⊗^L A') ≅ Lg^*A ⊗^L Lg^*A'` is compatible
with the commutativity constraints.  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`
(`Spaces/AffineChartwiseBaseChangeTensorRight.lean`), verbatim, with
`(smallEtaleDerivedTensorProduct B S hS X).braiding` written by its body `derivedTensorBraiding`. -/
def PullTensorBraidingInput : Prop :=
  ∀ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (A A' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))),
    (smallEtaleDerivedModulePullback B S hS g).map (derivedTensorBraiding B S hS X A A').hom ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (A', A) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (A, A') ≫
        (derivedTensorBraiding B S hS X' ((smallEtaleDerivedModulePullback B S hS g).obj A)
          ((smallEtaleDerivedModulePullback B S hS g).obj A')).hom

end RelativeFM.Spaces.Reflexive
