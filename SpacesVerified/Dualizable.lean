/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.BaseChange
import SpacesVerified.Duality
import SpacesVerified.InternalHom
import SpacesVerified.Lemma102
import SpacesVerified.Statements
import SpacesVerified.Supported
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseBaseChangeTensorRight
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# Perfect complexes are dualizable; `Lf^*` braided; GL26 Proposition 5.12 (I), unconditional

The two inputs of `Spaces/Mates/Inputs.lean` used by `Spaces/Mates/BraidedPull.lean`,
`Spaces/Mates/Dualizable.lean` and `Spaces/QuasiPerfectRest/Prop512Perfect.lean`, proved from
AxiomMath:

* `pullTensorBraiding : PullTensorBraidingInput` (Stacks 0FPT for `Lg^*`): AxiomMath's
  `smallEtaleDerivedPullbackTensorIso_braiding`;
* `tensorHomDiagonalPerfect : TensorHomDiagonalPerfectInput` (Stacks 0E4Q (1)): AxiomMath's
  `isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`;

and the forms of the results that use them with every input proved:

* `exactPairingDqc_unconditional`: a perfect `E ∈ D_qc(X)` is dualizable with dual
  `R𝓗om(E, 𝒪_X)` (Stacks 0FPV);
* `pullQcBraided_unconditional`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a braided functor;
* `prop_5_12_perfect_unconditional`: GL26 **Proposition 5.12**
  (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), part (I) of its
  proof, for perfect `B` (deviation as in `QuasiPerfectRest.prop_5_12_perfect`: the
  `f`-quasi-perfectness of `E` is not used).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Mates RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0FPT for `Lg^*`**, proved: AxiomMath's
`smallEtaleDerivedPullbackTensorIso_braiding`. -/
theorem pullTensorBraiding : PullTensorBraidingInput B S hS := by
  intro X X' g A A'
  exact smallEtaleDerivedPullbackTensorIso_braiding g A A'

/-- **Stacks 0E4Q (1)**, proved: AxiomMath's
`isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`. -/
theorem tensorHomDiagonalPerfect : TensorHomDiagonalPerfectInput B S hS := by
  intro X P M K hM
  exact isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect X P M K hM

variable {B S hS}

/-- **A perfect object of `D_qc(X)` is dualizable** (Stacks 0FPV), unconditional:
`Mates.exactPairingDqc` with its inputs proved. -/
def exactPairingDqc_unconditional {X : AlgebraicSpaces B S hS} (E : (Spaces.Dqc X).FullSubcategory)
    (hE : Spaces.Perf X E.obj) :
    @ExactPairing (Spaces.Dqc X).FullSubcategory _ (monoidalDqc X (tag08F5 B S hS)) E
      (dualQc (tag0A8A B S hS) E hE) :=
  exactPairingDqc (tensorHomDiagonalPerfect B S hS) (tag08F5 B S hS) (tag0A8A B S hS) E hE

/-- **`Lg^* : D_qc(X) ⥤ D_qc(X')` is braided**, unconditional: `Mates.pullQcBraided` with its
inputs proved. -/
def pullQcBraided_unconditional {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) :
    @Functor.Braided _ _ (monoidalDqc X (tag08F5 B S hS))
      (symmetricDqc X (tag08F5 B S hS)).toBraidedCategory _ _ (monoidalDqc X' (tag08F5 B S hS))
      (symmetricDqc X' (tag08F5 B S hS)).toBraidedCategory (Spaces.pullQc (tag08F4 B S hS) g) :=
  pullQcBraided (pullTensorAssoc B S hS) (pullTensorBraiding B S hS) (tag08F4 B S hS)
    (tag08F5 B S hS) g

/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, part (I) of its
proof), unconditional: `QuasiPerfectRest.prop_5_12_perfect` with its inputs proved.  For
`f : Y ⟶ X` with the hypotheses of Stacks 0E55, a coherator `adjY` of `Y`, `E ∈ D_qc(Y)` and
`G, K ∈ D_qc(X)` with `K` perfect, the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*K ⟶ 𝐑𝓗om(E, f^×(G ⊗^L K))` is an isomorphism. -/
theorem prop_5_12_perfect_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) (G₀ K : (Spaces.Dqc X).FullSubcategory) (hK : Spaces.Perf X K.obj) :
    IsIso (QuasiPerfectRest.tensorComparisonQc (pullTensorAssoc B S hS) (pullTensorBraiding B S hS)
      (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (tag08IN B S hS) f (tag0E55 B S hS) hf
      adjY E G₀ K) :=
  QuasiPerfectRest.prop_5_12_perfect (pullTensorAssoc B S hS) (pullTensorBraiding B S hS)
    (tag08F4 B S hS) (tag08F5 B S hS) (tag08FA B S hS) (tag08IN B S hS) f (tag0E55 B S hS)
    (tensorHomDiagonalPerfect B S hS) (tag0A8A B S hS) hf adjY E G₀ K hK

/-- **Non-vacuity of Proposition 5.12 for perfect `B`** (and of `exactPairingDqc_unconditional`),
unconditional: on an affine `X = h_{T₀}` with `f = 𝟙`, `IsQcqsHom` holds, a coherator exists and
`0 ∈ D_qc(X)` is perfect (`QuasiPerfectRest.prop_5_12_perfect_nonVacuity` with its inputs
proved). -/
theorem prop_5_12_perfect_nonVacuity_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
          (Spaces.Dqc (Supported.representedSpace T₀)).FullSubcategory,
        Nonempty ((Spaces.Dqc (Supported.representedSpace T₀)).ι ⊣ Q)) ∧
      Spaces.Perf (Supported.representedSpace T₀)
        (RelativeFM.Spaces.zeroQc (Supported.representedSpace T₀)).obj :=
  QuasiPerfectRest.prop_5_12_perfect_nonVacuity (affineQuasiSeparatedYoneda B S hS)
    (isQuasiCompactOfIsIso B S hS) (tag0CR4 B S hS) hZ T₀ hT₀

end RelativeFM.SpacesVerified
