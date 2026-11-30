/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.DescentAscent.Proposition1012

/-!
# GL26 Proposition 10.11 (1): the statement

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

`DescentAscent.Proposition1011OneStatement`: Proposition 10.11 (`prop:descent`), part (1)
(`prop:descent1`).  The definition is that of `Spaces/DescentAscent/Proposition1011.lean` (branch
`wave14/gl26-section10`, where it is proved from Corollary 9.4), under the same name and with the
same text; this copy is removed, and the import replaced, when that module is on the integration
branch.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.DescentAscent

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`).  In Setup 2.20 with `t`
quasi-affine and faithfully flat (`S'`, `T` Noetherian, `f_i` proper flat), let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  If
`Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an equivalence (`equiv = true`), on
`D^b_coh`, then so is `Φ_K`. -/
def Proposition1011OneStatement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S'),
    IsNoetherianSpace hZ S' → IsNoetherianSpace hZ T →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    IsQuasiAffineHom t → IsFlatHom t → IsSurjective B S hS t.hom →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ equiv : Bool, FFOrEquivOn equiv (DbCoh _) (DbCoh _) (fibreTransform f₁ f₂ t K) →
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)

end RelativeFM.Spaces.DescentAscent
