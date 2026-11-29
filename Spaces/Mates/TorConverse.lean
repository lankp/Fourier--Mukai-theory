/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Mates.TorCharts
import Spaces.Mates.ThetaPasting
import Spaces.Kernels.Basic
import Spaces.Supported.CompactGeneration

/-!
# GL26 Lemma 7.20, (1) ⟹ (3): the two open steps, stated

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`),
(1) ⟹ (3): if the `^*`-`_*` base change map `θ_□` of a fibered square of quasi-compact
quasi-separated algebraic spaces is invertible, the square is Tor independent.  **Not proved.**
GL26's proof reduces to a fibered square of affine schemes by étale charts and concludes with
Lipman's Lemma 3.10.3.1.  In the tree:

* the reduction steps through pasting: `PullPushData.isIso_theta_left_app_of_two_decompositions`
  (the cube with two decompositions, base change on the side of `Z`),
  `PullPushData.isIso_theta_vert_comp_app` (on the side of `Z'`) and
  `PullPushData.theta_horiz_comp` (on the side of `X`, GL26 Remark `rem:hor_pasting_bc2`), in
  `Spaces/Mates/ThetaPasting.lean`; Lemma 7.19 and Stacks 08IR for the étale and flat faces
  (`Spaces/Mates/BaseChange.lean`);
* the passage from rings back to spaces: `torIndep_of_affine_chart_diagram`
  (`Spaces/Mates/TorCharts.lean`, Stacks 0FXV and 08IQ (4) ⟹ (1)).

The two steps not available are stated here as targets (CLAUDE.md, hard rule 1: a target not yet
proved is a `def …Statement : Prop`):

* `EssentialDensityStatement`: **Lank 2026c, Proposition 1.4**, as used in GL26's proof (the
  footnote on Stacks 03KR and Lemma 2.3 (3)): for `s : Y ⟶ X` separated and étale, every
  `F ∈ D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)` (namely `E = Rs_*F`: the diagonal
  of `s` is open and closed, AxiomMath's `exists_diagonalComplement_decomposition`, and
  `Ls^*Rs_*F ≅ Rpr₁_* Lpr₂^*F` by flat base change).  In neither AxiomMath nor the tree; to be
  proved.
* `AffineLipmanStatement`: **the affine case** (Lipman, Lemma 3.10.3.1): for affine `U₀ → W₀ ← V₀`
  in the site and the fibered square of the represented spaces, `θ` invertible at `𝒪_{U₀}`
  implies `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`.  Its proof needs AxiomMath's affine
  dictionary (`AffineQuasicoherentDerivedBaseChange`, `AffineQuasicoherentDerivedEquivalence`),
  whose import closure contains `MilnorPatching.Relative`: work for `SpacesVerified`
  (brief `results/swarm/wave14/gl26-lemma720-affine-lipman.md`).

Both statements are about the data of Lemma 2.13 (`Mates.lemma_2_13`, inputs 08F4, 08FA (1)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u})) (h08F4 : Tag08F4Input B S hS)
  (h08FA : Tag08FAInput B S hS)

/-- **Lank 2026c, Proposition 1.4** (statement only; module docstring): for a separated étale
morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, every object `F` of
`D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)`; in particular `Ls^*` is essentially
dense in the sense of GL26 Lemma 2.3 (3) (`RelativeFM.EssentiallyDense₀`). -/
def EssentialDensityStatement : Prop :=
  ∀ {Y X : Sp B S hS hZ} (s : Y ⟶ X), IsEtale B S hS s.hom.hom → IsSeparated B S hS s.hom.hom →
    ∀ F : (lemma_2_13 hZ h08F4 h08FA).obj Y, ∃ E : (lemma_2_13 hZ h08F4 h08FA).obj X,
      Nonempty (Retract F (((lemma_2_13 hZ h08F4 h08FA).pull s).obj E))

/-- `𝒪_X` as an object of `D_qc(X)` (the value of Lemma 2.13 at `X`). -/
abbrev structureQc (X : Sp B S hS hZ) : (lemma_2_13 hZ h08F4 h08FA).obj X :=
  ⟨Kernels.structureObj X.obj, Kernels.Dqc_structureObj X.obj⟩

/-- **The affine case of Lemma 7.20, (1) ⟹ (3)** (Lipman, Lemma 3.10.3.1; statement only,
module docstring): let `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀` be morphisms of affine objects of the site,
`U, V, W` the represented spaces (quasi-compact and quasi-separated) and
```
X' --q'--> U
 |p'        | uw
 v          v
 V  --vw--> W
```
a fibered square of quasi-compact quasi-separated algebraic spaces.  If the base change map
`θ : L(vw)^* R(uw)_* ⟶ Rp'_* L(q')^*` is invertible at `𝒪_U`, then
`Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`. -/
def AffineLipmanStatement : Prop :=
  ∀ {U₀ V₀ W₀ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)]
    (uw : U₀ ⟶ W₀) (vw : V₀ ⟶ W₀)
    (hU : IsQcqs hZ (Supported.representedSpace U₀))
    (hV : IsQcqs hZ (Supported.representedSpace V₀))
    (hW : IsQcqs hZ (Supported.representedSpace W₀)) {X' : Sp B S hS hZ}
    (p' : X' ⟶ ⟨Supported.representedSpace V₀, hV⟩)
    (q' : X' ⟶ ⟨Supported.representedSpace U₀, hU⟩)
    (sq : IsPullback q'.hom p'.hom
      (ObjectProperty.homMk (yoneda.map uw) :
        Supported.representedSpace U₀ ⟶ Supported.representedSpace W₀)
      (ObjectProperty.homMk (yoneda.map vw) :
        Supported.representedSpace V₀ ⟶ Supported.representedSpace W₀)),
    IsIso (((lemma_2_13 hZ h08F4 h08FA).theta
      (p := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map uw)) :
        (⟨Supported.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace W₀, hW⟩))
      (q := (ObjectProperty.homMk (ObjectProperty.homMk (yoneda.map vw)) :
        (⟨Supported.representedSpace V₀, hV⟩ : Sp B S hS hZ) ⟶ ⟨Supported.representedSpace W₀, hW⟩))
      (commSq_of_isPullback sq)).app (structureQc hZ h08F4 h08FA _)) →
    letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) :=
      (((BigFppfOver.toScheme B S hS).map uw).appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Algebra Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤) :=
      (((BigFppfOver.toScheme B S hS).map vw).appLE ⊤ ⊤ le_top).hom.toAlgebra
    Algebra.TorIndependent Γ((BigFppfOver.toScheme B S hS).obj W₀, ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U₀, ⊤) Γ((BigFppfOver.toScheme B S hS).obj V₀, ⊤)

end RelativeFM.Spaces.Mates
