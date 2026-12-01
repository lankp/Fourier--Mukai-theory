/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.Dbcoh.TorIndependent

/-!
# GL26 Lemma 12.7: the faces of the cube over a point are tor-independent squares

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.2
(`sec:loci__weak_approx`), over algebraic spaces.

**Lemma 12.7** (unlabelled in the manuscript; the lemma after the cube of §12.2): let `S` be a
Noetherian algebraic space, `f_i : Y_i ⟶ S` proper flat morphisms, and for `p ∈ |S|` let
`t_p : Spec κ(p) ⟶ S` be the canonical morphism.  Each face of the cube of `t_p` is a
tor-independent square.

This is Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`, `Dbcoh.lemma_6_10`) for the
cube of `t = t_p`, as GL26's proof (flatness of `f_i` and `g_i`) is the proof of Lemma 6.10.

The Lean statement is stronger (see the docstring of `lemma_12_7`): every representative of a
point, and only flatness of `f₁`, `f₂`.

Input: `Mates.TorIndependentOfFlatInput`, as for Lemma 6.10.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.7** (unlabelled; §12.2, `sec:loci__weak_approx`): for flat `f_i : Y_i ⟶ S` and a
representative `t : Spec k ⟶ S` of a point (GL26: `t_p : Spec κ(p) ⟶ S`), each face of the cube
of `t` is a tor-independent square.  With `g_i = pullback.snd f_i t`, `t_i = pullback.fst f_i t`
and `t' = cubeMap f₁ f₂ t`, the faces are, in this order: `Y₁ ×_S Y₂` over `f₁`, `f₂`; the top
face over `g₁`, `g₂`; `Y₁ ×_S Spec k` over `f₁`, `t`; `Y₂ ×_S Spec k` over `f₂`, `t`; the face
over `Y₁` through `t'`; the face over `Y₂` through `t'`.

The Lean statement is stronger than GL26's: it holds for every representative of a point, not
only the residue-field morphism `t_p`, and assumes only that `f_i` is flat (GL26 also assumes `S`
Noetherian and `f_i` proper, unused by the proof).  (The lemma has no TeX label, so this is not
in the `Deviation (…)` form that `scripts/deviations.py` keys by label.) -/
theorem lemma_12_7 (htor : Mates.TorIndependentOfFlatInput B S hS) (hf₁ : IsFlatHom f₁)
    (hf₂ : IsFlatHom f₂) (x : Representative S') :
    IsTorIndependentSquare (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) f₁ f₂ ∧
      IsTorIndependentSquare (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom))
        (pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) (pullback.snd f₁ x.hom)
        (pullback.snd f₂ x.hom) ∧
      IsTorIndependentSquare (pullback.fst f₁ x.hom) (pullback.snd f₁ x.hom) f₁ x.hom ∧
      IsTorIndependentSquare (pullback.fst f₂ x.hom) (pullback.snd f₂ x.hom) f₂ x.hom ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ x.hom)
        (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) (pullback.fst f₁ f₂)
        (pullback.fst f₁ x.hom) ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ x.hom)
        (pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) (pullback.snd f₁ f₂)
        (pullback.fst f₂ x.hom) :=
  lemma_6_10 htor hf₁ hf₂ x.hom

end RelativeFM.Spaces.Locus
