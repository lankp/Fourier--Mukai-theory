/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Spaces.Dbcoh.TorIndependent
import FourierMukai.Tags.Attribute

/-!
# GL26 Lemma 12.7: the faces of the cube over a point are tor-independent squares

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12.2
(`sec:loci__weak_approx`), over algebraic spaces.

**Lemma 12.7** (`lem:residue_cube_tor_independent`): let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms, and for `p ∈ |S|` let `t_p : Spec κ(p) ⟶ S` be the canonical
morphism.  If `f₁` and `f₂` are flat, then each face of the cube of `t_p` is a tor-independent
square.  The same holds for the cube obtained by base change along any representative
`Spec(k) ⟶ S` of `p`.

## Main results

* `isTorIndependentSquare_residueCube`: Lemma 12.7 with the hypotheses of §12.2, for every
  representative of `p`.
* `isTorIndependentSquare_representativeCube`: the same without `S` Noetherian and `f_i` proper.

## Implementation notes

GL26's proof: this is a special case of Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`,
`Dbcoh.lemma_6_10`), for the cube of a representative of `p`; so is the Lean proof.

The canonical morphism `t_p : Spec κ(p) ⟶ S` from the residue field of `p` (Stacks 0EMV) is not
formalized (neither here nor in AxiomMath).  The statement is therefore made for every
representative `t : Spec k ⟶ S` of `p` (the second sentence of the lemma); the first sentence is
its case `t = t_p`, `t_p` being a representative of `p`.

Input: `Mates.TorIndependentOfFlatInput`, as for Lemma 6.10.

## Tags

tor independence, base change, fibre of a point
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Locus

open RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.7** (`lem:residue_cube_tor_independent`), for any representative of a point and
without the setting of §12.2: for flat `f_i : Y_i ⟶ S'` and a representative `t : Spec k ⟶ S'`
of a point, each face of the cube of `t` is a tor-independent square.  With
`g_i = pullback.snd f_i t`, `t_i = pullback.fst f_i t` and `t' = cubeMap f₁ f₂ t`, the faces are,
in this order: `Y₁ ×_S Y₂` over `f₁`, `f₂`; the top face over `g₁`, `g₂`; `Y₁ ×_S Spec k` over
`f₁`, `t`; `Y₂ ×_S Spec k` over `f₂`, `t`; the face over `Y₁` through `t'`; the face over `Y₂`
through `t'`.  Lemma 6.10 at `t`. -/
@[paper GL26 "lem:residue_cube_tor_independent" "without S Noetherian and f_i proper"]
theorem isTorIndependentSquare_representativeCube (htor : Mates.TorIndependentOfFlatInput B S hS)
    (hf₁ : IsFlatHom f₁) (hf₂ : IsFlatHom f₂) (x : Representative S') :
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

/-- **Lemma 12.7** (`lem:residue_cube_tor_independent`).  Let `S'` be a Noetherian algebraic
space, `f_i : Y_i ⟶ S'` proper morphisms of algebraic spaces and `p ∈ |S'|`.  If `f₁` and `f₂`
are flat, then for every representative `t : Spec k ⟶ S'` of `p` (in particular for the
canonical `t_p : Spec κ(p) ⟶ S'`) each face of the cube obtained by base change along `t` is a
tor-independent square (the faces in the order of `isTorIndependentSquare_representativeCube`).
A special case of Lemma 6.10. -/
@[paper GL26 "lem:residue_cube_tor_independent"]
theorem isTorIndependentSquare_residueCube (htor : Mates.TorIndependentOfFlatInput B S hS)
    (hZ : B.Contains (⊤_ Scheme.{u})) (_hS' : IsNoetherianSpace hZ S')
    (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂) (hfl₁ : IsFlatHom f₁) (hfl₂ : IsFlatHom f₂)
    (p : Pts S') (x : Representative S') (_hx : x.Represents p) :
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
  isTorIndependentSquare_representativeCube f₁ f₂ htor hfl₁ hfl₂ x

end RelativeFM.Spaces.Locus
