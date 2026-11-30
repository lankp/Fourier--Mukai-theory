/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces.BaseChangeAdjoints.Transform
import Spaces.Properness.Lemma57
import Spaces.Dbcoh.Coherent
import Spaces.Kernels.Basic

/-!
# GL26 Corollary 9.4: the right adjoint of `Φ_K` restricts to `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

**Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): in
Setup 2.20 with `t = 1_S`, let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect over
each `Y_i`, and let `Φ_{K'}` be the right adjoint of `Φ_K` on `D_qc` (Proposition 9.3).  Then
`Φ_{K'}` restricts to `D^b_coh`; in particular `Φ_K` and `Φ_{K'}` form an adjoint pair on
`D^b_coh`.

## What is proved

* `Corollary94Statement`: the statement.  It renders "`Φ_{K'}(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`" for
  **every** right adjoint `R` of **every** functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K`
  on `D_qc` (`F ⋙ ι ≅ ι ⋙ Φ_K`).  Right adjoints are unique up to isomorphism and `D^b_coh` is
  closed under isomorphisms, so this is GL26's statement about the right adjoint `Φ_{K'}` of
  Proposition 9.3, without naming the kernel `K' = 𝐑𝓗om(K, (f'₁)^!𝒪_{Y₂})`.  The "in particular"
  clause is formal (an adjunction restricts to full subcategories preserved by both functors) and
  is not rendered.
* `Proposition93KernelStatement`: the "in particular" clause of **Proposition 9.3**
  (`prop:right_adjoint_pullback`) at `t = 1`: `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` is bounded and
  pseudo-coherent.  GL26 derives it from Lemma 5.15 (`lem:upper_shriek_coherent_cohomology`,
  open here) and `lem:quasi-perfect_bounded`; it is a premise.
* **Not yet proved: Corollary 9.4** from Theorem 1.3 (`theorem_1_3Statement`, (3) ⇒ (1), open:
  Proposition 6.2 "⇐") and `Proposition93KernelStatement`.  The route (GL26's proof) is:
  1. `K` is `f'₁`-quasi-perfect (Lemma 5.7), so Proposition 5.12 at `G = 𝒪` identifies the right
     adjoint of `Φ_K` with `A ↦ R(f'₂)_*(K' ⊗^L L(f'₁)^*A)` (`transformAdjOfIso`; Lemma 9.2 is
     not needed at `t = 1`);
  2. `K'` is `f'₁`-quasi-perfect by Lemma 5.10 (Ballard), hence `f'₁`-perfect by Theorem 1.3,
     `K'` being pseudo-coherent (`Proposition93KernelStatement`);
  3. so `K' ⊗^L L(f'₁)^*A ∈ D^b_coh(Y₁ ×_S Y₂)` for `A ∈ D^b_coh(Y₂)` (relative perfectness and
     Stacks 09J9), and `R(f'₂)_*` preserves `D^b_coh` (`f'₂` proper, Stacks 08GK): the
     proof of Proposition 6.8, (1) ⇒ (2), for the transform from `Y₂` to `Y₁`.

  Obstacles found: step 2 needs `𝒪_{Y₂} ∈ Perf(Y₂)` (the hypothesis `P ∈ Perf` of Lemma 5.10), which
  is AxiomMath's `RingedSite.isPerfect_derivedStructureSheaf`
  (`StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/StructureSheafPerfect.lean`, outside the
  import list, for AxiomMath's model ringed site: a tagged input or a transport along
  `smallEtaleModelDerivedEquivalence` is needed), and the identification of `qcHom adjZ K` with the
  sheaf `R𝓗om(K, -)` of Lemma 5.10 on `D^+_qc` (Lemma 2.11, `lemma_2_11_of_mem`).
* Helpers used here and by Lemma 10.9: `D^b_coh` is closed under isomorphisms and lies in `D_qc`;
  the projections of `Y₁ ×_S Y₂` are quasi-compact quasi-separated morphisms of qcqs spaces.

## Rendering

`f^!` is written `f^×` (`f'₁` is proper; Lemma 2.22, as in GL26's proof of Proposition 9.3).
`𝐑𝓗om(K, -)` is `qcHom adjZ K` for a coherator `adjZ` of `Y₁ ×_S Y₂` (Lemma 2.11);
`Proposition93KernelStatement` quantifies over the coherator.

## Inputs

None: the statements and helpers here use no AxiomMath theorem.  The proof outlined above will use
those of Proposition 5.12, Lemma 5.10, Lemma 5.7 (with `h312`) and of Proposition 6.8.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Properness RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`).  Let
`S'` be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper and flat (Setup 2.20 with
`t = 1_{S'}`), and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudocoherent and relatively perfect over each `Y_i`.
For every functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc` and every right adjoint
`R` of `F`, `R(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`.  (Module docstring: `R ≅ Φ_{K'}` by Proposition 9.3.) -/
def Corollary94Statement (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : D B S hS (pullback f₁ f₂), Dqc _ K → IsPseudoCoherent _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
      ∀ (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
        (_ : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
        (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory) (_ : F ⊣ R)
        (A : (Dqc Y₂).FullSubcategory), DbCoh Y₂ A.obj → DbCoh Y₁ (R.obj A).obj

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Helpers -/

section Helpers

variable {X : AlgebraicSpaces B S hS}

/-- `D^b_coh(X)` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_dbCoh : (DbCoh X).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨Perfectness.dbqc_of_iso e h.1, isPseudoCoherent_of_iso e h.2⟩⟩

/-- `D^b_coh(X) ⊆ D_qc(X)`. -/
theorem dbCoh_le_dqc : DbCoh X ≤ Dqc X := fun _ h => h.1.2

variable {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
  {f₂ : Y₂ ⟶ S'}

variable (hZ f₁ f₂) in
/-- The projections of `Y₁ ×_{S'} Y₂` are quasi-compact and quasi-separated morphisms of
quasi-compact quasi-separated spaces when `f₁`, `f₂` are proper and the spaces Noetherian. -/
theorem isQcqsHom_fst (hY₁ : IsNoetherianSpace hZ Y₁) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₂ : IsProperHom f₂) : IsQcqsHom hZ (pullback.fst f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₁.2.1, isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    isQuasiSeparated_of_isProper (isProperHom_fst hf₂)⟩

variable (hZ f₁ f₂) in
/-- The second projection, as `isQcqsHom_fst`. -/
theorem isQcqsHom_snd (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) : IsQcqsHom hZ (pullback.snd f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₂.2.1, isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    isQuasiSeparated_of_isProper (isProperHom_snd hf₁)⟩

/-- `f`-quasi-perfectness is invariant under isomorphism. -/
theorem isQuasiPerfect_of_iso {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} {E E' : D B S hS Y}
    (e : E ≅ E') (h : IsQuasiPerfect f E) : IsQuasiPerfect f E' := by
  have : (Dqc Y).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y
  refine ⟨(Dqc Y).prop_of_iso e h.1, fun P hP => RingedSite.IsPerfect.of_iso _ (h.2 P hP) ?_⟩
  exact (push f).mapIso (((tensor Y).flip.obj P).mapIso e)

end Helpers

/-! ### Proposition 9.3, "in particular", at `t = 1` -/

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), **"in particular" clause, at `t = 1`**: in
Setup 2.20 (`S'` Noetherian, `f_i` proper flat), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and
relatively perfect over `Y₂`, the kernel `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` of the right adjoint of
`Φ_K` is bounded and pseudo-coherent.  `𝐑𝓗om` is `qcHom adjZ` for any coherator `adjZ` (Lemma
2.11); `f'₁ = pullback.snd f₁ f₂`.  GL26: from Lemma 5.15 and `lem:quasi-perfect_bounded`. -/
def Proposition93KernelStatement (h08FA : Tag08FAInput B S hS) (h0E55 : Tag0E55Input B S hS) :
    Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S'),
    IsNoetherianSpace hZ S' →
    IsProperHom f₁ → IsFlatHom f₁ → IsProperHom f₂ → IsFlatHom f₂ →
    ∀ K : (Dqc (pullback f₁ f₂)).FullSubcategory, IsPseudoCoherent _ K.obj →
      IsRelPerfOverSnd f₁ f₂ K.obj →
      ∀ (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
        {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
        (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q),
        Dbqc _ ((qcHom adjZ K).obj
            ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
              (QuasiPerfectRest.structureQcObj Y₂))).obj ∧
          IsPseudoCoherent _ ((qcHom adjZ K).obj
            ((upperTimes h08FA h0E55 (pullback.snd f₁ f₂) hp).obj
              (QuasiPerfectRest.structureQcObj Y₂))).obj

end RelativeFM.Spaces.BaseChangeAdjoints
