/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import Spaces
import SpacesVerified.BaseChange
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.Statements
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp

/-!
# GL26 Lemmas 7.19, 7.20, 7.21 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), §7.2.  The four tagged inputs of `Spaces/Mates/Inputs.lean` are
discharged by the AxiomMath declarations they name:

| input | Stacks | discharge | AxiomMath declaration |
|---|---|---|---|
| `Tag08IRInput` | 08IR | `tag08IR` | `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` |
| `TorIndependentOfFlatInput` | (cf. 08IP) | `torIndependentOfFlat` | `torIndependent_of_isFlat_left` |
| `TorIndependentSymmInput` | (08IP is symmetric) | `torIndependentSymm` | `TorIndependent.symm` |
| `TorIndependentCompRightInput` | (cf. 08IQ) | `torIndependentCompRight` | `torIndependent_comp_right_of_isPullback` |

With them and the discharges of 08F4, 08FA (`SpacesVerified/Discharge.lean`), 0D6D
(`compIsoAgree`, `SpacesVerified/BaseChange.lean`) and 0E55 (`SpacesVerified/Duality.lean`), the
results of `Spaces/Mates/BaseChange.lean` hold with no hypothesis beyond GL26's:

* **Lemma 7.19** (`lem:etale_presen_bc`): `lemma_7_19_unconditional`
  (and the flat case `isIso_theta_of_isFlat_unconditional`);
* **Lemma 7.20** (`lem:characterize_tor-independence`), (3) ⇒ (1), (1) ⇔ (2),
  (3) ⇒ (2): `lemma_7_20_three_imp_one_unconditional`, `lemma_7_20_one_iff_two_unconditional`,
  `lemma_7_20_three_imp_two_unconditional`;
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`; parts `lem:tor-independence_pastes`,
  `lem:upper_star_upper_cross_pastes_horizontally`): `lemma_7_21_one_unconditional`,
  `lemma_7_21_two_unconditional`, `lemma_7_21_unconditional`.

The statements are those of `Spaces/Mates/BaseChange.lean` (the squares are fibered, as there);
Lemma 7.20, (1) ⇒ (3) is not covered.  Non-vacuity (CLAUDE.md step 5): the identity squares of
`Spaces/Mates/NonVacuity.lean` satisfy all hypotheses (`lemma_7_19_id_unconditional`,
`lemma_7_20_id_unconditional`, `lemma_7_21_id_unconditional`), and `Sp` is not empty over an affine
locally Noetherian base (`nonempty_sp_unconditional`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Inputs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR**, proved: for a fibered Tor independent square of algebraic spaces with `f`
quasi-compact quasi-separated, the base change map is invertible on `D_qc`
(AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`). -/
theorem tag08IR : Mates.Tag08IRInput B S hS := by
  intro X Y X' Y' f g f' g' sq hfqc hfqs hTor E hE
  exact isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS (sq := sq) (hfqc := hfqc)
    (hfqs := hfqs) (hTor := hTor) (E := E) (hE := hE)

/-- **A flat morphism is Tor independent of every morphism** (cf. Stacks 08IP), proved
(AxiomMath's `torIndependent_of_isFlat_left`). -/
theorem torIndependentOfFlat : Mates.TorIndependentOfFlatInput B S hS := by
  intro X Y' Y f g hf
  exact torIndependent_of_isFlat_left f g hf

/-- **Tor independence is symmetric** (Stacks 08IP), proved (AxiomMath's
`TorIndependent.symm`). -/
theorem torIndependentSymm : Mates.TorIndependentSymmInput B S hS := by
  intro F G H hF hG hH f g h
  exact TorIndependent.symm B S hS h

variable {B S hS} in
/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first claim, unconditional: a
fibered square of algebraic spaces in which one of the two morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y`
to its corner is flat is Tor independent (AxiomMath's `torIndependent_of_isFlat_left` and
`TorIndependent.symm`, Stacks 08IP). -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(first claim)"]
theorem torIndependent_of_isFlat_or_isFlat {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (h : IsFlat B S hS f.hom ∨ IsFlat B S hS g.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom :=
  h.elim (torIndependent_of_isFlat_left f g) fun hg =>
    TorIndependent.symm B S hS (torIndependent_of_isFlat_left g f hg)

/-- **Tor independence along a horizontal composition of fibered squares** (cf. Stacks 08IQ),
proved (AxiomMath's `torIndependent_comp_right_of_isPullback`). -/
theorem torIndependentCompRight : Mates.TorIndependentCompRightInput B S hS := by
  intro X Y Y' Y'' X' f h h' g f' sq hfh hf'h'
  exact torIndependent_comp_right_of_isPullback B S hS f h h' g f' sq hfh hf'h'

end Inputs

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (3) ⇒ (1)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism (`Spaces.Mates.lemma_7_20_three_imp_one` with its inputs proved). -/
theorem lemma_7_20_three_imp_one_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq)) :=
  lemma_7_20_three_imp_one (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) sq hTor

/-- **Lemma 7.19** (`lem:etale_presen_bc`), unconditional: for a
fibered square of quasi-compact quasi-separated algebraic spaces with `q` étale, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism (`Spaces.Mates.lemma_7_19` with its inputs proved). -/
theorem lemma_7_19_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsEtale B S hS q.hom.hom) :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq)) :=
  lemma_7_19 (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS) sq hq

/-- **Lemma 7.19, flat case**, unconditional: as `lemma_7_19_unconditional`, with `q` flat
(`Spaces.Mates.isIso_theta_of_isFlat` with its inputs proved). -/
theorem isIso_theta_of_isFlat_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsFlat B S hS q.hom.hom) :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_isFlat (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS) sq hq

/-- **Lemma 7.20, (1) ⇔ (2)** (`lem:characterize_tor-independence`), unconditional: for a
commutative square of quasi-compact quasi-separated algebraic spaces, `θ_□` is an isomorphism iff
the `_*`-`^×` base change map `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` is one
(`Spaces.Mates.lemma_7_20_one_iff_two` with its inputs proved). -/
theorem lemma_7_20_one_iff_two_unconditional (sq : CommSq p' q' q p) :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sq) ↔
      IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).xi sq
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p')) :=
  lemma_7_20_one_iff_two (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sq

/-- **Lemma 7.20, (3) ⇒ (2)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, `ξ_□` is an
isomorphism (`Spaces.Mates.lemma_7_20_three_imp_two` with its inputs proved). -/
theorem lemma_7_20_three_imp_two_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).xi (commSq_of_isPullback sq)
      (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p)
      (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) p')) :=
  lemma_7_20_three_imp_two (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) sq hTor

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (1)** (`lem:tor-independence_pastes`), unconditional: if the two
squares of a horizontal pasting of algebraic spaces are fibered and Tor independent, so is the
outer rectangle (`Spaces.Mates.lemma_7_21_one` with its input proved). -/
theorem lemma_7_21_one_unconditional
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom :=
  lemma_7_21_one (torIndependentCompRight B S hS) sl sr hl hr

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), unconditional: for
commutative squares of quasi-compact quasi-separated algebraic spaces with invertible `^*`-`_*`
base change maps, `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` under the pseudofunctorial
identifications (`Spaces.Mates.lemma_7_21_two` with its inputs proved). -/
theorem lemma_7_21_two_unconditional (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sl)]
    [IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta sr)]
    [IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta (sl.vert_comp sr))] :
    (lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta (sl.vert_comp sr)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'') =
      whiskerLeft (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f)
          ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta sr
          (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
          (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'))
          ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g') ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pull h)
          ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta sl
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f')
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'')) ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp h' h).inv
          (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f'') :=
  lemma_7_21_two (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) sl sr

/-- **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`), unconditional: for a horizontal
pasting of two fibered Tor independent squares of quasi-compact quasi-separated algebraic spaces,
(1) the outer rectangle is fibered and Tor independent; (2) `θ_l`, `θ_r`, `θ_rect` are invertible
and `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` (`Spaces.Mates.lemma_7_21` with its inputs proved). -/
theorem lemma_7_21_unconditional
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    (IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom) ∧
      ∃ (_ : IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          (commSq_of_isPullback sl)))
        (_ : IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          (commSq_of_isPullback sr)))
        (_ : IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
          ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr)))),
        (lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta
            ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr))
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
            (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'') =
          whiskerLeft (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f)
              ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp g' g).hom ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta
              (commSq_of_isPullback sr)
              (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f)
              (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'))
              ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pull g') ≫
            (Functor.associator _ _ _).hom ≫
            whiskerLeft ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pull h)
              ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).beta (commSq_of_isPullback sl)
                (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f')
                (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) f'')) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).pullComp h' h).inv
              (upperTimes (tag08FA B S hS) (tag0E55 B S hS) f'') :=
  lemma_7_21 (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (tag08IR B S hS)
    (compIsoAgree B S hS) (torIndependentCompRight B S hS) sl sr hl hr

end Pasting

/-! ### Non-vacuity -/

/-- **`Sp` is not empty** over an affine, locally Noetherian base scheme (`Spaces.Mates.nonempty_sp`
with its input proved). -/
theorem nonempty_sp_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] : Nonempty (Sp B S hS hZ) :=
  nonempty_sp (affineQuasiSeparated B S hS) hZ

variable (X : Sp B S hS hZ)

/-- **Lemma 7.19 applies**, unconditional: the identity square on any object of `Sp`. -/
theorem lemma_7_19_id_unconditional :
    IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
      (commSq_of_isPullback (isPullback_id X))) :=
  lemma_7_19_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (torIndependentSymm B S hS)

/-- **Lemma 7.20 applies**, unconditional: for the identity square on any object of `Sp`, (3)
holds, hence (1) and (2). -/
theorem lemma_7_20_id_unconditional :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom ∧
      IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).theta
        (commSq_of_isPullback (isPullback_id X))) ∧
      IsIso ((lemma_2_13 hZ (tag08F4 B S hS) (tag08FA B S hS)).xi
        (commSq_of_isPullback (isPullback_id X))
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X))
        (upperTimesAdj (tag08F4 B S hS) (tag08FA B S hS) (tag0E55 B S hS) (𝟙 X))) :=
  lemma_7_20_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (tag0E55 B S hS)

/-- **Lemma 7.21 applies**, unconditional: the pasting of two identity squares on any object of
`Sp`. -/
theorem lemma_7_21_id_unconditional :
    IsPullback ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom ∧
      TorIndep (𝟙 X : X ⟶ X).hom ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom :=
  lemma_7_21_id X (tag08F4 B S hS) (tag08FA B S hS) (tag08IR B S hS) (compIsoAgree B S hS)
    (torIndependentOfFlat B S hS) (torIndependentCompRight B S hS) (tag0E55 B S hS)

end RelativeFM.SpacesVerified
