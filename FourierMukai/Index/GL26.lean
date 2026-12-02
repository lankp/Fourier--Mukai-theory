/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Prelim.AdjointEquivalenceBicategory
import FourierMukai.Prelim.Coproduct
import FourierMukai.Prelim.EssentiallyDense
import FourierMukai.Prelim.MatesDouble
import FourierMukai.Prelim.TransTwoCategory

/-!
# Paper index: GL26

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26;
`manuscripts/GL26/`).  This module is the index by paper number of the numbered results of GL26
that are proved in the library `FourierMukai` (Mathlib only): each entry is an `alias`, in the
namespace `GL26`, of the declaration that carries the result under its descriptive name.

```
/-- **Lemma 7.4** (`lem:morph_adj`): mates of adjoint morphisms are adjoint. -/
alias lemma_7_4 := RelativeFM.Bicategorical.<descriptive name>
```

## Rules for entries (`CLAUDE.md`, principle 7)

* One entry per numbered result, named by kind and number: `theorem_1_7`, `proposition_11_4`,
  `lemma_7_4`, `corollary_9_4`, `definition_7_13`, `remark_2_6`.  A result that is proved as
  several declarations has one entry per declaration, with a suffix naming the part
  (`lemma_7_20_one_iff_two`).  A definition of the paper is indexed in the same way (`alias`
  makes a definition for a definition and a theorem for a theorem).
* The docstring begins with the number and the TeX label, `**Lemma 7.4** (`lem:morph_adj`)`,
  checked against the manuscript, followed by one sentence stating the result.  The descriptive
  declaration keeps the number and the label in its own docstring, with the statement, the
  proof and every deviation from the paper; the entry does not repeat them.
* An entry points to the declaration that proves the result as the paper states it.  A result
  has one entry in the whole tree, in the library where that declaration is: the libraries
  `WeakApprox`, `Spaces` and `SpacesVerified` have their own modules `Index/GL26.lean` and
  `Index/LP26.lean`, with the same namespaces, so the same entry name cannot be used twice.
* An entry is not a second statement: its type is, by construction, the type of the
  declaration it names.  Pins (`StatementCheck*.lean`) stay on the descriptive names, and
  `results/COVERAGE.md` lists both names.
* Entries are added by the task that brings a directory to Mathlib's standards
  (`results/swarm/ORCHESTRATOR.md`, procedure 16), in the order of the paper, with the import of
  the module of the descriptive declaration.  Results of the literature are indexed in
  `FourierMukai/Index/Literature.lean`.

## Entries

* §2.1: Lemma 2.3, Lemma 2.5 (`FourierMukai/Prelim/`).  Lemma 2.4 is proved as stated in the
  library `Spaces` and indexed there.
* §7.1 (`sec:mates`): Lemma 7.2 to Lemma 7.11, in an arbitrary bicategory (`FourierMukai/Prelim/`).
  The results of §7.2 are proved as stated, for algebraic spaces, in the library `Spaces` and
  indexed there.
* Appendix B: Lemma B.2 to Lemma B.10; Appendix C: Lemma C.1 (`FourierMukai/Prelim/`).
-/

namespace GL26

/-! ### Section 2 -/

/-- **Lemma 2.3(1)** (`lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts`),
coproducts: if the components of a natural transformation between coproduct-preserving functors
are isomorphisms at each `A i`, its component at `∐ A` is an isomorphism. -/
alias lemma_2_3_one_coproduct := RelativeFM.isIso_app_coproduct

/-- **Lemma 2.3(1)** (`lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts`),
cofactors: if the component at `∐ A` is an isomorphism, so is each component at `A i`. -/
alias lemma_2_3_one_cofactor := RelativeFM.NatTrans.isIso_app_of_isIso_coproduct

/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`), triangulated part: the
objects where a trinatural transformation is an isomorphism form a triangulated subcategory. -/
alias lemma_2_3_two_triangulated := RelativeFM.Trinatural.isoLocus_isTriangulated

/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`), coproducts: that
subcategory is closed under the coproducts that the two functors preserve. -/
alias lemma_2_3_two_coproduct := RelativeFM.Trinatural.isIso_app_coprod

/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`), direct summands: that
subcategory is closed under direct summands. -/
alias lemma_2_3_two_summand := RelativeFM.Trinatural.isIso_app_of_isIso_app_biprod_left

/-- **Lemma 2.3(3)** (`lem:prewhiskering_by_ess_dense_reflects_isos`): prewhiskering by an
essentially dense triangulated functor reflects isomorphisms of trinatural transformations. -/
alias lemma_2_3_three := RelativeFM.Trinatural.isIso_iff_of_precomp_essentiallyDense₀

/-- **Lemma 2.5** (`lem:equivalence_or_fully_faithful_via_compacts`): an adjunction between
singly compactly generated triangulated categories whose left adjoint preserves compact objects
is an equivalence if and only if its restriction to compact objects is. -/
alias lemma_2_5 := RelativeFM.isEquivalence_iff_compactRestriction_isEquivalence

/-! ### Section 7.1 -/

/-- **Lemma 7.2(1)** (`lem:mates_bijection`): the square of Hom-bijections of two adjunctions
commutes. -/
alias lemma_7_2_one := RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂

/-- **Lemma 7.2(2)** (`lem:mates_bijection`): the mate bijection `α ↦ \overline{α}` (Mathlib's
`Bicategory.mateEquiv`) is the diagonal of the square of Lemma 7.2(1). -/
alias lemma_7_2_two := RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂

/-- **Lemma 7.2(2)** (`lem:mates_bijection`), the formula
`\overline{α} = (G'Kε) ∘ (G'αG) ∘ (η'HG)` for the right mate (Mathlib). -/
alias lemma_7_2_two_rightMate := CategoryTheory.Bicategory.mateEquiv_apply'

/-- **Lemma 7.2(2)** (`lem:mates_bijection`), the formula
`\overline{β} = (ε'KF) ∘ (F'βF) ∘ (F'Hη)` for the left mate (Mathlib). -/
alias lemma_7_2_two_leftMate := CategoryTheory.Bicategory.mateEquiv_symm_apply'

/-- **Definition 7.3(1)** (no TeX label; after `lem:mates_bijection`): mates, as the bijection
sending a 2-morphism to its right mate (Mathlib). -/
alias definition_7_3_mates := CategoryTheory.Bicategory.mateEquiv

/-- **Definition 7.3(2)** (no TeX label; after `lem:mates_bijection`): conjugate 2-morphisms, as
the bijection sending a 2-morphism to its right conjugate (Mathlib). -/
alias definition_7_3_conjugates := CategoryTheory.Bicategory.conjugateEquiv

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in a 2-category: `α` and `β` are mates if
and only if the counit square commutes, if and only if the unit square commutes. -/
alias lemma_7_4 := RelativeFM.Bicategorical.mateEquiv_eq_tfae

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3) ⇔ (4), for the 2-category of categories:
moreover (4), the ladder of Hom-sets commutes. -/
alias lemma_7_4_cat := RelativeFM.mate_eq_tfae

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`): the unit of an adjunction is the right mate of
the identity of the left adjoint. -/
alias remark_7_5_unit := RelativeFM.Bicategorical.mateEquiv_id_eq_unit

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`): the counit of an adjunction is the left mate
of the identity of the right adjoint. -/
alias remark_7_5_counit := RelativeFM.Bicategorical.mateEquiv_counit_eq_id

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`): taking the conjugate with
respect to composed adjunctions is taking mates twice. -/
alias lemma_7_6 := RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv

/-- **Definition 7.7** (`def:mates_double_cat`): the double category `𝕃Adj_𝒯` of a
2-category. -/
alias definition_7_7_lAdj := RelativeFM.lAdj

/-- **Definition 7.7** (`def:mates_double_cat`): the double category `ℝAdj_𝒯` of a
2-category. -/
alias definition_7_7_rAdj := RelativeFM.rAdj

/-- **Lemma 7.8** (`lem:mates_double_cat_iso`): the mate bijection is an isomorphism of double
categories `𝕃Adj_𝒯 ≅ ℝAdj_𝒯`. -/
alias lemma_7_8 := RelativeFM.lAdjIsoRAdj

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), identities: `(1, 1)` are conjugates
(Mathlib). -/
alias lemma_7_9_id := CategoryTheory.Bicategory.conjugateEquiv_id

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), composition: composites of conjugates are
conjugates. -/
alias lemma_7_9_comp := RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq

/-- **Lemma-Definition 7.10** (`def:adj_equiv`): for an adjunction in a 2-category, the left
adjoint is an equivalence iff the right adjoint is, iff both are representably fully faithful,
iff the unit and the counit are isomorphisms. -/
alias lemma_definition_7_10 := RelativeFM.Bicategorical.adjunction_isEquivalence_tfae

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos`): a 2-morphism is an
isomorphism if and only if its conjugate is. -/
alias lemma_7_11_one := RelativeFM.Bicategorical.isIso_conjugateEquiv_iff

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos`): the conjugate of the
inverse is the inverse of the conjugate. -/
alias lemma_7_11_one_inv := RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos`): for adjoint equivalences,
`α` is an isomorphism if and only if its mate is. -/
alias lemma_7_11_two := RelativeFM.Bicategorical.isIso_mateEquiv_iff

/-- **Lemma 7.11(3)** (`lem:when_mate_correspondence_preserves_isos`): if `H` and `K` are
equivalences, `α` is an isomorphism if and only if its mate is. -/
alias lemma_7_11_three := RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence

/-! ### Appendix B -/

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the 2-category `Trans` of categories with
translation. -/
alias lemma_B_2 := RelativeFM.Trans.instBicategory

/-- **Lemma B.2** (`lem:trans_is_2-cat`): `Trans` is a strict 2-category. -/
alias lemma_B_2_strict := RelativeFM.Trans.instStrict

/-- **Lemma B.2** (`lem:trans_is_2-cat`): the forgetful 2-functor `Trans → Cat` is faithful on
2-morphisms. -/
alias lemma_B_2_faithful := RelativeFM.Trans.forget_map₂_injective

/-- **Lemma B.2** (`lem:trans_is_2-cat`), uniqueness of the 2-category structure lying over
`Cat`. -/
alias lemma_B_2_unique := RelativeFM.Trans.TwoCellData.eq_ofBicategory

/-- **Definition B.3(1)** (no TeX label; before `lem:equiv_transadj`): transadjunctions. -/
alias definition_B_3_transadjunction := RelativeFM.Trans.Transadjunction

/-- **Definition B.3(2)** (no TeX label; before `lem:equiv_transadj`): transequivalences. -/
alias definition_B_3_transequivalence := RelativeFM.Trans.Transequivalence

/-- **Lemma B.4** (`lem:equiv_transadj`): for an adjunction `F ⊣ G` in `Cat` and 1-morphisms
`(F, ξ)`, `(G, ζ)` of `Trans`, the five conditions are equivalent, (5) being an adjunction in
the 2-category `Trans`. -/
alias lemma_B_4 := RelativeFM.Trans.areMates_tfae

/-- **Lemma B.4** (`lem:equiv_transadj`), with (5) in the form "unit and counit are
transnatural", for categories in arbitrary universes. -/
alias lemma_B_4_unitCounit := RelativeFM.Trans.areMates_tfae_isTransAdjunction

/-- **Lemma B.5(1)** (`lem:adj_in_trans`): `F` has a right adjoint in `Cat` if and only if
`(F, ξ)` has one in `Trans`. -/
alias lemma_B_5_one := RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction

/-- **Lemma B.5(1)** (`lem:adj_in_trans`): a right adjoint in `Cat` promotes to `Trans` in a
unique way. -/
alias lemma_B_5_one_existsUnique := RelativeFM.Trans.existsUnique_isTransAdjunction

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), the unique promotion as an adjunction in the
2-category `Trans`. -/
alias lemma_B_5_one_existsUnique_bicategory := RelativeFM.Trans.existsUnique_isAdjunctionInTrans

/-- **Lemma B.5(2)** (`lem:equiv_in_trans`): `F` is an equivalence in `Cat` if and only if
`(F, ξ)` is an equivalence in `Trans`. -/
alias lemma_B_5_two := RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural

/-- **Definition B.6** (`def:trinat_trans`): trinatural transformations. -/
alias definition_B_6 := RelativeFM.IsTrinatural

/-- **Lemma B.7** (`lem:transnat_is_trinat`): a family of morphisms is trinatural if and only if
it is a transnatural transformation. -/
alias lemma_B_7 := RelativeFM.isTrinatural_iff

/-- **Lemma B.7** (`lem:transnat_is_trinat`) for a natural transformation: trinatural iff
transnatural iff compatible with all shifts. -/
alias lemma_B_7_natTrans := RelativeFM.isTrinatural_tfae

/-- **Definition B.8** (`def:triang`): the 2-category `Triang` of triangulated categories,
triangulated functors and trinatural transformations. -/
alias definition_B_8 := RelativeFM.Triang.instBicategory

/-- **Definition B.9** (no TeX label; after `def:triang`): triadjunctions, as adjunctions in
`Triang`. -/
alias definition_B_9 := RelativeFM.Triang.isAdjunctionInTriang_iff

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), existence: a right adjoint of a
triangulated functor is triangulated, with trinatural unit and counit. -/
alias lemma_B_10_one := RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness of the translation structure of
the right adjoint for which the unit is transnatural. -/
alias lemma_B_10_one_unique :=
  RelativeFM.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`): the translation isomorphism of the right
adjoint is the inverse of the mate of that of the left adjoint. -/
alias lemma_B_10_one_mate := RelativeFM.commShiftIso_inv_eq_mate_of_isTrinatural_unit

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`): a triangulated functor is an equivalence if
and only if it is a triequivalence. -/
alias lemma_B_10_two := RelativeFM.isEquivalence_iff_exists_isTrinatural

/-! ### Appendix C -/

/-- **Lemma C.1(1)** (`cmp:lem:units`): twisting the unit and counit of an adjunction by an
automorphism of the right adjoint gives an adjunction. -/
alias lemma_C_1_one := RelativeFM.Bicategorical.twist

/-- **Lemma C.1(2)** (`cmp:lem:units`): two adjunctions with the same left adjoint differ by a
unique isomorphism of the right adjoints compatible with units and counits. -/
alias lemma_C_1_two := RelativeFM.Bicategorical.unitsComparisonIso_spec

end GL26
