# Wave 15 task `neeman-thm610`: the finite-Tor-dimension clauses of GL26 Lemmas 2.21, 2.23, 2.24

Maintainer (2 December 2026): these lemmas are used in their full generality in other preprints,
so they are formalized as stated, through Neeman's Theorem 6.10.  Hard rule 3 applies: the
declarations tagged as printed have exactly the manuscript's hypotheses ("of finite
tor-dimension", not "perfect").

Session: one that keeps the full AxiomMath build (all pieces live in `SpacesVerified`).  Branch
`wave15/neeman-thm610` from the latest `formalization`.  Read `00-preamble.md` first.

Targets (GL26, TeX labels):

* Lemma 2.21 (`lem:neeman186`), case (1): T1 below;
* Lemma 2.23 (`lem:neeman188`), first part, case (1): T2; second part, case (1) in the form
  "finite tor-dimension": T3 with the bridge N0 (Stacks 068B / 069C for spaces);
* Lemma 2.24 (`lem:neeman189`), last sentence: T4.
* Lemma 2.23, case (2) of both parts for a flat `v` that is neither open nor étale (on `D^+_qc`):
  T5, from flat base change for `f^!` on `D^+` (Stacks 0E9U; check AxiomMath's
  `upperShriekFlatBaseChangeIso` and its closure first).

Order: N0 is done by the verifier (Lemma 2.23, second part, case (1)); here T5 first (short),
then N4 and N5 (independent), N6, N7, N8.  Report after each piece
with its size; report at once a piece whose estimate doubles.  Files: new modules under
`SpacesVerified/Duality/` and `SpacesVerified/PerfectLocus/`, `SpacesVerified.lean`,
`SpacesVerified/Audit.lean`, `SpacesVerified/Tags.lean`, `StatementCheckVerified.lean`; source
`Nee23` in `sources.toml` (tag the results of [N] that are formalized: `@[paper Nee23 "6.10"]`,
...).

The plan below was written in wave 14; its "done" entries are in the tree.

## Plan (Neeman's Theorem 6.10 for algebraic spaces)

Source: Neeman, *An improvement on the base-change theorem and the functor f^!*, arXiv:1406.7599
(GL26's `Neeman:2023`), cited below as [N] by result number.  GL26 quotes [N, Theorem 1.8.6–1.8.9]
for Lemmas 2.21, 2.23, 2.24; the finite-Tor-dimension clauses are proved in [N] by Prop. 9.12 (i),
Prop. 11.13 (i) and Prop. 13.11, all three from [N, Theorem 6.10].

Status keys: **done** (pushed, verified), **open**.  Estimates are Lean lines.

## Targets (GL26)

| target | GL26 | [N] | status |
|---|---|---|---|
| T1 | Lemma 2.21 (`lem:neeman186`), case (1): `f` of finite Tor dimension ⇒ `ρ(f,g)` invertible on all of `D_qc(X)` | Prop. 9.12 (i) | open |
| T2 | Lemma 2.23 (`lem:neeman188`), first part, case (1): `u, v` flat, `f` of finite Tor dimension ⇒ `θ : Lu^*g^! ⟶ f^!Lv^*` invertible on all of `D_qc(Z)` | Prop. 11.13 (i) | open |
| T3 | Lemma 2.23, second part, case (1): `g` proper, `v` flat, `f` of finite Tor dimension ⇒ `Lu^*g^× ⟶ f^×Lv^*` invertible on all of `D_qc(Z)` | Lemma 5.20 (i) | **done** (`Duality.isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`, `SpacesVerified/Duality/FlatPerfectBaseChange.lean`; `f` perfect) |
| T4 | Lemma 2.24 (`lem:neeman189`), last sentence: `f` of finite Tor dimension ⇒ `σ(f,E,G)` invertible for all `E, G ∈ D_qc(X)` | Prop. 13.11 | open |

The `D^+_qc` cases of T1–T3 and the perfect-`E` case of T4 are done (`lemma_2_21_dplus`,
`lemma_2_21_exists`, `lemma_2_23_*`, `lemma_2_24_*` in `SpacesVerified/Duality/`).

## Convention: "finite Tor dimension"

For `f` of finite type into a locally Noetherian space, `f` is of finite Tor dimension iff it is
perfect (Stacks 068B); the pieces below use AxiomMath's `Space.IsPerfect f.hom`
(`Spaces/Morphisms/PseudoCoherent/Perfect.lean`) and its pointwise form `Space.IsPerfectAt`
(defined as "perfect on an open neighbourhood", so the open locus of [N, Cor. 5.15] is by
definition).  Each docstring states this rendering.  Optional piece N0 proves the bridge.

## What exists (anchors)

* `SpacesVerified/Duality/FlatBaseChange.lean`:
  `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects`, the trace-diagram argument of
  [N, Lemma 5.20] for a perfect generator `M`, with three hypotheses (trace maps at `M`, `R𝓗om`
  commuting with `Lv^*`, `Lu^*`, `Ru_*` reflecting zero).
* `SpacesVerified/Duality/UnboundedRestriction.lean`: [N, Lemma 5.19 (i)] for an open
  immersion in the form "`Lv^*Rg_*c` perfect for compact `c` ⇒ base change iso on `D_qc`", via
  Thomason's lift (AxiomMath `exists_isCompactObject_iso_biprod_shift_of_locallySmall`, Stacks 08EK)
  and Stacks 0A9C.
* `SpacesVerified/Duality/PerfectBaseChange.lean`: T3 for open `v` (with [N, Cor. 5.18 (i)] in the
  proper case: `isPerfect_pull_push_of_isPerfect`, from Stacks 0E4U) and for étale `v`, `g` perfect.
* AxiomMath: Stacks 0E4U for spaces (`isPerfect_derivedModulePushforward_of_isProper`), 0GG4 (1)
  (`isIso_smallEtalePushforwardTrace_of_isPerfect`), perfect flat base change
  (`isPerfect_of_isPullback_of_isFlat`), the scheme case of Stacks 0AAA (2)
  (`isIso_rightAdjointBaseChange_app_of_isOpenImmersion_of_perfect`,
  `Duality/TwistedInverseImage/ProperPerfectSupport.lean`), relative `Proj` for spaces
  (`Spaces/RelativeProj*.lean`).  Not found in AxiomMath for spaces: the open perfect locus of a
  pseudo-coherent complex ([N, Lemma 5.14]); the resolution property; `P(S)` as a functor of `S`
  with the factorization of [N, Lemma 6.9].  The closure of each anchor in `Spaces` is to be
  checked with `scripts/axiommath/built.py`; all pieces live in `SpacesVerified`.

## Pieces

Dependencies: N1 → N3 (done); N4, N5 independent of N1–N3; N6 needs N3–N5; N7 needs N6.

| piece | content ([N]) | statement for algebraic spaces (Noetherian, `Sp/S`) | estimate |
|---|---|---|---|
| N0 | Stacks 068B bridge (optional) | `f` of finite type, target locally Noetherian: `HasFiniteTorDimension f ↔ Space.IsPerfect f.hom` | 200–400 |
| N1 | Lemma 5.14 | **done** (`SpacesVerified/PerfectLocus/`): for `Z` locally Noetherian and `C ∈ D_qc(Z)` pseudo-coherent in `D^{≥ c}`, the perfect locus (points with an étale neighbourhood on which `C` is perfect) is open, `C` is perfect on it, and every `v : Y ⟶ Z` with `Lv^*C` perfect factors through it (`exists_lift_perfectLocusι`; no flatness needed) | 300–500 |
| N2 | Lemma 5.19 (i) | not needed: N3 uses AxiomMath's `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` (`Lv^*R𝓗om(P, E) ≅ R𝓗om(Lv^*P, Lv^*E)` for `P` perfect, any `v`) on the perfect locus | — |
| N3 | Lemma 5.20 (i) | **done**: T3 (route below; Steps A–D as planned, with `V` the quasi-compact open of `exists_isQuasiCompactSpace_lift_isPerfect`) | 500–800 |
| N4 | Lemma 6.9 | a finite-type morphism `α : V ⟶ X` from an affine (quasi-affine) scheme to a space with quasi-affine diagonal factors as a locally closed immersion `V ⟶ P(S)` followed by `P(S) ⟶ X`, `S` coherent | 600–1 000 |
| N5 | Lemma 6.5 | Notation 6.4 (i)–(iii) when `g` factors as a closed immersion into the projective bundle `P(𝒱)` of a vector bundle: on the open where `f` is perfect, the base change map is invertible and respects coproducts.  Uses N3 for the closed immersion and smooth base change for `P(𝒱) ⟶ Z` | 600–900 |
| N6 | Lemma 6.2, Lemma 6.7, Prop. 6.8 | Lemma 6.2 (composition of squares; formal from N3); 6.7, 6.8: étale-local version over a cover with the resolution property (for affine étale charts of a Noetherian space the resolution property holds) | 500–800 |
| N7 | Theorem 6.10 | square of Noetherian spaces, `g` proper, `v` flat, `U ⊂ W` the open where `f` is perfect: for every flat `ρ` with image in `U`, `Lρ^*Φ` is invertible and `Lρ^*Lu^*g^×` respects coproducts.  Proof of [N] with N4 (two compactifications through `P(S)`), N6, N3 | 600–1 000 |
| N8 | Prop. 9.12 (i), 11.13 (i), 13.11 | T1, T2, T4 from N7: T1 on the datum `RhoData` (the image of `Z ⟶ Z̄` lies in the perfect locus of `p₁`; `v = j₂` is an open immersion); T2 on a compactification of `g` and its flat base change; T4: `Lf^*g^!` respects coproducts, then the localizing subcategory of `E` with `σ` invertible contains the perfect objects | 400–700 |

Total about 4 000–7 000 lines.  N4 and N5 (projective bundles of coherent sheaves on spaces) are
the least anchored in AxiomMath and the most uncertain.

## Route for N3 (Lemma 5.20 (i), `v` flat)

The trace map `Rg_*R𝓗om(M, g^×E) ⟶ R𝓗om(Rg_*M, E)` used in `FlatBaseChange.lean` is invertible
for unbounded `E` only when `Rg_*M` is perfect (Stacks 0GG4 (1)); [N] avoids this with the
`D_qc`-internal Hom.  Here:

* Step A (reduce to `Y` affine): an affine étale chart `t : Y' ⟶ Y`, surjective; the base change
  maps paste (Stacks 0E5E/0E5F, AxiomMath `Spaces/DualityBaseChangePasting.lean`); the map for `t`
  is invertible by the étale case with `f` proper perfect
  (`isIso_upperTimesBaseChange_app_of_isEtale_of_isPerfect` applied to `f`); `L(t')^*` reflects
  isomorphisms (GL26 Lemma 2.14, `Conservative`).
* Step B: `Y` affine, so `v` is quasi-affine (GL26 Lemma 2.19, `Points.lemma_2_19` with
  `quasiAffineComp`) and `Ru_*` reflects zero (Lemma 3.2).
* Step C: `Lv^*Rg_*M ≅ Rf_*Lu^*M` is perfect (0E4U for `f`), so `v` factors through the open
  `V ⊂ Z` where `Rg_*M` is perfect (N1, `exists_lift_perfectLocusι`).  On `V`, `Rg_*` of every compact object is perfect, and the traces are invertible by
  0GG4 (1); `isIso_upperTimesBaseChangeMap_app_of_isIso_of_reflects` gives the map for
  `Y ⟶ V`.
* Step D: the map for the open immersion `V ⟶ Z` is `isIso_upperTimesBaseChange_app_of_isPerfect_pull`;
  its hypothesis (`Lj^*Rg_*c` perfect for every compact `c`) follows from the case `c = M`, the
  compact objects being the triangulated envelope of `M` (AxiomMath's
  `triangEnvelope_eq_isCompactObject_of_isWeakTriangulatedGenerator`); paste C and D.

AxiomMath ring-level anchors for N1: `StacksDraft.Perfect.isPerfect_of_localizationSpan` (066Y),
`isPerfect_of_faithfullyFlat_baseChange` (068T), `isPerfect_iff_isPerfect_at_primes_...` (068W),
`Homology/Perfect/Local.lean`; the passage from a chart's `D(R)` to `D_qc` of the space is part of
N1.

## Independent first pieces

* N1 and N4 have no dependency on each other or on the rest; N3 needed N1 only.
* T1 needs Theorem 6.10 only with `v` an open immersion, but its proof uses N3 for flat `v`
  internally (the covers `V ⟶ X` of [N, Theorem 6.10]), so N3 is not avoidable.

## Open questions

* **A shorter route for T1, T2, T4?** (examined after N3; answer: none found.)  What T1, T2, T4
  need beyond T3 is base change for a proper `p` that is perfect only on an open `U` of its source
  (the image of `X` in a compactification `X̄ ⟶ Ȳ`), on all of `D_qc`; that is exactly
  [N, Theorem 6.10].  The available shortcuts stop short of it: AxiomMath's flat base change for
  `f^!` (Stacks 0E9U, `upperShriekFlatBaseChangeIso`) is on `D^+` only, which is the case already
  done; `isIso_upperTimesBaseChange_app_of_isPerfect_pull` needs `Rp_*` to preserve perfect
  objects over the whole open, not only near `U`; and the formula `f^!E ≅ Lf^*E ⊗ f^!𝒪`, which would
  make T1, T2, T4 formal, holds on `D_qc` for `f` proper and perfect (`f^×` then commutes with direct sums) but for a
  compactified `f` perfect only on `U` it is again Theorem 6.10.  Working étale-locally on `Z`
  (legitimate now that T3 gives étale and flat base change on `D_qc`) makes `Z` affine but leaves
  `X`, `Y` algebraic spaces, so the reduction of [N, Lemma 6.9] to a closed immersion into a
  projective bundle (N4, N5) is still needed.  The one saving: N2 is not needed (see its row).

## AxiomMath anchors found for N4, N5 (wave 15 scoping; all outside the `Spaces` closure, so in `SpacesVerified`)

* `projectiveBundlePullbackIso : 𝐏(g^*ℰ) ≅ 𝐏(ℰ) ×_X X'` with `projectiveBundlePullbackIso_hom_comp_proj`, any `g` (Spaces/ProjectiveBundleSpaceBaseChange.lean; Stacks 01O3/0ERT).
* `isProper_projectiveBundleProj` (Spaces/ProjectiveBundleProper), `isFlat_projectiveBundleProj`, `hasRelativeDimension_projectiveBundleProj` (Spaces/ProjectiveBundleFlat).
* Stacks 06C2 for spaces: `isFlat_and_isPerfect_iff_isFlat_and_isLocallyOfFinitePresentation` (Spaces/Morphisms/PseudoCoherent/FinitePresentation.lean); with "π locally of finite presentation" (chart-local, not in AxiomMath) it gives π perfect: the 𝐏(𝒱) side of N5 is about 80–150 lines.
* Stacks 07UV: `isFiltered_and_nonempty_isColimit_coherentSubobjectCocone` (Spaces/CoherentSubmoduleColimitNoetherian.lean): a quasi-coherent module on a Noetherian space is the directed union of its coherent submodules.
* 𝐏 of a quasi-coherent module with its universal property (Stacks 0B4I): Spaces/ProjectiveBundle/SectionsClassification.lean; relative Proj for spaces: Spaces/RelativeProj.lean.
* Every `ProjectiveBundle*` module has `MilnorPatching.Relative` in its closure, so none of this can live in `Spaces`.
