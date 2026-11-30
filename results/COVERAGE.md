# Coverage: every numbered result of GL26 and LP26 against the tree

One row per numbered result (theorem, proposition, corollary, lemma, definition,
setup) of each paper, with the two remarks that the tree uses.  Numbers are those
of the **current manuscripts** (GL26 `main.tex` of 25 November 2026, LP26
`main.tex`, neither yet on arXiv; both in `manuscripts/`), which LaTeX would print; TeX labels are given
because they are stable across versions.

This map was produced by reading module headers, docstrings and the `results/`
ledgers, and by searching the tree for every label and number.  It records what
the tree **claims**.  Whether each claim compiles is checked separately by the
build (`lake build`, `scripts/check_statements.sh`); see the verification note at
the end.

## Status codes

| code | meaning |
|---|---|
| **P** | proved, `sorry`-free, with no hypotheses beyond the paper's (possibly in a categorical form of the statement) |
| **C** | proved, conditional on named inputs carried as structure fields or hypotheses |
| **H** | not proved; appears only as an interface field or hypothesis that other results consume |
| **T** | stated as a target (`...Statement : Prop` in `Scheme/Statements.lean`, or `sorry` in `Paper/Statements.lean`), not proved |
| **D** | a definition or setup, rendered as a Lean definition or structure |
| — | absent from the tree |

## GL26, *Relative Fourier–Mukai theory for algebraic spaces*

### Summary

| | P | C | H | T | D | — | total |
|---|---:|---:|---:|---:|---:|---:|---:|
| theorems, propositions, corollaries, lemmas | 17 | 6 | 15 | 14 | – | 64 | 116 |
| definitions, setups, lemma-definitions | 1 | – | – | – | 13 | 5 | 19 |

Seventeen results are proved outright (Lemmas 2.3, 2.4 (Stacks 09SN proved from AxiomMath, wave 6), 2.5, 7.2, 7.4, 7.6, 7.9, 7.11, 7.12,
7.17, 10.2, B.2, B.4, B.5, B.7, B.10, C.1; 10.2 over abstract data; 7.12 and 7.17 over abstract pseudofunctor data; 7.4, 7.6, 7.9 and C.1 (2) in `Cat`), as is Lemma-Definition 7.10 (in `Cat`), four conditionally (Lemmas 2.25, 2.26, 5.4, and A.4 in the
affine case).  Over algebraic spaces (`Spaces/`, on AxiomMath's definitions) GL26 §2.2's
notions (`D_qc`, `D^b_coh`, `Perf`, support, `Lf^* ⊣ Rf_*`, `⊗^L`) and Defs 4.1, 5.1 are
defined, and `SpacesVerified` proves every AxiomMath input they use (06UQ, 08F4, 08F5,
08FA(1)), so that layer assumes nothing.  Lemma 2.5 was briefly vacuous on 25 November 2026 and has been re-proved (see its row).  The 14 target rows are 10 distinct targets (1.2 = 12.9, 1.3 = 6.2 + 6.8,
1.6 = 10.13, 1.7 = 11.4), none proved.  Sections 3, 4, 6, 8, 9, 10, 11 and 12
have no proved result: everything there is a target, an interface field, or
absent.

### §1 Introduction

| # | label | status | where | note |
|---|---|---|---|---|
| Question 1.1 | `question:main` | – | | not a result; the repo's "GL26 Theorem 1.1" is LP26 Theorem 1.1, see below |
| Thm 1.2 | `thm:fm_locus` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.theorem_1_2Statement` (wave 7); earlier: `Scheme/Statements.lean` `theorem_1_2_openStatement`, `theorem_1_2_baseChangeStatement`; `Paper/Statements.lean` | `Scheme/GL26Theorem12Reduction.lean` proves the two assembly steps from named residues (Remark 2.7 preservation, canonical representative, openness of the relatively perfect locus, Thm 12.3) |
| Thm 1.3 | `thm:stacky_all_coincide` | C (conditional on ClosedPointResidueStatement only: the residue field point of a closed point has pseudo-coherent `Ri_*𝒪`) | **Over algebraic spaces**: `Spaces/Properness/Theorem13.lean` `theorem_1_3_of : ClosedPointResidueStatement → theorem_1_3Statement`; `theorem_1_3_one_iff_three` ((1)⇔(3) = Prop 6.2), `theorem_1_3_one_imp_two`, `isQuasiPerfect_of_dbCoh_tensor` ((2)⇒(3), GL26's proof: projection formula, Lemma 3.3, Lemma 6.7, Prop 3.12) (wave14/gl26-prop62-converse).  **Open**: `ClosedPointResidueStatement` (Stacks 06QZ, 0H1R, 0H1U and coherence of `i_*𝒪` for a closed immersion; needs the full build, verifier item 15).  Not a consequence of Props 6.2 and 6.8: Prop 6.8 ⇐ uses (2)⇒(1). |
| Cor 1.4 | `cor:preservation` | C ((1)⇒(2) and the `p₂` half from tagged inputs; the `p₁` half conditional on Theorem 1.3) | **Over algebraic spaces**: `Spaces/Dbcoh/Corollary14.lean` `Corollary14Statement` (as stated), `corollary_1_4_mp` ((1)⇒(2), both parts), `corollary_1_4_snd` (the `p₂` half, from Prop 6.2 and Prop 5.6), `corollary_1_4_of_theorem_1_3` (GL26's proof: Props 5.6, 6.2, 6.8) (wave14/gl26-section6-rest, gl26-prop62-converse).  (1)⇒(2) unconditional: `corollary_1_4_mp` (`SpacesVerified/Section6.lean`). |
| Thm 1.5 | `introthm:base_change` | C (as stated, from tagged inputs and results proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Dbcoh/Theorem15.lean` `theorem_1_5` (the four conditions as a `List.TFAE`, for `Y₁` and for `Y₂`; `theorem_1_5_fst`, `theorem_1_5_snd`), from `thm_6_16` and Cor 6.18 (wave14/gl26-rel-perfect-locus). |
| Thm 1.6 | `introthm:descent_ascent` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.theorem_1_6Statement` (wave 7); earlier: `theorem_1_6Statement` | = Thm 10.13 |
| Thm 1.7 | `thm:elliptic_fibration_autoequivalence` | T | not yet stated over algebraic spaces (needs Gorenstein morphisms and the genus of fibres, outside the AxiomMath import list); earlier: `theorem_1_7Statement` | = Prop 11.4 |

### §2 Preliminaries

| # | label | status | where | note |
|---|---|---|---|---|
| Lem 2.3 | `lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts` | P | `Prelim/Coproduct.lean` (1), `Prelim/Triangulated.lean` + `Prelim/Thickness.lean` (2), `Prelim/EssentiallyDense.lean` (3) | (1) assumes only the one coproduct used |
| Lem 2.4 | `lem:localizing_iff_cpt_gen` | P | `Spaces/Stacks/Corollaries.lean` (`Spaces.Stacks.lemma_2_4`, pinned, wave 6), from `Prelim/Lemma24.lean` (`lemma_2_4`) with Stacks 09SN proved from AxiomMath (`Spaces.Stacks.tag09SN`); the paper's assumption that `C` is compactly generated is not needed.  Before wave 6: from the tagged Stacks input `Tag09SN` (`Prelim/Stacks09SN.lean`, AxiomMath's `exists_isHomotopyColimit_of_compactlyGenerated`) and `IsCompactAb G`; ⟨G⟩‾ = T ⇒ G generates is unconditional; "T compactly generated" not needed; Neeman's Bousfield localization no longer used |
| Lem 2.5 | `lem:equivalence_or_fully_faithful_via_compacts` | P | `Prelim/Lemma25.lean` (`lemma_2_5`), with "singly compactly generated" = `IsCompactAb G` ∧ localizing generation; `lemma_2_5_of_tag09SN` in the paper's zero-detection form, from 09SN.  Re-rendered 25 Nov 2026 after the earlier version was found vacuous (`Prelim/CompactnessAudit.lean`); hypotheses shown satisfiable (`singlyCompactlyGenerated_smallRingObject`) |
| Rmk 2.6 | `rmk:equivalences_induced` | H | `Scheme/Inputs.lean`, `GL26Theorem12Reduction.lean` | weak approximability (Neeman 3.2), coherence (Neeman), CHNS Thm B as proposition parameters |
| Rmk 2.7 | `rem:rel_perfect_is_free` | H | `TransformPreservationForcesRelativePerfect` | |
| Lem 2.8 | `lem:factor_residual_gerbes` | P | **Over algebraic spaces, as stated**: `Spaces/Points/Residual.lean` `lemma_2_8` (wave 13; no input).  Decency is in the statement but unused (`lemma_2_8_of_mem_range` without it): in AxiomMath's model of `|X|` (03BT/03BU) the residual-space argument is not needed. |
| Lem 2.9 | `lem:support_is_cohomological_for_finite_type_cohomology` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_2_9_unconditional : Points.lemma_2_9Statement` (`SpacesVerified/PointsSupport.lean`, wave13/verified), with the independence clause `lemma_2_9_independent_unconditional`; the algebraic ingredient (GL26's ILN Lemma A.1) is `Spaces/Points/DerivedNakayama.lean` `isZero_extendScalars_residueField_iff` (no input, wave 14); non-vacuity `lemma_2_9_nonVacuity` (`𝒪_X[0]`, 07UB). |
| Lem 2.10 | `lem:rhom_tensor_morphism` | P | **Over algebraic spaces, unconditional** (no tagged input): `Spaces/InternalHom/TensorHom.lean` `lemma_2_10` (natural in `L`), `Spaces/InternalHom/TensorHomNatural.lean` (natural in `K` perfect and in `M`) (waves 10–11). |
| Lem 2.11 | `lem:internal_hom` | P | **Over algebraic spaces, unconditional** for qcqs spaces: `Spaces/InternalHom/Basic.lean` `lemma_2_11`, `lemma_2_11_of_mem`, `lemma_2_11_of_isPseudoCoherent`; `SpacesVerified/InternalHom.lean` (wave 10).  Rendering: for any space with a coherator `Q` (Stacks 0CR4 gives one for qcqs spaces); last clause with `L ∈ D^+_qc` (Stacks 0A8A; equal to the paper's for quasi-compact `X`). |
| Lem 2.13 | `lem:spacey_Lipman_Hashimoto` | C (pseudofunctor, adjunction, conjugacy, Δ, `Lf^*` symmetric monoidal proved; `d_{f,g}` monoidal, `Rf_*` monoidal structure, "closed" open) | **Over qcqs algebraic spaces**: `Spaces/Mates/Qcqs.lean` `lemma_2_13`; Δ: `Delta.lean`, `DeltaQc.lean`; monoidal: `Monoidal.lean`, `MonoidalPull.lean`, `BraidedPull.lean` (`pullQcBraided`: `Lf^*` symmetric monoidal, from tagged inputs); unconditional forms of Δ and `pullQcMonoidal` in `SpacesVerified/Lemma102.lean`.  **Open**: `d_{f,g}` monoidal, the monoidal structure of `Rf_*` / projection formula (0B6C, 0FPK–0FPN), "closed". |
| Lem 2.14 | `lem:faithfully_flat_is_conservative` | P | **Over algebraic spaces, unconditional**: `Spaces/Conservative/Flat.lean` `lemma_2_14`, `lemma_2_14_isIso`; `SpacesVerified/Conservative.lean` (wave 10). |
| Lem 2.15 | `lem:zero_object_via_covers` | P | **Over algebraic spaces, unconditional**: `Spaces/Conservative/Flat.lean` `lemma_2_15` (without the qcqs hypothesis: stronger), `lemma_2_15_homology`; `SpacesVerified/Conservative.lean` (wave 10). |
| Lem 2.16 | `lem:gortz_wedhorn_internal_hom` | P | **Over algebraic spaces, unconditional**: case (1) `lemma_2_16_perfect_qcqs` (`SpacesVerified/InternalHom.lean`, wave 10); case (2) `lemma_2_16_pseudoCoherent_qcqs_unconditional` (`SpacesVerified/PullbackHom.lean`, wave 11): `ρ_f` invertible for `E` pseudo-coherent, `G ∈ D^+_qc`, `f` of finite Tor dimension (AxiomMath's étale-local `HasFiniteTorDimension`), étale-locally from AxiomMath's affine case (0E4Q, 0E4R). |
| Lem 2.18 | `lem:quasi-affine_via_diagonal` | P | **Over algebraic spaces, unconditional**: `Spaces/Conservative/QuasiAffine.lean` `lemma_2_18`; `SpacesVerified/Conservative.lean` (wave 10). |
| Lem 2.19 | `lem:quasi_affine_diagonal` | C (from one tagged input, discharged in SpacesVerified) | **Over algebraic spaces, as stated** (absolute quasi-separatedness, the Stacks convention): `Spaces/Points/QuasiAffine.lean` `lemma_2_19` (wave 13), GL26's proof via Lemma 2.18 over `Spec ℤ` and AxiomMath's quasi-affine diagonal (02X3); one input, `QuasiAffineCompInput` (03WN), discharged generically in `SpacesVerified` (`IsQuasiAffineHom.comp`). |
| Setup 2.20 | `setup:fm_cube_pullback` | D | `FMSetup`, `BaseChange` (`Scheme/Statements.lean`, `Paper/DerivedSetup.lean`) | |
| Lem 2.21 | `lem:neeman186` | C (cases (2), (3), (4) proved, unconditional, for every composable pair; case (1) open) | **Over algebraic spaces, unconditional**: `SpacesVerified/Duality/Rho.lean` `rho`, `lemma_2_21_dplus` (case (4)); `RhoProper.lean` `lemma_2_21_proper_g` (case (2)); `RhoComposite.lean` `lemma_2_21_proper_comp` (case (3)) (wave 14), on independence of the compactification (`Domination.lean`).  The composite compactification is a datum `RhoData`.  **Open**: case (1) (finite tor-dimension; Neeman 5.14–5.18, §6, for spaces) and the existence of `RhoData` (Nagata, 0F4D).  Follows Neeman, proved for spaces.  Existence of the compactifications: `SpacesVerified/Duality/Nagata.lean` `nonempty_compactification` (Stacks 0F4D, AxiomMath's Nagata), `nonempty_rhoData`, so cases (2)–(4) hold for every composable pair of separated finite-type morphisms over qcqs spaces (wave14/gl26-lemma515). |
| Lem 2.22 | `lem:neeman187` | P | **Over algebraic spaces, unconditional**: `Spaces/Duality/ProperShriek.lean` `lemma_2_22`, `SpacesVerified/Duality.lean` (wave 10), for `f^! = Lj^* ∘ p^×` of every Nagata compactification `f = p ∘ j` (independence of the compactification: Neeman 2023, Construction 9.4; with `wave11/gl26-shriek-calculus`). |
| Lem 2.23 | `lem:neeman188` | C (case (2) proved for étale quasi-affine or open `v`; flat `v` in general and case (1) open) | **Over algebraic spaces, unconditional**: `f^×` base change `upperTimesBaseChange` (0E5D) iso on `D^+_qc` for `v` open (`isIso_upperTimesBaseChange_app_of_isOpenImmersion`, 0A9P(2)) or étale quasi-affine (`isIso_upperTimesBaseChange_app_of_isEtale`), and on all of `D_qc` for open `v` under a perfectness hypothesis (`isIso_upperTimesBaseChange_app_of_isPerfect_pull`, Neeman 5.19(i)/5.20(i)); `f^!` base change `shriekBaseChange` with `lemma_2_23_shriek_etale`, `lemma_2_23_shriek_open` (`SpacesVerified/Duality/`, wave14/gl26-shriek-locality).  **Open**: flat `v` in general; case (1) (finite tor-dimension).  Neeman's results are proved for spaces, not assumed. |
| Lem 2.24 | `lem:neeman189` | C (both perfect clauses proved, unconditional; finite tor-dimension clause open) | **Over algebraic spaces, unconditional**: `SpacesVerified/Duality/Chi.lean`, `Sigma.lean` (wave11/gl26-shriek-calculus): `chi` (AxiomMath's 0E5P map for the tree's `f^×`, bifunctorial), `sigma` for `f^! = Lj^*p^×` of each compactification, `lemma_2_24_perfect` (both isomorphisms for `E` perfect, 0E5Q; `chi` for every qcqs `f`).  **Open**: the clause for `f` of finite tor-dimension, and independence of `sigma` from the compactification (both need open locality of `p^×`, below). |
| Lem 2.25 | `lem:funct_on_kernel` | P | **Over algebraic spaces, unconditional**: `Spaces/Kernels/Diagonal.lean` `lemma_2_25` (properness suffices), `SpacesVerified/Kernels.lean` (wave 11). |
| Lem 2.26 | `lem:convolution` | P | **Over algebraic spaces, unconditional**: `Spaces/Kernels/Convolution.lean` `lemma_2_26` (`Nonempty (Φ_{K₂} ∘ Φ_{K₁} ≅ Φ_{K₂ ⋆ K₁})` on `D_qc`), `SpacesVerified/Kernels.lean` (wave 11). |

### §3 Characterization of perfectness

| # | label | status | note |
|---|---|---|---|
| Lem 3.1 | `lem:23` | P | **Over algebraic spaces**: `Spaces/Perfectness/Affine.lean` `lemma_3_1` (every `E ∈ D^b_qc(Spec k)`; `X` only quasi-separated), from tagged AxiomMath inputs (wave 12). Unconditional in `SpacesVerified/` (wave12/verified). |
| Lem 3.2 | `lem:quasi-affine_is_conservative` | P | **Over algebraic spaces, unconditional**: `SpacesVerified/Conservative.lean` `lemma_3_2_unconditional` (wave 10), for every quasi-affine `f` (`Y` qcqs, `X` quasi-separated; `X` quasi-compact not needed): Stacks 081X factorization, 086S, then `lemma_3_2_of_factorization` (`Spaces/Conservative/QuasiAffine.lean`). |
| Lem 3.3 | `lem:34` | P | **Over algebraic spaces**: `Spaces/Perfectness/Affine.lean` `lemma_3_3` (projection formula 08IN; `Ri_*` reflects boundedness for affine `i`), `E ∈ D_qc` explicit (wave 12). Unconditional in `SpacesVerified/` (wave12/verified). |
| Lem 3.4 | `lem:45` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_3_4_unconditional` (`SpacesVerified/Perfectness.lean`, wave12/verified), through Proposition 3.12 (4)⇒(1)⇒(5) instead of the paper's affine-local argument; quasi-separatedness not used.  Earlier weaker form: `lemma_3_4_of_fibreUniformlyBoundedBelow` (wave 12). |
| Lem 3.5 | `lem:perf_pullback_characterize` | P | **Over algebraic spaces**: `Spaces/PerfectLocality/Etale.lean` `lemma_3_5`, `lemma_3_5_forall` (wave 12); the descent direction for every algebraic space. Unconditional in `SpacesVerified/` (wave12/verified). |
| Lem 3.6 | `lem:61` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_3_6_unconditional` (`SpacesVerified/Lemma36.lean`, wave13/verified): `R𝓗om(E, Ri_*𝒪_k)` bounded at every point gives `Li^*E` bounded below at each point (`SpacesVerified/Lemma36Point.lean`, `PointHom.lean`: a nonzero `H^i` of the derived fibre gives `𝒪[-i]` as a retract), then Stacks 068W on spaces. |
| Lem 3.7 | `lem:pseudocoherence_affine_faithfully_flat_cover` | P | **Over algebraic spaces, unconditional, as stated**: `Spaces/PerfectLocality/Descent.lean` (wave 12) and `SpacesVerified/PerfectLocality.lean`; the converse for perfectness `lemma_3_7_perf_converse_unconditional` (wave12/verified) goes through 0DL1, Lemma 2.15, Lemma 3.8 and Proposition 3.12 (1)⇔(4) instead of the paper's reduction to schemes. |
| Lem 3.8 | `lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class` | P | **Over algebraic spaces**: `Spaces/PerfectLocality/Representatives.lean` `lemma_3_8` (wave 12; no qcqs hypothesis). Unconditional in `SpacesVerified/` (wave12/verified). |
| Lem 3.9 | `lem:pullback_is_perfect_iff_closed_pt` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_3_9_unconditional` (`SpacesVerified/Lemma39.lean`, wave13/verified), by GL26's steps 1–7 (maintainer, 29 Nov); steps 4–6 are carried out on the chart's rings `R → R_u → R_v → κ(v)` (the same derived base changes).  The closedness of `p` is in the statement but not used ((1)⇒(2) holds for every `p`). |
| Def 3.10 | | — | |
| Prop 3.12 | `prop:perfectness` | P | **Over algebraic spaces, unconditional, all nine conditions**: `Spaces/Perfectness/Proposition.lean` (wave 12), `SpacesVerified/Perfectness.lean`, `Lemma36.lean`, `Lemma39.lean`: (1)⇔…⇔(6) and the variants; the closed-point variants ⇒ (1) by `proposition_3_12_4closed_1_unconditional`, `proposition_3_12_4someclosed_1_unconditional` (Remark 3.11 and Lemma 3.9).  (4)⇒(1) does not need quasi-separatedness. |

### §4 Relatively perfect complexes

| # | label | status | note |
|---|---|---|---|
| Def 4.1 | `def:relative_perf_stacks` | D (over algebraic spaces: `Spaces/RelativePerfect.lean` `IsRelativelyPerfect`, wave 6) | `IsRelativelyPerfect`, over the interface |
| Lem 4.3 | `lem:finite_coh_dim_implies_restriction_to_bounded` | P | **Over algebraic spaces**: `Spaces/RelPerfect/Bounded.lean` `lemma_4_3`, `lemma_4_3_of_isQcqsHom` (wave 12, Fable). Unconditional in `SpacesVerified/` (wave12/verified). |
| Lem 4.4 | `lem:quasi_affine_reflects_boundedness` | P | **Over algebraic spaces, unconditional**: `Lemma44Statement` for every quasi-affine `f` via the 081X factorization and `lemma_4_4_of_factorization` (`Spaces/RelPerfect/QuasiAffine.lean`; `SpacesVerified/RelPerfect.lean`, wave12/verified). |
| Prop 4.5 | `prop:relative_perfect_smooth_locality_ascent` | P | **Over algebraic spaces, unconditional**: `prop_4_5_of_lemma_4_4` with the general Lemma 4.4 (`SpacesVerified/RelPerfect.lean`, wave12/verified). |
| Prop 4.6 | `prop:relative_perfect_smooth_locality_descent` | P | **Over algebraic spaces**: `Spaces/RelPerfect/Locality.lean` `prop_4_6` (wave 12; qcqs not needed). Unconditional in `SpacesVerified/` (wave12/verified). |
| Cor 4.7 | `cor:smooth_locally_f_perfect_implies_f_perfect` | P | **Over algebraic spaces**: `Spaces/RelPerfect/Locality.lean` `cor_4_7` (wave 12). Unconditional in `SpacesVerified/` (wave12/verified). |
| Thm 4.8 | `thm:relative_perf_iff_smooth_locally` | P | **Over algebraic spaces, unconditional**: `Spaces/RelPerfect/Locality.lean` and `SpacesVerified/RelPerfect.lean` (wave12/verified): ⇔ as stated, the needed quasi-affineness of étale maps out of affines by Zariski's main theorem (082J) and Lemma 4.4. |

### §5 Relatively quasi-perfect complexes

| # | label | status | note |
|---|---|---|---|
| Def 5.1 | `def:quasi_perf` | D (over algebraic spaces: `Spaces/RelativePerfect.lean` `IsQuasiPerfect`, wave 6) | `IsQuasiPerfect` |
| Lem 5.3 | `lem:quasi-perfect_bounded` | P | **Over algebraic spaces, unconditional, as stated**: `Spaces/QuasiPerfect/Bounded.lean` `lemma_5_3_tensor` (1), `lemma_5_3_bounded` (2), `SpacesVerified/QuasiPerfect.lean` (wave 11); claim (3) `lemma_5_3_pseudoCoherent_unconditional`, `lemma_5_3_dbCoh_unconditional` (wave13/verified; Stacks 0D0S for `smallEtaleDerivedSheafHom`, `SpacesVerified/InternalHomCoherence.lean`); non-vacuity of (3): `lemma_5_3_pseudoCoherent_nonVacuity` (`f = 𝟙`, `𝟙^× ≅ id`, `𝒪_X` coherent on a Noetherian space; `SpacesVerified/QuasiPerfectNonVacuity.lean`). |
| Lem 5.4 | `lem:neeman2023cor5_10` | P | **Over algebraic spaces, unconditional**: `SpacesVerified/BoxGeneration.lean` `lemma_5_4_unconditional : Lemma54Statement` (wave 11), the paper's statement; GL26's cover argument (`Spaces/BoxGeneration/Lemma54.lean`) with Lemma 3.2 for the quasi-affine `U → T` (an affine étale cover is quasi-affine, Stacks 082J, in place of Lemma 2.17). |
| Prop 5.6 | `prop:preservation_of_perfect` | P | **Over algebraic spaces, unconditional, as stated**: `proposition_5_6_unconditional` (`SpacesVerified/QuasiPerfectRest.lean`, with `lemma_5_4_unconditional`), from `Spaces/QuasiPerfectRest/Preservation.lean` (wave 14).  Deviation: `Y₁`, `Y₂` qcqs added (Definition 5.1 and 09IY need them). |
| Lem 5.7 | `lem:f_perf_implies_perf_preserved` | P | **Over algebraic spaces, unconditional, as stated**: `gl26_lemma_5_7_unconditional : Lemma57Statement` (`SpacesVerified/Properness.lean`, wave13/verified), from `Spaces/Properness/Lemma57.lean` with Prop 3.12 (3)⇒(1). |
| Lem 5.9 | `lem:neeman23lem5_3` | P | **Over algebraic spaces, unconditional**: `Spaces/QuasiPerfect/Neeman53.lean` `lemma_5_9` (natural in `P`; `X` only quasi-separated), `SpacesVerified/QuasiPerfect.lean` `gl26_lemma_5_9_unconditional` (wave 11). |
| Lem 5.10 | `lem:Ballard_relative_perf_implies_dual_is_such` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_5_10_unconditional` (`SpacesVerified/QuasiPerfectRest.lean`), from `Spaces/QuasiPerfectRest/Ballard.lean`, with Stacks 08J9 on spaces proved there (wave 14).  `R𝓗om` is the sheaf internal Hom; for pseudo-coherent `E` and `f^×P ∈ D^+_qc` it lies in `D_qc` and agrees with the `D_qc` one (Lemma 2.11). |
| Lem 5.11 | `lem:f-quasi-perfect_via_small_coproducts` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_5_11_unconditional` (`SpacesVerified/QuasiPerfectRest.lean`), from `Spaces/QuasiPerfectRest/SmallCoproducts.lean` (small = `Type u`-indexed), with both directions of Neeman 1996 Theorem 5.1 from Mathlib (`FourierMukai/Prelim/Neeman51.lean`) (wave 14). |
| Prop 5.12 | `prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor` | P | **Over algebraic spaces, unconditional, as stated**: `proposition_5_12_unconditional` (`SpacesVerified/Dualizable.lean`, wave13/verified, item 11), from `Spaces/QuasiPerfectRest/Proposition512.lean` `proposition_5_12`: for `f` qcqs with `X` quasi-compact and `E` f-quasi-perfect, the canonical map `tensorComparisonQcNatTrans` (`Prop512Perfect.lean`, natural in `B`) `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B → 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism for all `G`, `B` (wave14/gl26-prop512).  Proof as in GL26: the perfect case `prop_5_12_perfect` (Stacks 0FPV) on shifts of a compact generator, then AxiomMath's `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall` with Lemma 5.11.  Deviations: GL26 says "there exists an isomorphism", here the canonical one; coherators `adjY`, `adjX` are arguments.  Inputs: those of Lemma 5.11 and `prop_5_12_perfect`.  Part (I) unconditional: `prop_5_12_perfect_unconditional` (`SpacesVerified/Dualizable.lean`). |
| Lem 5.13 | `lem:zero_iff_pushforward_zero` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_5_13_unconditional` (`SpacesVerified/QuasiPerfectRest.lean`), from `Spaces/QuasiPerfectRest/Zero.lean` (wave 14); GL26's "`P^∨` is a compact generator" replaced by a thick-envelope step (Lemma A.9) using the same facts. |
| Lem 5.14 | `lem:upper_shriek_preserves_Dplusqc` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_5_14_unconditional` (`SpacesVerified/QuasiPerfectRest.lean`), for `f^! = Lj^*p^×` and any Nagata compactification, which does not matter by `nonempty_upperShriek_iso` (`SpacesVerified/Duality/Domination.lean`) (wave 14). |
| Lem 5.15 | `lem:upper_shriek_coherent_cohomology` | — | |
| Prop 5.16 | `prop:ballard_quasi_perfect_involution` | P | **Over algebraic spaces, unconditional, as stated**: `proposition516Statement_holds_unconditional` (GL26's form) and `proposition_5_16_unconditional` (general form) (`SpacesVerified/Dualizable.lean`, wave13/verified, item 14), from `Spaces/QuasiPerfectRest/Proposition516.lean` `proposition516Statement_holds` (GL26's hypotheses) and `proposition_5_16` (more generally, `f` qcqs and `E` f-quasi-perfect: GL26's properness, Noetherianity and pseudo-coherence only compare its bold 𝐑𝓗om, the internal Hom of `D_qc`, with the sheaf Hom); ν = `bidualNu` (tensor/hom, switch, tensor/hom).  Proof: `Rf_*(- ⊗ P)` reflects isomorphisms (Lemma 5.13), and `Rf_*(ν_E ⊗ P)` is invertible (`prop516PushStatement`, `BidualityPush.lean`: internal Homs by their universal property, twisting by a dualizable `P` (08J9, Lemma 2.10), `Rf_*` and `f^×` (Lemma 5.9), Stacks 0FPV, 08IN); this replaces the two identifications GL26 leaves to the reader.  Non-vacuity: `proposition_5_16_zero` (wave14/gl26-prop512). |
| Thm 5.18 | `thm:adjoint_dqc_for_f-quasi-perfect` | C (as stated, from tagged AxiomMath inputs only; unconditional form for SpacesVerified) | **Over algebraic spaces**: `Spaces/QuasiPerfectRest/Theorem518.lean` `theorem_5_18`: `Rf_*((-) ⊗^L 𝐑𝓗om(E, f^×𝒪_X)) ⊣ E ⊗^L Lf^*(-)` on `D_qc`, for `f` qcqs with `X` quasi-compact and `E` f-quasi-perfect pseudo-coherent (GL26's properness and Noetherianity are not used).  GL26's proof: Props 5.12, 5.16, Lemma 5.10.  It has the shape of the premise of Lemma 9.5 and Prop 9.6 (wave14/gl26-prop62-converse). |

### §6 Properness and base change

| # | label | status | note |
|---|---|---|---|
| Lem 6.1 | `lem:boundedness_via_coaisle` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_6_1_unconditional`, `lemma_6_1_minus_unconditional` (`SpacesVerified/Properness.lean`), from `Spaces/Properness/Coaisle.lean` (wave 13); `Dbcoh.Lemma61Statement` is now proved from it (`lemma61Statement_of_lemma_6_1`, wave 14). |
| Prop 6.2 | `prop:stacky_all_coincide` | C (as stated, from tagged AxiomMath inputs and Prop 3.12, proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Properness/Converse.lean` `proposition_6_2 : Proposition62Statement` (both directions and boundedness), `proposition_6_2_mpr` (⇐), `isRelativelyPerfect_of_isQuasiPerfect` (core: `f` qcqs, `X` quasi-compact, `E` pseudo-coherent, bounded above, quasi-perfect) (wave14/gl26-prop62-converse); ⇒ also `proposition_6_2_mp_unconditional` (`SpacesVerified/Properness.lean`).  Deviation in the proof of ⇐ (docstring): no étale localization (Lemma A.7, Lemma 2.19, flat base change not used); for `A ∈ D^b_qc(X)`, `E ⊗ Lf^*A` is bounded below by Lemma 6.1 on a compact generator `G`, since `Hom(G[t], E ⊗ Lf^*A) ≅ Hom(Rf_*(G[t] ⊗ K₀), A)` (Thm 5.18) and `Rf_*(G ⊗ K₀)` is perfect (Lemma 5.10). |
| Lem 6.5 | `lem:perfectness_via_coherence` | P | **Noetherian schemes, unconditional, as stated** (schemes version, maintainer 30 Nov): `lemma_6_5_unconditional` (`SpacesVerified/Lemma65.lean`, wave13/verified) for `X = h_{T₀}`, `T₀` a Noetherian scheme of the site, `i = X.fromSpecResidueField p` (AxiomMath `schemePointRepresentative`).  Proof differs from GL26's (docstring): (⇒) Prop 3.12 and pseudo-coherence of `Ri_*𝒪 ≅ i_*𝒪` (Stacks 0CTR (5)); (⇐) Lemma 3.3 at `i` and Prop 3.12.  D(𝒪) is on the small étale site, so the passage to the Zariski site (071Q) is not needed.  Non-vacuity: `lemma_6_5_nonVacuity`. |
| Lem 6.7 | `lem:perfect_locus_open` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_6_7_unconditional` (`SpacesVerified/Lemma67.lean`, wave13/verified), with `perfectLocus_eq_forall` (some/every representative); proof via Stacks 0BYP on affine étale charts and 03IR, using fibres at residue-field points instead of the stalks of GL26's proof (equivalent by 068W).  The Noetherian hypothesis is kept as in the paper but not used. |
| Prop 6.8 | `prop:preservation_of_dbcoh` | C ((1)⇒(2) proved, unconditional; (2)⇒(1) conditional on Theorem 1.3 only) | **Over algebraic spaces**: `proposition_6_8_mp_unconditional` ((1)⇒(2)), `proposition_6_8_mpr_of_theorem_1_3` ((2)⇒(1) from `theorem_1_3Statement`, as in the paper's proof) (`SpacesVerified/Dbcoh.lean`, `QuasiPerfectRest.lean`).  Tensor of pseudo-coherent objects on a Noetherian space (09J9) proved here (`Dbcoh.isPseudoCoherent_tensorObj`). |
| Lem 6.10 | `lem:fm_cube_locally_finite_tor_dimension` | P | **Over algebraic spaces, unconditional**: `lemma_6_10_unconditional` (`SpacesVerified/Dbcoh.lean`), from `Spaces/Dbcoh/TorIndependent.lean`: all six faces Tor-independent for flat `f₁`, `f₂` (wave 13). |
| Lem 6.11 | `lem:fm_cube_flat_base_change_natural_isomorphism` | P | **over algebraic spaces, unconditional**: `Spaces/BaseChange/Cube.lean` (wave 7; inputs proved in wave 8). |
| Lem 6.12 | `lem:pushforward_coherent_support_is_image` | P | **Over algebraic spaces, unconditional**: `lemma_6_12_unconditional` (`SpacesVerified/Dbcoh.lean`), from `Spaces/Dbcoh/Coherent.lean` (proper `f`; flatness not needed) (wave 13). |
| Lem 6.13 | `lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case` | P | **Over algebraic spaces, unconditional**: `lemma_6_13_unconditional` (`SpacesVerified/Dbcoh.lean`), from `Spaces/Dbcoh/TrivialFibre.lean` (no boundedness of `K` needed) (wave 13). |
| Lem 6.14 | `lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_6_14` (`SpacesVerified/Section6.lean`, wave13/verified, item 13), from `lemma_6_14` (`Spaces/Dbcoh/Lemma614.lean`, wave14/gl26-section6-rest).  Proof without Corollary 1.4: GL26 Prop 4.5 for a tor-independent square with `s` quasi-affine (`prop_4_5_of_torIndependent`, flatness of `s` not needed), then Prop 6.8 (1)⇒(2), resp. Lemma 5.7 and Prop 5.6.  Premises `h44`, `h312` are discharged in SpacesVerified (verifier item 13). |
| Prop 6.15 | `prop:reflecting_bounded_pseudocoherence_perfectness` | C (as stated, from tagged inputs and results proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Dbcoh/Reflecting.lean` `prop_6_15_1` (Prop 4.6 on the cartesian face; any `K ∈ D_qc`, without Setup 2.20's hypotheses), `prop_6_15_2`, `prop_6_15_3` (from `h62 : Proposition62Statement`, proved by `proposition_6_2`; `Proposition312SomeClosedStatement` proved by `Lemma39.proposition_3_12_4someclosed_1_unconditional`) (wave14/gl26-section6-rest, gl26-prop62-converse).  Deviations (docstring): every perfect `P` instead of a compact generator; Lemma 6.12 not needed; (2) is a special case of (3).  Part (1) unconditional: `prop_6_15_1` (`SpacesVerified/Section6.lean`). |
| Thm 6.16 | `thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine` | C (as stated, all six conditions, from tagged inputs and results proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Dbcoh/Theorem616.lean` `thm_6_16` (`List.TFAE` of the six conditions; (5)⇒(1) through `h62 : Proposition62Statement`, proved by `proposition_6_2`); `thm_6_16_fst_of_one`, `thm_6_16_snd_of_one`, `thm_6_16_fst_one_iff_six`, `thm_6_16_snd_one_iff_six` (wave14/gl26-section6-rest, gl26-prop62-converse).  Faithfully flat = flat and surjective.  (1)⇒(5) and (1)⇔(6) unconditional: `thm_6_16_fst_of_one`, `thm_6_16_snd_of_one`, `thm_6_16_fst_one_iff_six`, `thm_6_16_snd_one_iff_six` (`SpacesVerified/Section6.lean`). |
| Cor 6.18 | `cor:noetherian_base_change_for_relative_perfectness` | C (as stated, from tagged inputs and Lemma 4.4, proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Dbcoh/Corollary618.lean` `corollary_6_18 : Statements.corollary_6_18Statement`; the halves `corollary_6_18_fst`, `corollary_6_18_snd` hold for every relatively perfect `K` (no `D^b_coh`), with flatness of the other morphism only (wave14/gl26-rel-perfect-locus).  Deviation (proof, docstring): the étale-local step is Prop 4.6 on the cartesian square between the cubes of `s ≫ t` and of `t`, instead of boundedness and Thm 6.16 (6)⇒(1). |

### §7 Mates in geometry

| # | label | status | note |
|---|---|---|---|
| Setup 7.1 | `setup:mates` | D | Mathlib adjunctions |
| Lem 7.2 | `lem:mates_bijection` | P | (2): `Prelim/Mates.lean`, definitionally Mathlib's `mateEquiv`; (1), the Hom-set square: `mates_hom_square` (`Prelim/MatesCalculus.lean`) |
| Def 7.3 | | D | `mate` in `Prelim/Mates.lean` |
| Lem 7.4 | `lem:morph_adj` | P (in `Cat`) | `lemma_7_4` (`Prelim/MatesCalculus.lean`), all four conditions as a `List.TFAE` |
| Lem 7.6 | `lem:taking_conjugates_is_taking_mates_twice` | P (in `Cat`) | `lemma_7_6`; it is Mathlib's `iterated_mateEquiv_conjugateEquiv` |
| Def 7.7 | `def:mates_double_cat` | P | **Proved** for a strict 2-category (`[Bicategory B] [Bicategory.Strict B]`): `FourierMukai/Prelim/MatesDouble.lean` `DoubleCategory`, `lAdj`, `rAdj` (Mathlib has no double categories) (wave 13). |
| Lem 7.8 | `lem:mates_double_cat_iso` | P | **Proved** for a strict 2-category: `FourierMukai/Prelim/MatesDouble.lean` `lemma_7_8 : DoubleIso (lAdj B) (rAdj B)` (identity on objects and 1-morphisms, `Bicategory.mateEquiv` on squares), `lemma_7_8_hComp`, `lemma_7_8_vComp`; Mathlib only (wave 13). |
| Lem 7.9 | `lem:conjugates_are_functorial` | P (in `Cat`) | `lemma_7_9_id`, `lemma_7_9_comp`, from Mathlib's `conjugateEquiv_id`/`_comp`; does not use 7.8 |
| Lem-Def 7.10 | `def:adj_equiv` | P (in `Cat`) | `Prelim/AdjunctionUnits.lean` (`lemmaDef_7_10`); the footnote's "representably fully faithful ⇔ fully faithful" is proved (`representablyFullyFaithful_iff`) |
| Lem 7.11 | `lem:when_mate_correspondence_preserves_isos` | P | `isIso_mate`, `isIso_of_isIso_mate`, `isIso_mate_iff` |
| Lem 7.12 | `lem:pseudofunctoriality_isos_are_conjugate` | P | **over algebraic spaces, no input**: `Spaces/BaseChange/PullPush.lean` (wave 7). Earlier: `PullPushData.lemma_7_12` (`Prelim/BaseChangeMates.lean`), over abstract pseudofunctor data whose structure isos are conjugate (Lipman 3.6.2 / Lemma 2.13 as fields); wired into `Scheme/Duality.lean` by `Scheme/DualityMates.lean` (`DerivedPseudofunctorInput.lemma_7_12`; the coherence field `pushConjugate` is now proved for squares from that input) |
| Lem-Def 7.13 | `def:upper_star_lower_star_bc` | D | `theta`, `thetaLeftMate`, `lemma_7_13` (the two descriptions agree) in `Prelim/BaseChangeMates.lean`; `theta` in `Scheme/Duality.lean` |
| Def 7.14 | `def:lower_star_upper_cross_bc` | D | `xi`, with `isIso_xi` ⇔ `isIso_theta` (`Prelim/BaseChangeMates.lean`) |
| Lem-Def 7.15 | `def:upper_star_upper_cross_bc` | D | `beta`, `betaLeftMate`, `lemma_7_15` (the two descriptions agree) (`Prelim/BaseChangeMates.lean`) |
| Lem 7.17 | `lem:base_change_mates_pasting` | P | **over algebraic spaces, no input**: `Spaces/BaseChange/PullPush.lean` (wave 7). Earlier: `lemma_7_17_theta`, `lemma_7_17_xi` (`Prelim/BaseChangeMates.lean`), over the same abstract data; without Lemma 7.8, via Mathlib's `mateEquiv_vcomp`; for `Duality.lean`'s maps: `DerivedPseudofunctorInput.lemma_7_17_theta`, `lemma_7_17_lowerStarUpperCross` |
| Lem 7.19 | `lem:etale_presen_bc` | P | **Over algebraic spaces, unconditional**: `lemma_7_19_unconditional`, `isIso_theta_of_isFlat_unconditional` (`SpacesVerified/Mates.lean`), from `Spaces/Mates/BaseChange.lean`, for fibered squares of qcqs spaces, as intended (maintainer, 29 Nov) (wave 13). |
| Lem 7.20 | `lem:characterize_tor-independence` | P | **Over algebraic spaces, unconditional, as stated** (fibered squares, maintainer 29 Nov): (1)⇔(2), (3)⇒(1), (3)⇒(2) `lemma_7_20_*_unconditional` (`SpacesVerified/Mates.lean`); (1)⇒(3) `lemma_7_20_one_imp_three_unconditional` (`SpacesVerified/Lemma720Charts.lean`), by GL26's proof: charts, Lank 2026c Prop 1.4 (`Mates.essentialDensity`), the affine step (Lipman 3.10.3.1, `Lemma720Affine.lean`), Stacks 0FXV and 08IQ. |
| Lem 7.21 | `lem:tor-independence_and_beta_pasting` | P | **Over algebraic spaces, unconditional**: `lemma_7_21_unconditional`, `lemma_7_21_one_unconditional`, `lemma_7_21_two_unconditional` (`SpacesVerified/Mates.lean`), from `Spaces/Mates/BaseChange.lean`; abstract form `PullPushData.lemma_7_21_beta` (wave 13). |

### §8 Derived reflexivity, §9 Base change for adjoints

| # | label | status | note |
|---|---|---|---|
| Def 8.1 | `def:homologically_reflexive` | D | **Over algebraic spaces**: `Spaces/Reflexive/Basic.lean` `IsDerivedReflexive` (canonical map `reflexMap`, the transpose of braiding followed by evaluation, as in GL26's remark; `IsBoundedPseudoCoherent`) (wave14/gl26-section8). |
| Lem 8.3 | `lem:derived_reflexive_by_covers` | C ((1)⇔(3)⇔(4), (1)⇒(2) and the last claim proved from tagged inputs; (2)⇒(1) open) | **Over algebraic spaces**: `Spaces/Reflexive/Lemma83.lean` `lemma_8_3` ((1)⇔(3)⇔(4), as stated), `IsDerivedReflexive.nonempty_iso` ((1)⇒(2)), `isDerivedReflexive_iff_of_iso` (the last claim, for every space and every `E`, proved directly), `lemma_8_3_of_twoImpOne` (the full equivalence from `lemma_8_3_twoImpOneStatement`); key step `pull_map_reflexMap_comp` (`Pullback.lean`: the canonical map commutes with `Lf^*`) (wave14/gl26-section8).  **Open**: (2)⇒(1) (Avramov–Iyengar–Lipman II, Prop 1.3.3; needs the full build, verifier item 17).  One new input `EtalePullbackSheafHomInput`. |
| Lem 8.5 | `lem:involution_for_f_perfect` | C (conditional on Lemma 5.15; Lemmas 5.7 and 5.3 (3) are proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Reflexive/Involution.lean` `lemma_8_5`: the canonical map is an isomorphism and `E` is derived `f^!𝒪_X`-reflexive, for every Nagata compactification defining `f^!`; uses `proposition_5_16` and the bridge between the two internal Homs (`QcBridge.lean`: `bidualNu_eq_qcReflexMap`, `isIso_qcReflexMap_iff`, Lemma 2.11), so Lemma 8.3 (2)⇒(1) is not needed (wave14/gl26-section8).  Deviations (docstring): flatness of `f` is not used; `f` separated of finite presentation (`IsNoethSepFpHom`, which follows from GL26's hypotheses).  Premise `Lemma515Statement` (GL26 Lemma 5.15, as stated). |
| Lem 9.1 | `lem:base_change_relative_formula` | C (from two precisely stated base-change premises) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/UpperTimes.lean` `lemma_9_1_of` (the mate `β` of `θ⁻¹` invertible on all of `D_qc`), `lemma_9_1_of_iso` (transported to `f^!`), from `EtaleChartBaseChange f` (Lemma 2.23, second part, case (1), applied with the base-changed proper morphism of finite Tor dimension, as the maintainer confirmed) and `AffineBaseChange f` (Stacks 0E5I (1)); the cube is taken over an affine chart (wave 14).  **To do in `SpacesVerified`**: 0E5I (1) from AxiomMath, Lemma 2.23 case (1) on all of `D_qc` for étale maps from affines, and the identification of `β` with `upperTimesBaseChange` / AxiomMath's base change map. |
| Lem 9.2 | `lem:base_change_relative_dualizing_complex` | C (proved for E perfect; the f-perfect case open) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/RelativeDual.lean` `relativeDualBaseChange`, `isIso_relativeDualBaseChange_iff`, `lemma_9_2_perfect_of` (E perfect, via Lemma 2.16 (1)) (wave 14).  **Open**: E ∈ D^b_coh f-perfect, as stated; needs the duality maps of Stacks 0E58/0GG4/0GG5, 0E5L and 0H9A for spaces and the compatibility diagram of the proof. |
| Prop 9.3 | `prop:right_adjoint_pullback` | C (factorized: from Lemma 9.2 for the kernel and Prop 5.12 at G = 𝒪) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/Transform.lean` `transform` (`Φ_K`), `transformAdj` (`Φ_K ⊣ Rp₁_*𝐑𝓗om(K, p₂^×-)`, no premise), `prop_9_3_of` (the paper's adjunction from Lemma 9.2 for `K` and Prop 5.12 (II) at `G = 𝒪`) (wave 14).  Not rendered: the "in particular" clauses (need Lemma 5.15).  Tensor factors in the order of GL26's proofs. |
| Cor 9.4 | `cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh` | C (conditional on Proposition93KernelStatement only, which rests on Lemma 5.15) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/Corollary94.lean` `Corollary94Statement` (every right adjoint of `Φ_K` on `D_qc` preserves `D^b_coh`; `R ≅ Φ_{K'}` is Prop 9.3 at `t = 1`), `corollary_9_4_of : Proposition93KernelStatement → Corollary94Statement` (wave14/gl26-section10).  GL26's proof: `K` is quasi-perfect (Prop 6.2), `R ≅ Φ_{K'}` by Prop 5.12 at `G = 𝒪`, `K'` relatively perfect (Lemma 5.10, Prop 6.2), then the argument of Prop 6.8.  **Open**: `Proposition93KernelStatement` (`K' = 𝐑𝓗om(K, f^×𝒪)` is in `D^b_qc` and pseudo-coherent; Lemma 5.15). |
| Lem 9.5 | `lem:left_adjoint` | C (from tagged AxiomMath inputs; hypothesis in the quasi-perfect form) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/Transform.lean` `lemma_9_5`: `Φ_{K'} ⊣ Φ_K` on `D_qc`, `K' = 𝐑𝓗om(K, p₁^×𝒪_{Y₁})`, for `p₁` qcqs, `Y₁` quasi-compact, `K` pseudo-coherent and `p₁`-quasi-perfect, by `lemma_9_5_of` and `theorem_5_18` (wave14/gl26-prop62-converse).  Deviation (docstring): GL26 assumes Setup 2.20 and `K` relatively perfect over `Y₁` and deduces `p₁`-quasi-perfectness (Lemma 5.7); the hypothesis here is that conclusion, so GL26's form follows with `Properness.lemma_5_7_of_proposition_3_12`. |
| Prop 9.6 | `prop:left_adjoint_pullback` | C (factorized: from Lemma 9.2 alone) | **Over algebraic spaces**: `Spaces/BaseChangeAdjoints/Transform.lean` `prop_9_6_of_lemma_9_2` (from `h92` = Lemma 9.2, with Theorem 5.18 plugged in), `prop_9_6_of` (wave 14). |

### §10 Full faithfulness and equivalences, §11 Elliptic fibrations

| # | label | status | note |
|---|---|---|---|
| Lem 10.1 | `lem:fm_cube_pullback_natural_isomorphism` | P | **Over algebraic spaces, unconditional**: `lemma_10_1_unconditional` (`SpacesVerified/BaseChange.lean`, wave13/verified): `lemma_10_1_of_flatBaseChange` (`Spaces/BaseChange/Cube.lean`) with its face hypothesis proved from AxiomMath's Tor-independent base change (08IR).  Difference: Setup 2.20's Noetherian/proper/flat hypotheses are replaced by those the proof uses (`f'₂` flat, `t₁`, `t'` qcqs), which follow from Setup 2.20 by base change (that implication is not formalized), as for Lemma 6.11; objectwise on `D_qc`. |
| Lem 10.2 | `lem:integral_transform_is_morphism_of_adjoints` | P | **Over algebraic spaces, unconditional, on `D_qc`**: `lemma_10_2_qc_unconditional`, the unit and counit squares, `lemma_10_2_qc_of_isFlat_unconditional` (`α^K`, `β^K` isomorphisms and mates) (`SpacesVerified/Lemma102.lean`, wave13/verified), from `Spaces/BaseChange/Lemma102.lean` (wave 14), with the cube hypotheses of Lemmas 6.11 and 10.1.  Abstract form: `FMCube.lemma_10_2`. |
| Prop 10.5 | `prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms` | C (for every pair of adjunctions; GL26's are those of Prop 9.3, factorized there) | **Over algebraic spaces**: `Spaces/DescentAscent/Proposition1012.lean` `proposition_10_5`: for a cube with flat `f'_i`, `t'` qcqs and `K, K' ∈ D_qc`, and every pair of adjunctions `Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}`, the mate of `α^{K'}` is an isomorphism; categorical core `isIso_mateEquiv_symm_of_isIso` (`Ascent.lean`), with Lemma 10.2 for `K'` (wave14/gl26-section10). |
| Lem 10.9 | `lem:equivalences_induced` | C (fully faithful case from tagged inputs and Prop 3.12; equivalence case conditional on Proposition93KernelStatement, i.e. on Lemma 5.15) | **Over algebraic spaces**: `Spaces/DescentAscent/Lemma109.lean` `Lemma109Statement` (as stated), `lemma_10_9_core` (needs only `K ∈ D_qc` pseudo-coherent; (2)⇒(1) for equivalences without Cor 9.4), `lemma_10_9_fullyFaithful`, `lemma_10_9_of_corollary_9_4` (with `corollary_9_4_of`), `lemma_10_9_generator` (the "in particular" clause); categorical core `Spaces/DescentAscent/Generation.lean` (wave14/gl26-section10).  Deviation (proof): Perf ⇒ D_qc through the right adjoint (Neeman 1996 Thm 5.1) instead of the left adjoint; flatness unused. |
| Prop 10.11 | `prop:descent` | — | |
| Prop 10.12 | `prop:ascending` | C (fully faithful case from tagged inputs and results proved in SpacesVerified; equivalence case conditional on Corollary 9.4) | **Over algebraic spaces**: `Spaces/DescentAscent/Proposition1012.lean` `Proposition1012Statement` (as stated), `proposition_10_12_fullyFaithful` (premises Prop 3.12, Lemma 4.4, Lemma 3.2, proved in SpacesVerified), `proposition_10_12_of_corollary_9_4` (wave14/gl26-section10).  Deviation (proof): no Prop 9.3 at `t`, no Prop 10.5, no Lemma A.7; Lemma 10.9 over `S'`, ascent on `D_qc` (`ascent_dqc`: unit and counit of a right adjoint tested on the essential images of `Lt_i^*`, which detect zero by Lemma 3.2), then Lemma 10.9 over `T`. |
| Thm 10.13 | `thm:descent_ascent` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.theorem_10_13Statement` (wave 7); earlier: `theorem_1_6Statement`; for a separated base this is GLMP25 Thm 6.11 |
| Lem 11.1 | `lem:ideal_sheaf_relatively_perfect` | — | used as a hypothesis shape in `theorem_1_7Statement` |
| Prop 11.4 | `prop:derived_pullback_ideal_sheaf` | T | `theorem_1_7Statement` |

### §12 Openness of loci

| # | label | status | note |
|---|---|---|---|
| Def 12.1 | `def:fm_locus` | D | `FM`, `fm` |
| Lem 12.2 | `lem:independence_for_rep_with_ff_or_eq` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.lemma_12_2Statement` (wave 7); earlier: `lemma_12_2Statement` |
| Thm 12.3 | `thm:openness_for_equivalence_fullfaithful_dbcoh` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.theorem_12_3Statement` (wave 7); earlier: `theorem_12_3Statement` |
| Cor 12.4 | `cor:deform` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.corollary_12_4Statement` (wave 7); earlier: `corollary_12_4Statement` |
| Cor 12.5 | `cor:FM_partners_detects_surjectivity` | — | |
| Lem 12.7 | | — | |
| Prop 12.8 | `prop:relatively_perfect_locus` | C (as stated, from tagged inputs and results proved in SpacesVerified) | **Over algebraic spaces**: `Spaces/Locus/Proposition128.lean` `proposition_12_8` (both loci `relPerfLocusFst`, `relPerfLocusSnd` are open), `relPerfLocusFst_eq_forall` (some representative = every representative, so GL26's `t_p` is covered); support in `Spaces/Locus/OpenSubspace.lean`, `CompactGenerator.lean` (wave14/gl26-rel-perfect-locus).  Premises: Lemma 6.7, Prop 3.12, Lemma 3.2 (proved in SpacesVerified), Prop 6.2 (proved).  Deviations (docstring): any compact generator of `D_qc(Y₁ ×_S Y₂)` instead of the box product; Lemma 5.7 and Prop 6.2 where GL26 cites Thm 1.3; flat base change where GL26 cites 08IQ/08IR; the inclusion `|S| ∖ S₁ ⊆ |f₁|(|Y₁| ∖ U)` follows the changed proof (maintainer, 30 November 2026). |
| Thm 12.9 | `thm:fm_locus_weak_approx` | T | **stated over algebraic spaces**: `Spaces/Statements/Main.lean` `Spaces.Statements.theorem_12_9Statement` (wave 7); earlier: = Thm 1.2 |

### Appendices

| # | label | status | note |
|---|---|---|---|
| Lem A.1 | `lem:BNP_weak_version_for_glueing` | P | **Proved as stated** (abstract recollement, coproduct universe `w`): `Spaces/AppendixA/Gluing.lean` `lemma_A_1`, `lemma_A_1_core` (wave 13).  The hypotheses `Hom(G'[-n], G') = 0`, `m > 0` and "`G_U` generates" are kept but not used (nor by GL26's proof).  Existence of the compactly generated `t`-structures is not part of the statement, as in A.9. |
| Lem A.2 | `lem:support_for_pullback` | P | **Over algebraic spaces, unconditional**: `lemma_A_2_unconditional` (`SpacesVerified/AppendixA.lean`), from `Spaces/AppendixA/Support.lean` (`lemma_A_2_general`: any `f`, any `T`; qcqs hypotheses not needed) (wave 13). |
| Lem A.3 | `lem:support_for_pushforward` | P | **Over algebraic spaces, unconditional**: `lemma_A_3_unconditional` (`SpacesVerified/AppendixA.lean`), from `Spaces/AppendixA/Support.lean` (wave 13). |
| Lem A.4 | `lem:spacey_recollement` | P | **over algebraic spaces, unconditional**: `Spaces/LP26/Recollement.lean` `lemma_A_4` (wave 8): the open–closed recollement of `D_qc,W(X)`, constructed here. |
| Lem A.6 | `lem:etale_nbhd_preferred_class_equivalences` | P | **over algebraic spaces, unconditional**: `Spaces/LP26/Recollement.lean` `lemma_A_6`, `lemma_A_6_bounded`, for every closed `W ⊆ Z` (wave 8). |
| Lem A.7 | `lem:pullback_compact_generator` | P | **Over algebraic spaces, unconditional, as stated**: `lemma_A_7_unconditional` for every quasi-affine `f` (`SpacesVerified/AppendixA.lean`): `lemma_A_7_of_conservative` (GL26's proof) with `lemma_3_2_unconditional` (wave 13). |
| Lem A.8 | `lem:etale_nbhd_preferred_class` | P | **Over algebraic spaces, unconditional**: `lemma_A_8_unconditional` (`SpacesVerified/AppendixA.lean`); statement as in the paper (`PEC` as in `Supported.lemma_A_9_preferred`), proved from Lemma A.9 (`pec_of_qcqs`), which the tree proves without A.8 (supported 0GFI); the PEC hypotheses on `U`, `Y` are unused.  GL26's gluing proof is not formalized (wave 13). |
| Lem A.9 | `lem:preferred_eq_class` | P | **Over qcqs algebraic spaces, unconditional**: `Spaces/Supported/CompactGeneration.lean` (generation, compacts = perfects, classical generation); preferred class for every closed `T` with quasi-compact complement: `Spaces/Supported/Preferred.lean` `lemma_A_9_preferred` (supported Stacks 0GFI, `Spaces/Supported/Detecting.lean`), unconditional in `SpacesVerified/Detecting.lean` (wave 9).  Difference: the existence of the compactly generated `tG` is not part of the statement. |
| Def B.1 | `def:cat_with_trans` | D | Mathlib's `HasShift C ℤ` and `Functor.CommShift` stand in |
| Lem B.2 | `lem:trans_is_2-cat` | P | `Prelim/TransTwoCategory.lean`: `Trans.instBicategory` (strict, `Trans.instStrict`), `Trans.forget : StrictPseudofunctor TransCat Cat`, `lemma_B2_faithful`, `lemma_B2_unique` (the 2-cell data is determined by lying over `Cat`); translations are endofunctors (the paper's autoequivalences form a full sub-bicategory with the same structure) |
| Def B.3 | | — | |
| Lem B.4 | `lem:equiv_transadj` | P | `Trans.lemma_B4` (`Prelim/TransTwoCategory.lean`), all five conditions, (5) as a `Bicategory.Adjunction` in `Trans` (no deviation); universe-polymorphic unit/counit form `Trans.lemma_B4_unitCounit` (`Prelim/AppendixB.lean`) |
| Lem B.5 | `lem:adj_and_equiv_in_trans` | P | `Trans.lemma_B5_existsUnique` (T, T′ autoequivalences, as in the paper), `Trans.lemma_B5_equivalence`; left-adjoint variant not done |
| Def B.6 | `def:trinat_trans` | D | `Trinatural` (`Prelim/Triangulated.lean`) |
| Lem B.7 | `lem:transnat_is_trinat` | P | `lemma_B7`, `lemma_B7_natTrans` (also ⇔ Mathlib's `NatTrans.CommShift` ⇔ `RelativeFM.Trinatural`); triangulatedness of F, G not needed |
| Def B.8 | `def:triang` | D | Mathlib's pretriangulated categories and `Functor.IsTriangulated` |
| Def B.9 | | D | `Prelim/Triangulated.lean` cites "B.9" and "B.11" |
| Lem B.10 | `lem:triadjoint_iff_adjoint` | P | `lemma_B10_exists`, `lemma_B10_unique` (stronger: uniqueness of the whole `CommShift ℤ` from trinaturality of the unit), `lemma_B10_equivalence`; the manuscript's "(G,ζ) ⊣ (F,ξ)" is a typo for (F,ξ) ⊣ (G,ζ), confirmed by the author |
| Lem C.1 | `cmp:lem:units` | P | `Prelim/AdjunctionUnits.lean` (`lemma_C_1`, `Adjunction.twist`): (1) in any bicategory (`Bicategorical.twist`), (2) in `Cat`; the Aut(G)-torsor half of the remark after it is proved; transfer to `Triang` not proved |
| Def C.3 | `cmp:def:induced` | — | |

## LP26, *Gluing weak approximability along recollements*

All of §2–§4 and Theorem 1.1 are proved, scheme-agnostically, in `WeakApprox/`.
The geometric §5 is not; the tree records it in `results/archive/WEAK_APPROX.md`.

| # | label | status | where / note |
|---|---|---|---|
| Thm 1.1 | `thm:glueing_weak_approx` | P | applies to every recollement `D_qc,T₁(X₁) → D_qc,T(X) → D_qc,T₂(X₂)` with closed supports, `LocallySmall.{u}` of `D(𝒪_X)` proved in `SpacesVerified/LocallySmall.lean` (wave 9); **at any Hom and coproduct universes** (AxiomMath's `D(𝒪_X)`: Hom in `Type (u+1)`, sums over `Type u`): `Spaces.Stacks.theorem_1_1_univ` (wave 8, `WeakApprox/SumUniverse*.lean`); **with exactly the paper's hypotheses and no Stacks hypothesis**: `Spaces/Stacks/Corollaries.lean` `RelativeFM.Spaces.Stacks.theorem_1_1` (09SR proved from AxiomMath, wave 6); before that, `WeakApprox/Theorem11Paper.lean` `PaperHypothesesW6.theorem_1_1_paper` (pinned; only Stacks 09SR assumed; wave 6), from `PaperSetupMainMinimal.theorem_1_1`; compactly generated `t`-structures and BNP Cor 3.10(1) proved; non-vacuous (`Theorem11PaperNonVacuity`). The large-model affine endpoints are proved vacuous (`RefuteLargeCoproducts`) |
| Cor 1.2 | `cor:weak_approx_spaces` | P | **Over qcqs algebraic spaces, unconditional**: `Spaces/LP26/Corollary12.lean` `corollary_1_2`, `corollary_1_2_dqc` (pinned); standard W.A. `corollary_1_2_standard_unconditional` (`SpacesVerified/StandardWA.lean`); coherence for Noetherian `X` `corollary_1_2_coherent_unconditional` (`SpacesVerified/Coherence.lean`; CHNS Ex. 10.1.2 proved here; `IsCoherent` checked against CHNS Def 10.1.1 and LP26 §2: identical); without the paper's quasi-finite-diagonal hypothesis (stronger); non-vacuity at `Spec ℤ`. |
| Def 2.1 | `def:weak_approx` | D | `WeakApproximationData`, `PaperWeakApproximationData` |
| Lem 3.1 | `lem:closures` | P | `Basic`, `Closure`, `Shift`, `Functoriality` |
| Lem 3.3 | `lem:aisle` | P | `Aisle` |
| Lem 3.4 | `lem:iterate` | P | `PaperLemma34M2` (the `IsGenerator` form `Lemma34` was deleted in wave 8) |
| Lem 3.5 | `lem:hom_vanishing` | P | `Lemma35`, `HomVanishing` |
| Setup 4.1 | `setup:recollement` | D | `Recollement` |
| Lem 4.2 | `lem:glued` | P | `Lemma42` |
| Lem 4.3 | `lem:normalize` | P | `Lemma43`, `Lemma4323`, `Lemma433TStructure` |
| Setup 4.4 | `setup:standing` | D | `Setup44`, `Setup44Minimal`, `PaperSetup44M2` |
| Def 4.5 | `def:lift` | D | `PLift` |
| Lem 4.6 | `lem:onecell` | P | `PaperLemma46M2` (the `IsGenerator` form `Lemma46` was deleted in wave 8) |
| Prop 4.8 | `prop:closure` | P | `Proposition48`, `Proposition48Paper` |
| Def 5.3 | `def:wa_spaces` | D (over algebraic spaces) | `Spaces/LP26/Proposition58.lean` `SatisfiesWA`, `SatisfiesStandardWA` (wave 8), coproducts over `Type u`. Earlier: not yet: needs the coproduct universe of `wave8/universe-bridge`; the standard `t`-structure on `D_qc,S(X)` it uses is in `Spaces/LP26/StandardTStructure.lean` (wave 8). Earlier: |
| Lem 5.5 | `lem:compact_ext_vanishing` | P | **over algebraic spaces, unconditional**: `Spaces/LP26/HomVanishing.lean` `lemma_5_5`, `lemma_5_5_dqc`; inputs proved in `SpacesVerified` (wave 8). |
| Lem 5.6 | `lem:perf_vanishing` | P | **over algebraic spaces, unconditional**: `Spaces/LP26/HomVanishing.lean` `lemma_5_6` (without the paper's generator hypothesis); inputs proved in `SpacesVerified` (wave 8). |
| Lem 5.7 | `lem:qcqs_open_pushforward` | P | **over algebraic spaces, unconditional**: `Spaces/LP26/OpenPushforward.lean` `lemma_5_7` (weaker hypotheses than the paper's); inputs proved in `SpacesVerified` (wave 8). |
| Prop 5.8 | `prop:A8` | P | **Over algebraic spaces, unconditional**: W.A. part `Spaces/LP26/Proposition58.lean` `proposition_5_8` (wave 8); standard W.A. part `Spaces/LP26/StandardWA.lean` `proposition_5_8_standard`, unconditional in `SpacesVerified/StandardWA.lean` `proposition_5_8_standard_unconditional` (wave 9); non-vacuity on the empty space. |
| Lem 5.9 | `lem:characterize_T-_c` | P | **Over algebraic spaces, unconditional**: `Spaces/LP26/Lemma59.lean` `lemma_5_9` and the Noetherian forms, for the standard `t`-structure; the preferred-class form under standard W.A. by `inPreferredClass_standardTStructure`, `minusC_boundedC_eq_standard`, unconditional in `SpacesVerified/Coherence.lean` (wave 9). |

## Numbering that disagreed with the current GL26 manuscript

Corrected on 25 November 2026: "GL26 Theorem 1.1" → LP26 Theorem 1.1 (README,
`StatementCheck.lean`, `Scheme/Affine.lean`, `VERIFICATION.md`); Corollary 12.10 →
12.4 for `cor:deform`, including the rename `corollary_12_10Statement` →
`corollary_12_4Statement` (not pinned); Theorems 6.2 and 11.4 → Propositions; the
mates file's 7.1/7.8 → 7.2/7.11; Definition B.11 → B.9.  `results/archive/REPORT.md` is a
historical report and keeps the numbering of the version it was written against.

## Verification of this map

Produced on 25 November 2026 from commit `f7d14c0`, by label and number search
plus module headers.  A row marked P or C repeats the tree's own claim, checked
only as far as the following build of that commit goes (Lean 4.33.1, Mathlib
`v4.33.1` oleans from `lake exe cache get`, 4 cores):

| check | outcome |
|---|---|
| `lake build` (FourierMukai, WeakApprox, StatementCheck) | exit 0, 4 min 23 s; no errors, linter warnings only |
| `declaration uses 'sorry'` in the build | 0 (the nine interface targets were removed on 26 November 2026) |
| `lake env lean FourierMukai/Audit.lean` | every audited declaration depends only on `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/check_statements.sh` | OK, 17 declarations match the baseline, none depends on `sorryAx` |

The proofs behind the P and C rows were not re-read for this map.
