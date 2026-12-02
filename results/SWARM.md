# Swarm plan

How parallel Claude sessions work on this repository, and the task queue.  The
rules every session follows are in `CLAUDE.md`; this file is the plan.

## Roles

* **Orchestrator**: one Claude session with the paper sources.  It picks tasks
  from the queue below, starts one worker session per task, sends each its task
  message (the rules, the files it may touch, and the TeX of the statements and
  proofs it needs), reads each worker's branch and report, runs the verification
  steps of `CLAUDE.md` itself on the merge, compares each Lean statement with the
  manuscript, and pushes the merge to `formalization`.  It updates
  `results/COVERAGE.md` and the log below when it merges, and **updates `README.md`
  when a wave completes** (standing instruction of the maintainer; see `CLAUDE.md`,
  "Git").  It **archives every worker of a wave once that wave is merged, before the
  next wave is launched** (likewise a standing instruction).
* **Workers**: one cloud session per task, each in its own container, on its own
  branch `wave<N>/<slug>`, ending in a pushed branch and a final report.  No PRs.
* **Maintainer** (a human): has delegated merging to the orchestrator (25 November
  2026) and reads the orchestrator's report after each wave.

This replaces the earlier Ultramath arrangement (`README.md`, "How the work was
produced"), in which members wrote into `.ultramath/` and never committed.  Here a
worker commits to its own branch only, and the orchestrator's verified merge is
the unit of review.

## Choosing tasks

A task is ready when

1. every result its proof uses is P or C in `results/COVERAGE.md`, or is a
   Mathlib result, or is an allowed assumption (`CLAUDE.md`, rule 2);
2. it lives in new files, so that no two workers in a wave edit the same file;
3. its statement can be checked against the manuscript by reading it.

At most four sessions work at once, the verifier included (ORCHESTRATOR.md).  Each worker is a full session, so
cost grows linearly with the wave, and shared files (`FourierMukai.lean`,
`Audit.lean`) are the only expected conflicts.

## Environment

Worker sessions run in the cloud environment `fourier--mukai-theory`, whose
network allows GitHub, `releases.lean-lang.org` and Mathlib's
cache host `lakecache.blob.core.windows.net`, and whose setup script installs
elan, the pinned toolchain and Mathlib's oleans.  elan's own toolchain download
is refused by the session proxy, so the setup script fetches the toolchain
archive with `curl` and unpacks it into `~/.elan/toolchains/` (that is all
`elan toolchain install` does).

## Builds and workers

Full-build (`SpacesVerified`) work goes to sessions that keep the complete AxiomMath build (the
persistent verifier `session_0111iGd9FCbVBJSawK1bbwZN`); finished workers are reused for the next
task in their area (their `Spaces` build is kept); the orchestrator runs only light checks.  See
`results/swarm/ORCHESTRATOR.md`, "Builds and workers".

## History

Waves 1–9 (the categorical layer, the algebraic-space layer, LP26 completed):
[`archive/SWARM-waves1-9.md`](archive/SWARM-waves1-9.md).

## Wave 10: GL26 §2–3 over algebraic spaces (closed 28 Nov, 17:45 UTC; `wave10/verified` merged: Lemmas 2.11, 2.14, 2.15, 2.16 (1), 2.18, 2.22 and the general Lemma 3.2 unconditional; its session kept as the persistent verifier)

Launched 28 November 2026, 00:52 UTC (maintainer's exception: `wave9/verified` still running), as cloud workers, all Opus, high; briefs in `results/swarm/archive/wave10/`
(preamble `00-preamble.md`).  From the top of `results/TODO.md`, in dependency order:

| task | results | files |
|---|---|---|
| `wave10/gl26-conservativity` (`session_0111iGd9EqGEkn9JWtabwe1W`; archived; merged: 2.14, 2.15, 2.18; 3.2 for a given factorization, the rest in `wave10/verified`; 5 new inputs; verified: `lake build Spaces`, default build, audit 340 clean, both statement checks, non-vacuity (identity)) | Lemmas 2.14 (`lem:faithfully_flat_is_conservative`), 2.15 (`lem:zero_object_via_covers`), 2.18 (`lem:quasi-affine_via_diagonal`), 3.2 (`lem:quasi-affine_is_conservative`) | `Spaces/Conservative/` |
| `wave10/gl26-internal-hom` (`session_0111iGd62y3xTpdZRCZuCS3X`; archived; merged: `R𝓗om`, coherator; 2.10 (natural in `L`), 2.11, 2.16 (1); 2.16 (2) open; 3 new inputs, 3 modules added to the import list; verified: `lake build Spaces`, default build, audit 382 clean, both statement checks, non-vacuity (affine, zero objects)) | `RHom` over spaces; Lemmas 2.10 (`lem:rhom_tensor_morphism`), 2.11 (`lem:internal_hom`), 2.16 (`lem:gortz_wedhorn_internal_hom`) | `Spaces/InternalHom/` |
| `wave10/gl26-upper-shriek` (`session_0111iGd9NyeYUSKeFg71vUEW`; archived; merged: 2.22 for every compactification; 2.21, 2.23, 2.24 not attempted (AxiomMath results outside the `Spaces` closure): wave 11 `gl26-shriek-calculus`; 2 new inputs; verified: `lake build Spaces`, default build, audit 356 clean, both statement checks, non-vacuity (identity, trivial compactification)) | Lemmas 2.21–2.24 (`lem:neeman186`–`189`) | `Spaces/Duality/` |
| `wave10/verified` (`session_0111iGd9FCbVBJSawK1bbwZN`; merged `ad5082e`; kept as the persistent verifier) | the `SpacesVerified` forms of wave 10 and the general case of Lemma 3.2 (`results/swarm/archive/wave10/verified.md`) | `SpacesVerified/` |

## Wave 11: GL26 §2 (rest) and §5 over algebraic spaces (launched 04:52 UTC 28 Nov) (closed 29 Nov)

Uses wave 10's conservativity, `RHom` and `f^×`.  Cloud workers, all Opus, high, at most four at a time (with the two `verified` builds): quasi-perfect and kernels first, then box generation, pullback-hom, shriek-calculus as slots free; briefs now in `results/swarm/archive/wave11/`:

| task | results | files |
|---|---|---|
| `wave11/gl26-quasi-perfect` (`session_0111iGd8WjT87BZ5jJjBJ6ne`; archived; merged `54381a7`: 5.9, 5.3 (1)–(2); 5.3 (3) and 5.7 open (0D0S comparison; GL26 §3–4); 5 new inputs; verified: `lake build Spaces`, default build, audit 404 clean, both statement checks, non-vacuity (identity, zero object)) | Lemmas 5.3 (`lem:quasi-perfect_bounded`), 5.7 (`lem:f_perf_implies_perf_preserved`), 5.9 (`lem:neeman23lem5_3`) | `Spaces/QuasiPerfect/` |
| `wave11/gl26-box-generation` (`session_0111iGd5Y21q4AtiRceLY3ie`; merged `edce58a`, archived: 5.4 conditional on Lemma 3.2 for the projection, unconditional for `f₁` affine; 1 new input (08GE); verified: `lake build Spaces`, default build, audit 449 clean, both statement checks, non-vacuity (affine)) | Lemma 5.4 (`lem:neeman2023cor5_10`) | `Spaces/BoxGeneration/` |
| `wave11/gl26-kernels` (`session_0111iGd9YUfCZro4cSJK24uD`; archived; merged `b228f65`: 2.25, 2.26; no new inputs, 3 modules added to the import list; verified: `lake build Spaces`, default build, audit 424 clean, both statement checks, non-vacuity (identity, zero kernels)) | Lemmas 2.25 (`lem:funct_on_kernel`), 2.26 (`lem:convolution`) | `Spaces/Kernels/` |
| `wave11/gl26-pullback-hom` (`session_0111iGd8uUwHJAsLduyiRCZt`; merged `81a3d9b`, archived: 2.10 natural in `K`, `M`, `L`; 2.16 (2) stopped (inputs outside the `Spaces` closure), moved to `wave11/verified`; no new input; verified: `lake build Spaces`, default build, audit 458 clean, both statement checks, non-vacuity (zero object)) | Lemma 2.16 (2) (`lem:gortz_wedhorn_internal_hom2`): `ρ_f` invertible for `E` pseudo-coherent, `G ∈ D^+_qc`, `f` of finite Tor dimension, over spaces (from AxiomMath's ringed-space 0GM7 and affine case by étale descent); and Lemma 2.10's naturality in `K`, `M` | `Spaces/InternalHom/` |
| `wave11/gl26-shriek-calculus` (`session_0111iGd9ceBjn6Kwy76sLfgW`, launched 12:40 UTC; merged 29 Nov: χ, σ, 2.24 perfect clauses, 0E5D map, 2.23 case (2) affine; reused for `wave14/gl26-shriek-locality`) | Lemmas 2.21 (`lem:neeman186`), 2.23 (`lem:neeman188`), 2.24 (`lem:neeman189`), in `SpacesVerified` with the full build (their AxiomMath inputs lie outside the `Spaces` closure) | `SpacesVerified/Duality/` |
| `wave11/verified` (persistent verifier `session_0111iGd9FCbVBJSawK1bbwZN`, 18:06–18:41 UTC on the shared build; merged `9b6b719`: wave 11 inputs discharged; Lemmas 2.16 (2), 5.4 as stated, 2.25, 2.26, 5.9, 5.3 (1)–(2) unconditional; 193 pins) | the `SpacesVerified` forms of wave 11; Lemma 2.16 (2); Lemma 5.4 in general (after `wave10/verified`) | `SpacesVerified/` |

## Wave 12: GL26 §§3–4 over algebraic spaces (closed 28 Nov: tasks and `wave12/verified` merged; briefs in `results/swarm/archive/wave12/`)

Launched after wave 11's tasks are merged (or recorded) and archived, as cloud workers, all Opus,
high, at most four at a time; briefs now in `results/swarm/archive/wave12/`:

| task | results | files |
|---|---|---|
| `wave12/gl26-points-perfectness` (`session_0111iGd5r4TgY98XLQeKPopX`; merged, archived: 3.1, 3.3, most of 3.12, 3.4 weak; (4)⇒(1) to `wave12/verified`) | Lemmas 3.1 (`lem:23`), 3.3 (`lem:34`), 3.4 (`lem:45`), 3.6 (`lem:61`), Proposition 3.12 (`prop:perfectness`) | `Spaces/Perfectness/` |
| `wave12/gl26-perfect-locality` (`session_0111iGd7NNPTQcLVDBaw2FNn`, Opus; merged, archived: 3.5, 3.8, 3.7 but the perfect converse; 3.9 open) | Lemmas 3.5 (`lem:perf_pullback_characterize`), 3.7, 3.8, 3.9 | `Spaces/PerfectLocality/` |
| `wave12/gl26-relative-perfect` (`session_0111iGd7wH4JdDWVy5VvZLcx`, **Fable trial**; merged, archived: 4.3, 4.6, 4.7, 4.8 ⇐ and separated case; 4.4, 4.5 for a factorization. Trial: the most complete and careful report of the wave, about twice the cost of an Opus task ($33 vs $15)) | Lemmas 4.3, 4.4, Propositions 4.5, 4.6, Corollary 4.7, Theorem 4.8 (`thm:relative_perf_iff_smooth_locally`) | `Spaces/RelPerfect/` |

`wave12/verified` (persistent verifier; merged 28 Nov): discharged all wave 12 inputs; Stacks 068W on spaces; Proposition 3.12 (4)⇒(1), (3)⇒(1); Lemmas 3.4 and 3.7 as stated; Lemma 4.4, Proposition 4.5, Theorem 4.8 as stated.  Lemma 3.6 (= 3.12 (6)⇒(1)) and Lemma 2.19 in general left open.

## Wave 13: GL26 Lemma 5.7 and §6 over algebraic spaces (launched 20:55 UTC 28 Nov)

Wave 12's three tasks are merged and archived; its verified work is with the persistent verifier.
Briefs in `results/swarm/wave13/` (preamble `00-preamble.md`):

| task | results | files |
|---|---|---|
| `wave13/gl26-properness-perfect` (`session_0111iGd9Fed7EZQjnMFBqHum`, Opus; merged 29 Nov, archived: 5.7, 6.1, 6.2 ⇒ from inputs; 6.5, 6.7 to SpacesVerified) | Lemma 5.7, Lemmas 6.1, 6.5, 6.7, Proposition 6.2 (`prop:stacky_all_coincide`) | `Spaces/Properness/` |
| `wave13/gl26-dbcoh-preservation` (`session_0111iGd5xi542ZWPBUkqyNzB`, Fable; merged 29 Nov, archived: 6.8, 6.10, 6.12, 6.13 from inputs, 6.8 ⇐ from Thm 1.3) | Proposition 6.8 (`prop:preservation_of_dbcoh`), Lemmas 6.10, 6.12; if time, 6.13–6.16, Corollary 6.18 | `Spaces/Dbcoh/` |
| `wave13/gl26-appendix-a` (`session_0111iGd7cYvTtXgqYgLbqgiT`, Opus, added 21:47; merged 29 Nov, archived: A.1 proved; A.2, A.3, A.8 (via A.9) from inputs; A.7 for factorizations) | Lemmas A.1, A.2, A.3, A.7, A.8 | `Spaces/AppendixA/` |
| `wave13/gl26-prelim-points` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, added 21:47); merged 29 Nov: 2.8, 2.19 as stated, 2.9 independence; then reused for wave 14 clean-up | Lemmas 2.8, 2.9, 2.19 | `Spaces/Points/` |
| `wave13/gl26-mates-geometry` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, added 21:47); merged 29 Nov: 7.7, 7.8 (strict 2-category), 7.19, 7.21, 7.20 but (1)⇒(3), 2.13 in part; reused for `wave14/gl26-mates-spaces` | Definition 7.7, Lemmas 7.8, 2.13, 7.19–7.21; if time, Lemma 10.1's hypothesis | `Spaces/Mates/`, a new `MatesDouble` module in `FourierMukai/Prelim/` |

## Timeline (maintainer, 30 November 2026: GL26 done before the end of December 2026)

About four weeks, at most four sessions at a time.  Order by dependency (each line needs the
ones above it):

1. **1–7 Dec.**  Finish §2 (Lemmas 2.21, 2.23, 2.24 via Neeman for spaces), §5 (5.12, 5.15,
   5.16, 5.18), Lemma 7.20 (1)⇒(3), Lemmas 6.5, 6.7.
2. **8–14 Dec.**  Proposition 6.2 ⇐, Theorem 1.3, the rest of §6 (6.14–6.16, 6.18),
   Corollary 1.4; §8.
3. **15–21 Dec.**  §9 (base change for adjoints), §10 (10.5, 10.9, 10.11–10.13), Theorem 1.6.
4. **22–31 Dec.**  §12 (12.2–12.9, Theorem 1.2), §11 (Theorem 1.7, Gorenstein morphisms and
   fibre genus), the remaining remarks, final clean-up and the publication pass.

A week that slips moves the next one; the orchestrator says so in this section.

## Wave 14 (from 29 Nov, one task per free slot; briefs in `results/swarm/archive/wave14/`)


| task | results | files |
|---|---|---|
| `wave14/gl26-section5-rest` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, warm; merged 29 Nov: clean-up, 5.6, 5.13, 5.14; continues as `wave14/gl26-section5-ballard`: 5.10, 5.11 merged 29 Nov, with Neeman 1996 Thm 5.1 from Mathlib; then `wave14/gl26-points-nakayama`) | clean-up of the duplicated §6 inputs and Lemma 6.1 renderings; Lemmas 5.10, 5.11, 5.13–5.15, Props 5.6, 5.12, 5.16, Thm 5.18 | `Spaces/QuasiPerfectRest/`, `Spaces/Properness/`, `Spaces/Dbcoh/` |
| `wave14/gl26-shriek-locality` (`session_0111iGd9ceBjn6Kwy76sLfgW`, Opus, warm full build; merged 30 Nov: 0A9C, 0A9P(2), independence of the compactification, 2.21 case (4), 2.23 case (2)) | open locality of `p^×` for proper `p`; independence of the compactification; Lemmas 2.21, 2.23, 2.24 in full | `SpacesVerified/Duality/` |
| `wave14/gl26-mates-spaces` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm; merged 29 Nov: Lemma 10.2 on D_qc, Lemma 2.13 Δ and monoidal parts) | Lemma 10.2 over spaces; Lemma 2.13 (Δ and monoidal parts) | `Spaces/Mates/`, `Spaces/BaseChange/` |
| `wave14/gl26-points-nakayama` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, warm; merged 29 Nov: derived Nakayama for f.g. cohomology; bridge briefs for 2.9, 3.9 to the verifier) | Lemma 2.9 (support equality; derived Nakayama for coherent cohomology), Lemma 3.9 and Prop 3.12's closed-point variants | `Spaces/Points/`, `Spaces/Perfectness/` |
| `wave14/gl26-lemma720-converse` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, warm; merged 29 Nov: Tor from charts, both pastings of θ, the cube step; targets for Prop 1.4 and the affine step) | Lemma 7.20 (1)⇒(3) | `Spaces/Mates/` |
| `wave14/gl26-prop512` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, warm) | Props 5.12, 5.16 merged (from tagged inputs); closed 30 Nov | `Spaces/QuasiPerfectRest/` |
| `wave14/lank26c-prop14` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm; merged: Prop 1.4 proved, `Mates.essentialDensity`) | Lank 2026c Prop 1.4 (for Lemma 7.20 (1)⇒(3)) | `Spaces/Mates/` |
| `wave14/perfect-dualizable` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm; merged 30 Nov: 0FPV, `Lf^*` braided, Prop 5.12 (I)) | perfect ⇒ dualizable in `D_qc`; Prop 5.12 (I) | `Spaces/Mates/`, `Spaces/QuasiPerfectRest/` |
| `wave14/gl26-lemma515` (`session_0111iGd9ceBjn6Kwy76sLfgW`, Opus, warm full build) | Lemma 5.15 PROVED and merged 30 Nov (`lemma_5_15`); next: wiring into Lemma 8.5 and Cor 9.4, Lemma 2.23 case (1) on `D_qc`; Lemma 2.21 (1)–(3) and the finite-tor-dim clauses | `SpacesVerified/Duality/` |
| `wave14/gl26-section8` (`session_0111iGd6z8BVNkQUPrFwevgT`, Opus; merged 30 Nov) | Def 8.1, Lemma 8.3 except (2)⇒(1), Lemma 8.5 (on Lemma 5.15) | `Spaces/Reflexive/` |
| `wave14/gl26-section11` (`session_0111iGd5nb7MnPH6FhAQCYb3`, Opus; first part merged 30 Nov) | Prop 11.4, Lemma 11.1, Thm 1.7 stated; next: the ideal-sheaf identification, plan for Thm 1.7 | `Spaces/Elliptic/` |
| `wave14/gl26-section9-start` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm; merged 30 Nov: 9.1 from two premises, 9.2 for perfect E, 9.3, 9.5, 9.6 factorized) | Lemmas 9.1, 9.2; Props 9.3, 9.6, Lemma 9.5 (factorized) | `Spaces/BaseChangeAdjoints/` |
| `wave14/gl26-lemma515-p1p2` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm) | Lemma 5.15 plan piece P1 (07UB) merged (029cdae); P2 (a) moved to `wave14/gl26-lemma515` (outside the `Spaces` closure) | `Spaces/Coherence/` |
| `wave14/gl26-section6-rest` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable; merged 30 Nov) | Lemma 6.14 (as stated), Prop 6.15, Thm 6.16, Cor 1.4 (from Thm 1.3) | `Spaces/Dbcoh/` |
| `wave14/gl26-prop62-converse` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable; merged 30 Nov) | Thm 5.18, Prop 6.2 (both directions), Thm 1.3 up to `ClosedPointResidueStatement`; §6 results freed of Thm 1.3 | `Spaces/QuasiPerfectRest/`, `Spaces/Properness/`, `Spaces/Dbcoh/` |
| `wave14/gl26-rel-perfect-locus` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable; merged 30 Nov) | cleanup; Lemma 9.5, Prop 9.6 with Thm 5.18; Cor 6.18, Thm 1.5; Prop 12.8 | `Spaces/QuasiPerfectRest/`, `Spaces/BaseChangeAdjoints/`, `Spaces/Dbcoh/`, `Spaces/Locus/` |
| `wave14/gl26-section10` (`session_0111iGd7qX2NwQjzQentY6ty`, Opus, warm) | Lemma 10.9, Props 10.12, 10.5, Cor 9.4, Prop 10.11, Thm 10.13 (factorized where open) | `Spaces/BaseChangeAdjoints/`, `Spaces/DescentAscent/` |
| `wave14/gl26-lemma92` (`session_0111iGd6z8BVNkQUPrFwevgT`, Opus, warm) | Prop 9.3 in full and Prop 9.6 from `Lemma92Statement` (to re-push on the single def); then Lemma 9.2 for relatively perfect `E` by mate calculus in `Spaces` | `Spaces/BaseChangeAdjoints/` |
| `wave14/gl26-section12` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable; merged 30 Nov) | §12 from Lemma 9.2; Remarks 2.6 (modulo one statement over a field), 2.7 | `Spaces/Openness/`, `Spaces/Equivalences/` |
| `wave14/gl26-spherical-twist` (`session_0111iGd9YcbdrvRtNqWY7qrE`, Fable, warm) | the Seidel–Thomas twist theorem for Thm 1.7 | `FourierMukai/SphericalTwist/` |


## State on 1 December 2026

The timeline above was overtaken: §§2–10, §12 and the appendices are merged (`results/COVERAGE.md`);
the tasks of wave 14 listed above are merged, and later tasks of 30 Nov – 1 Dec (Lemmas 9.1, 9.2,
8.3, 12.7, 2.13, the clause audit of Lemmas 2.21, 2.23, 2.24, Propositions 9.3 and 9.6 as stated,
the assembly of Theorem 1.7, the deviations ledger) are recorded in the commit history and in
`results/swarm/archive/wave14/`.

Open (`results/TODO.md`): the paper's Question 1.1 only; Theorem 1.7 is proved
(`theorem_1_7_unconditional`, merged 1 Dec).  Last tasks of the sessions:

| session | task |
|---|---|
| `wave13/verified` (`session_0111iGd9FCbVBJSawK1bbwZN`, persistent verifier, full build) | merged 1 Dec: unconditional Props 9.3, 9.6 (as stated) and 6.8; S1, S2, S4, S5′, S5 and the field-point premises; `theorem_1_7_unconditional`; next: the end-to-end verification |
| `wave14/gl26-lemma515` (`session_0111iGd9ceBjn6Kwy76sLfgW`, full build) | merged 1 Dec: `upperTimesBeta` = the base change map of Tag 0E5D, `lemma_9_1_of_unconditional`; an elliptic fibration with nonempty base (`isEllipticFibration_nonVacuity`) |
| `wave14/gl26-section11` (`session_0111iGd5nb7MnPH6FhAQCYb3`) | merged 1 Dec: for S2, naturality and Γ-linearity of `Elliptic.homStructureObjAddEquiv` (`Spaces/Elliptic/ExtUnitLinear.lean`); free |

Idle and available: `session_0111iGd9YcbdrvRtNqWY7qrE`,
`session_0111iGd6z8BVNkQUPrFwevgT`, `session_0111iGd7qX2NwQjzQentY6ty`.

End game, in this order (maintainer, 1 December 2026):

1. **done, 1 December**: the end-to-end verification `scripts/verify_all.sh`, run by the
   verifier on commit `f9422d0`: all seven steps pass (`results/VERIFICATION_RUN.md`;
   AxiomMath's and Mathlib's compiled dependencies were reused, the five libraries of this
   repository rebuilt);
2. **next**: the maintainer revises the manuscripts from `results/SUGGESTIONS.md` (it replaces
   the generated ledger `results/DEVIATIONS.md` (deleted); the docstrings keep each deviation); the
   orchestrator installs the new versions, re-checks `COVERAGE.md` against the numbering,
   removes resolved entries, and adapts the formalization where a statement or a section
   changes (the maintainer mentioned a possible revision of §7, Mates in geometry);
3. the formalizations are brought to Mathlib's standards of naming, generality and style
   (`CLAUDE.md`, principle 7; `results/swarm/ORCHESTRATOR.md`, procedure 16);
4. pruning of the older layers (`FourierMukai/Paper/`, `FourierMukai/Scheme/`,
   `results/ASSUMPTIONS.md`, `results/OPEN_INPUTS.md`), publication.

No session is working; the verifier and the full-build session keep their builds.

## State on 2 December 2026

The maintainer's revised GL26 is installed (`manuscripts/GL26/main.tex`, commit of 2 December;
numbers and TeX labels unchanged, checked label by label against `ce8d32e`; `main.pdf` removed
until the maintainer supplies one).  LP26: the manuscript in the repository is unchanged.

Wave 15 (briefs in `results/swarm/wave15/`):

| task | session | content |
|---|---|---|
| `wave15/roundtrip-2-6-8` | `wave13/verified` (`session_0111iGd9FCbVBJSawK1bbwZN`, full build) | procedure 15 (d)–(e) for GL26 §§2–6, 8 |
| `wave15/roundtrip-7-12-app` | `wave14/gl26-lemma515` (`session_0111iGd9ceBjn6Kwy76sLfgW`, full build) | procedure 15 (d)–(e) for GL26 §§1, 7, 9–12, appendices |
| `wave15/mathlib-pilot` | `session_0111iGd9YcbdrvRtNqWY7qrE` | `scripts/check_renames.py`, the paper index, the pilot directory `FourierMukai/SphericalTwist/` |

Next, in this order: merge the pilot; `FourierMukai/Prelim/` and the other Mathlib-only
directories, one task per directory; `Spaces/` and `SpacesVerified/` directory by directory once
the round-trip audit of the directory is merged; `scripts/verify_all.sh`; pruning of the older
layers; publication.
