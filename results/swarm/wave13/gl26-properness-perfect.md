## Your task: `wave13/gl26-properness-perfect` (Opus, effort: high)

Goal: GL26 Lemma 5.7 and §6's first half over algebraic spaces (AxiomMath theorems as tagged
inputs only), on `Spaces/RelativePerfect.lean`, `Spaces/QuasiPerfect/`, `Spaces/Perfectness/`,
`Spaces/RelPerfect/`:

* **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for proper `f` of Noetherian spaces and
  pseudo-coherent `E`, `f`-perfect ⇒ `f`-quasi-perfect.  It uses Proposition 3.12 (3) ⇒ (1),
  which the persistent verifier is proving in `SpacesVerified` (wave12/verified); until it is
  merged, prove Lemma 5.7 from that implication as an explicit hypothesis of an intermediate
  theorem (the paper statement as a `def …Statement : Prop`, as `Lemma54Statement` was used), and
  report;
* **Lemma 6.1** (`lem:boundedness_via_coaisle`), **Proposition 6.2** (`prop:stacky_all_coincide`):
  for `f` proper of Noetherian spaces and `E ∈ D^-_coh(Y)`, `f`-perfect ⇔ `f`-quasi-perfect, and
  then `E` is bounded;
* **Lemma 6.5** (`lem:perfectness_via_coherence`) and **Lemma 6.7** (`lem:perfect_locus_open`).

Statements and proofs: `manuscripts/GL26/main.tex`.  Files: `Spaces/Properness/` (new; own
`Inputs.lean`, `NonVacuity.lean`), import lines in `Spaces.lean`, `Spaces/Audit.lean`,
`scripts/axiommath/spaces-imports.txt`.  If an AxiomMath result you need lies outside the
`Spaces` closure (`MilnorPatching.Relative`), state the factorized or conditional form and report
it for `SpacesVerified`.  Commit verified pieces as you go.  Seven verification steps; `lake build
Spaces`; `scripts/check_statements.sh --spaces`.  No `lake build SpacesVerified`.
