## Your task: `wave14/gl26-prop512` (Opus, effort: high; warm worker)

* **Proposition 5.12** (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`),
  over algebraic spaces.  Its proof uses Lemma 5.11 (`QuasiPerfectRest.lemma_5_11`,
  `pushTensorQcHomAdj`) and Lemma 2.16 (`lem:gortz_wedhorn_internal_hom`, proved over spaces),
  both in the tree.
* Then **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`) as far as it goes without
  Lemma 5.15 (`lem:upper_shriek_coherent_cohomology`, which waits for Lemma 2.23): prove the parts
  that do not need 5.15, and state the rest in factorized form with `Lemma515Statement` as an
  explicit premise.  Its other ingredients (5.3, 5.10, 5.13, 2.11, 2.22) are in the tree.

Statements and proofs: `manuscripts/GL26/main.tex` §5.  Files: `Spaces/QuasiPerfectRest/` (new
modules), import lines, audits.  Check the closure first.  Seven verification steps; `lake build
Spaces`; both statement checks.  No `lake build SpacesVerified`.
