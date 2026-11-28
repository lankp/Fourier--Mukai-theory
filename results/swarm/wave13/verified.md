## Your task: `wave13/verified` (persistent verifier, Opus, high; on the kept full build)

Branch `wave13/verified` from the latest `origin/formalization`.  In priority order, commit each
verified piece as you go:

1. **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) unconditional: discharge the
   flat-base-change hypothesis of `lemma_10_1_of_flatBaseChange` (`Spaces/BaseChange/Cube.lean`)
   by AxiomMath's flat base change for algebraic spaces (stated via `TorIndependent`, outside the
   `Spaces` import list), in a new `SpacesVerified/BaseChange.lean`.
2. **Lemma 5.3 (3)** (`lem:quasi-perfect_bounded`, pseudo-coherence for Noetherian `Y`): identify
   AxiomMath's 0D0S model internal Hom complex with `smallEtaleDerivedSheafHom`, then prove claim
   (3) in `SpacesVerified/QuasiPerfect.lean`.
3. **Wave 13 inputs**: as the wave 13 tasks merge (`gl26-properness-perfect`,
   `gl26-dbcoh-preservation`, `gl26-appendix-a`, `gl26-prelim-points`, `gl26-mates-geometry`), the
   orchestrator appends their tagged inputs here; discharge each by the AxiomMath declaration it
   names and give the `SpacesVerified` forms of their headline results.
4. If time allows: **Lemma 3.6** (`lem:61`, Proposition 3.12 (6) ⇒ (1)) by one of the routes in
   your wave 12 report, proving the missing piece (for instance internal-Hom base change along
   `Ri_*` for a point) rather than assuming it.

Statements and proofs: `manuscripts/GL26/main.tex`; any deviation goes in the docstring.  Pin the
new headline declarations in `StatementCheckVerified.lean`; you may re-record the `--verified`
baseline yourself if the drift is additions only.  Seven verification steps.  Push
`wave13/verified` after each verified piece and report (if a derivation in the manuscript is
unclear, send the question; the maintainer answers).
