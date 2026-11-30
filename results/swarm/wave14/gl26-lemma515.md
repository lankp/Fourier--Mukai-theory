## Your task: `wave14/gl26-lemma515` (Opus, effort: high; warm full-build session)

Direct tasks, week 1 of the December timeline (`results/SWARM.md`), in `SpacesVerified`:

1. **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`), over algebraic spaces.  Its proof uses
   Lemmas 2.21, 2.23 on `D^+` (your `rho`, `lemma_2_21_dplus`, `shriekBaseChange`,
   `lemma_2_23_shriek_etale`), Lemma 2.19 and Lemma 5.14 — all in the tree.  This unblocks
   Proposition 5.16, Theorem 5.18 and Lemma 8.5.
2. **Lemma 2.21, cases (1)–(3)** and the finite-tor-dimension clauses (2.23 case (1), the `σ`
   clause of 2.24): Neeman 5.14–5.18 and his §6, proved for algebraic spaces only as far as GL26
   needs them (nothing assumed).  Report the plan and its size before writing anything large.
3. Existence of the composite compactification (`RhoData`) from Nagata (0F4D), if (2) needs it.

Statements: `manuscripts/GL26/main.tex`.  Files: `SpacesVerified/Duality/` (new modules),
`SpacesVerified.lean`, `StatementCheckVerified.lean`; re-record the `--verified` baseline for
additions only, after merging the latest `formalization`.  Seven verification steps.
