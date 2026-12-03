# Task `wave15/appendix-a-gluing`: GL26 Lemmas A.8 and A.9 by the manuscript's proofs

Hard rule 3 of `CLAUDE.md` (no differences).  GL26, Appendix A (`app:preferred`).

Now: `Lemma A.9` (`lem:preferred_eq_class`) is proved directly from the supported form of Stacks
0GFI, and `Lemma A.8` (`lem:etale_nbhd_preferred_class`) is deduced from it.  The manuscript does
the opposite, and the Lean must follow it:

1. **Lemma A.8** by its proof in the manuscript: the recollement of Lemma A.4
   (`lem:spacey_recollement`) for `W`, the bound for `i^!` (the display
   `eq:i_shriek_right_amplitude`), the `t`-exact equivalence of Lemma A.6
   (`lem:etale_nbhd_preferred_class_equivalences`) applied to `Z ∩ W`, the pullback of a compact
   generator (Lemma A.7, `lem:pullback_compact_generator`), the gluing Lemma A.1
   (`lem:BNP_weak_version_for_glueing`) applied in the order written, and the two inclusions
   `eq:standard_below_glued`, `eq:glued_below_standard`.  Each step of the text is a named lemma
   or a `have` with the same content; cite the manuscript's lemma in the docstring.
2. **Lemma A.9** by the induction principle Stacks 09IT starting at the empty subspace, with
   Lemma A.8 at each step and Neeman 2024, Theorem 3.2 (iii) for the affine `V` (in the tree:
   the affine case, `Spaces/Affine/`).
3. The present proofs (A.9 from the supported 0GFI) stay only if another result uses them, as
   lemmas tagged as variants; otherwise they are removed.  The pins of A.8 and A.9 keep their
   statements.
4. Tags `@[paper GL26 "<label>"]` on A.1, A.4, A.6, A.7, A.8, A.9 and the definition of P.E.C.

Files: `Spaces/AppendixA/`, `Spaces/Supported/` and their `SpacesVerified` counterparts.  The task
`wave15/roundtrip-7-12-app` re-proves Lemmas A.2 and A.3 along the manuscript; do not edit those
two proofs, and ask the orchestrator before touching a file that task has changed.  Say first
(within the first hour) which of the steps need the full AxiomMath build; what does is handed to
a full-build session through the orchestrator.

Report as in the preamble.
