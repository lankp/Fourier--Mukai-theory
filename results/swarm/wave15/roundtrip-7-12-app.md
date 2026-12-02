# Task `wave15/roundtrip-7-12-app`: statements against the manuscript, GL26 §§7, 9–12 and the appendices

Procedure 15 (d)–(e) for every numbered result of GL26 §§1, 7, 9, 10, 11, 12 and Appendices A, B, C.

For each result (use `results/COVERAGE.md` for its declarations):

1. Read the statement and proof in `manuscripts/GL26/main.tex`.  The Lean code was written
   against the text at `ce8d32e` (`git diff ce8d32e -- manuscripts/GL26/main.tex` shows where the
   two differ).
2. Compare the manuscript's statement with the Lean statement.  Classify: *identical*; *Lean
   stronger* (keep, `Deviation (stronger):`); *Lean differs* (hypotheses or conclusion).
3. If the manuscript now states what the Lean proves: delete the `Deviation (statement):` or
   `Deviation (proof):` paragraph of the docstring and the entry of `results/SUGGESTIONS.md`.
   Keep a paragraph only where a difference remains, rewritten against the manuscript.
4. If the manuscript's statement is not proved as stated: prove it (new declaration with a
   descriptive name; keep the old one only if another result uses it).
5. Correct paper numbers and labels cited in docstrings where they no longer match the manuscript.

Known points (not exhaustive):

* Section 7: the content is unchanged; notation only (`(p^\prime)^\ast`).
* Proposition 9.3 (`prop:right_adjoint_pullback`) now has two items: (1) the right adjoint
  `Φ_{K^r}` with `K^r` of (9.x) `eq:right_adj_kernel`; (2) `(K^r)_T ≅ (K_T)^r` for `t`
  quasi-affine.  Lemma 9.5 defines `K^ℓ` (`eq:left_adj_kernel`); Proposition 9.6 is
  `(K^ℓ)_T ≅ (K_T)^ℓ`.  Corollary 9.4 and Lemma 9.5 now assume `f_i` proper and flat.
* Proposition 10.5 keeps the authors' statement; the proofs of Lemma 10.9 and Propositions
  10.11, 10.12 changed (right adjoint only; mates of `α^K`, `β^K`).
* Theorem 12.9 (2) (and Theorem 1.2 (2) as proved): base change along any morphism of
  algebraic spaces.  Proposition 12.8: `f_1`, `f_2` proper with one of them flat.
* Appendix A: Lemmas A.1, A.2, A.3, A.6 are stated more generally; Lemma B.10: the uniqueness
  clause.  Appendix C (comparison with enhanced approaches) is in `COVERAGE.md`; check its rows.

Files: the `Spaces/` and `SpacesVerified/` modules of these sections, `results/SUGGESTIONS.md`
(entries of these sections only).  Not `COVERAGE.md`.  Report a table: result, classification,
what was done.

## Addendum (maintainer, 2 December 2026): the Lean follows the manuscript

For coherence, the Lean statements **and proofs** follow the manuscripts in `manuscripts/`:

* *Statements.*  Each numbered result has a declaration whose statement is the manuscript's.
  Where the tree has a more general form, keep it as the general lemma and state the
  manuscript's result as a corollary of it (principle 7); the tag without a variant string is on the
  manuscript's form.
* *Proofs.*  Where the Lean proof takes another route than the manuscript's proof, re-prove the
  result along the manuscript's route (same intermediate results, in the same order, citing the
  same lemmas of the paper), and delete the `Deviation (proof):` paragraph.  Keep the old proof
  only as the proof of a general lemma that is still used.
* *What cannot be done in this task.*  If following the manuscript needs a result that is
  missing (for example a Stacks tag absent from AxiomMath), do not work around it: report the
  result, the step of the manuscript and what is missing, and go on to the next result.
* `results/SUGGESTIONS.md` is read-only and will be deleted at the merge.  At the end no
  `Deviation (statement):` or `Deviation (proof):` paragraph should remain in your sections
  except those listed in your report with the reason.
