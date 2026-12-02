# Task `wave15/roundtrip-2-6-8`: statements against the manuscript, GL26 §§2–6 and §8

Procedure 15 (d)–(e) for every numbered result of GL26 §§2, 3, 4, 5, 6 and 8.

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

* Lemma 2.23 (`lem:neeman188`), second part, case (1): the paper keeps "finite tor-dimension";
  the Lean has "perfect".  The docstrings cite Stacks 068B for the comparison; that tag is
  wrong.  Find the right statement in AxiomMath or drop the tag and state the fact in words.
* Lemma 3.9 (`lem:pullback_is_perfect_iff_closed_pt`): the paper now states it for any point;
  remove the unused `IsClosedPt` argument of `lemma_3_9_unconditional` (pin change: list it).
* Lemma 3.7: the pseudocoherence descent is now by Stacks 0DL1; Lemma 6.12: proof by Lemma A.3;
  Remark 2.6: the implication $(3) \implies (4)$ cites Stacks 09MB part (2).
* Proposition 5.6: the hypothesis that `f_1`, `f_2` are morphisms of quasi-compact
  quasi-separated spaces is now in the paper.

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
