# Task `wave15/roundtrip-lp26`: statements against the manuscript, LP26

Procedure 15 (d)–(e) for every numbered result of LP26 (`manuscripts/LP26/main.tex`; rows of
`results/COVERAGE.md`, section LP26).

For each result:

1. Read the statement and proof in `manuscripts/LP26/main.tex`.  The Lean code was written
   against the text at `4dd6882` (`git diff 4dd6882 -- manuscripts/LP26/main.tex` shows where the
   two differ; numbers and TeX labels are the same).
2. Compare the manuscript's statement with the Lean statement.  Classify: *identical*; *Lean
   stronger* (keep, `Deviation (stronger):`); *Lean differs*.
3. Where the manuscript states what the Lean proves: delete the `Deviation` paragraph of the
   docstring and the entry of `results/SUGGESTIONS.md` (section LP26).  Keep a paragraph only
   where a difference remains, rewritten against the manuscript.
4. If the manuscript's statement is not proved as stated: prove it (descriptive name; keep the
   old declaration only if another result uses it), and list the pin change.
5. Correct paper numbers and labels cited in docstrings where they no longer match.

Files: the LP26 modules (`Spaces/LP26/`, `WeakApprox/`, and their `SpacesVerified` counterparts
if any; say in your report which of these you could build), `results/SUGGESTIONS.md` (LP26
entries only).  Not `COVERAGE.md`.  Report a table: result, classification, what was done.
