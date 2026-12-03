# Wave 16 · route audit (end-to-end verification, part 1)

Target: for every numbered result of GL26 and LP26, the declaration tagged as printed
(`@[paper GL26 "<label>"]`, no variant string or a part in parentheses) is the statement of
`manuscripts/` and its proof follows the manuscript's route (hard rule 3).  The tagged
declaration is the object of the audit; older variants may keep their own (correct) notes.

## Part A (worker with a Spaces build): `FourierMukai/`, `WeakApprox/`, `Spaces/`

For each tagged as-printed declaration in these directories:
1. its docstring begins with the number and TeX label, checked in the manuscript;
2. its docstring states no difference with the manuscript (search the module docstring and the
   declaration docstring for "instead of", "in place of", "deviation", "not used", "not
   proved", "not formalized", "open"); a note that is true of an older variant only is moved to
   that variant's docstring;
3. a note that is stale (the missing result is now proved) is rewritten to cite the proof.
Report per result: label, declaration, and one of *clean*, *fixed (stale note)*, *open
difference* (the paper's version, the Lean version, what is missing).  Do not change any
statement; docstrings only.  Files: the docstrings of those directories.

## Part B (persistent verifier, full build): `SpacesVerified/`

The same three checks on `SpacesVerified/`, and in particular the stale notes
* `Duality/RhoProper.lean`, `Duality/RhoComposite.lean`: existence of `RhoData` is proved
  (`Duality/Nagata.lean`, `nonempty_rhoData`, Stacks 0F4D);
* `Duality/Independence.lean`: the domination step is proved (`Duality/Domination.lean`,
  `exists_dominating_compactification`, `nonempty_upperShriek_iso`, Stacks 088G);
* `Duality/UnboundedRestriction.lean`: the perfectness hypothesis from finite tor-dimension
  (Neeman Corollary 5.18): cite the proof if it is in `Duality/TorLocus/`, else keep the note.
Full build after the edit (`lake build SpacesVerified`, `scripts/check_statements.sh --verified`,
`scripts/tags.py` with `SpacesVerified` built), then the same report.

Both parts: branch `wave16/route-audit-<part>` from `formalization` (dad906a or later); no
statement or baseline changes; the orchestrator updates `COVERAGE.md` from the reports.
