# Task `wave15/mathlib-pilot`: tools of the Mathlib-standards pass, and the pilot directory

Principle 7 of `CLAUDE.md` and procedure 16 of `ORCHESTRATOR.md`.  Mathlib-only: no AxiomMath
build is needed (`lake exe cache get`, `lake build`).

1. **`scripts/check_renames.py <table.tsv> <old-baseline> <new-baseline>`** exists (a first
   version by the orchestrator: whole-identifier substitution, comparison as sorted lines).
   Review it against the real baselines (entries that span several lines, names inside
   namespaces opened in the output, the `depends on axioms` lines), fix what is missing, and
   add `--self-test` with one passing and two failing cases (a weakened hypothesis; a new axiom).
2. **Paper index**: `FourierMukai/Index/GL26.lean` and `FourierMukai/Index/LP26.lean`
   (namespaces `GL26`, `LP26`), imported by `FourierMukai.lean`; one entry per numbered result
   proved in this library, `theorem GL26.lemma_x_y := <descriptive name>` (or `abbrev` for
   definitions), with docstring "**Lemma x.y** (`label`)".  Start with the results of the pilot
   directory; state in the module docstring how later tasks add entries (and that `Spaces` and
   `SpacesVerified` get their own `Index/` modules).
3. **Pilot: `FourierMukai/SphericalTwist/`** (five files) to the full standards: descriptive
   names, the generality the proofs give, module docstrings with the standard sections,
   `variable` blocks, no non-terminal `simp`, no linter warning in these files, attributes where
   Mathlib would put them.  Write the rename table
   `results/swarm/wave15/renames/SphericalTwist.tsv` and apply it through the whole tree
   (`StatementCheck.lean`, audits, docstrings; list the `COVERAGE.md` rows to change in your
   report).  Statements must stay identical modulo renaming, except generalizations, which you
   list separately with old and new statement.
4. **`results/swarm/wave15/STANDARDS_NOTES.md`**: what the pilot taught (what took time, which
   linters, a checklist for the next directories, an estimate per 1 000 lines), at most one page.

Verification: the seven steps; `scripts/check_renames.py` on the old and new
`results/statement-baseline.txt` (produce the new one with `scripts/check_statements.sh
--update` in your branch and say so; the orchestrator re-records it at the merge).
