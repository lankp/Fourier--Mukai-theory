## Your task: `wave14/gl26-section8` (Opus, effort: high)

Direct tasks, GL26 §8 (Derived reflexivity), over algebraic spaces (AxiomMath theorems as tagged
inputs only):

* **Definition 8.1** (`def:homologically_reflexive`) and **Lemma 8.3**
  (`lem:derived_reflexive_by_covers`); both use Lemma 2.14 (`lem:faithfully_flat_is_conservative`,
  proved: `Spaces/Conservative/`).
* **Lemma 8.5** (`lem:involution_for_f_perfect`) in factorized form: it needs Lemma 5.15 and
  Proposition 5.16 (in progress elsewhere); state them as explicit premises (`…Statement`) and
  prove the rest.  Its other ingredients (2.11, 2.22, 5.3, 6.2 ⇒, Example `ex:relative_dualizing_is_bounded`)
  are in the tree or to be proved here.

Read `CLAUDE.md` first (direct tasks; literature steps proved; questions to the orchestrator;
clean code).  Statements: `manuscripts/GL26/main.tex` §8.  Files: `Spaces/Reflexive/` (new; own
`Inputs.lean`, `NonVacuity.lean`), import lines, audits, `scripts/axiommath/spaces-imports.txt`.
Check the closure first.  Seven verification steps; `lake build Spaces`; both statement checks.
