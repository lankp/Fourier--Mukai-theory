/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Paper index: GL26

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26;
`manuscripts/GL26/`).  This module is the index by paper number of the numbered results of GL26
that are proved in the library `FourierMukai` (Mathlib only): each entry is an `alias`, in the
namespace `GL26`, of the declaration that carries the result under its descriptive name.

```
/-- **Lemma 7.4** (`lem:morph_adj`): mates of adjoint morphisms are adjoint. -/
alias lemma_7_4 := RelativeFM.Bicategorical.<descriptive name>
```

## Rules for entries (`CLAUDE.md`, principle 7)

* One entry per numbered result, named by kind and number: `theorem_1_7`, `proposition_11_4`,
  `lemma_7_4`, `corollary_9_4`, `definition_7_13`, `remark_2_6`.  A result that is proved as
  several declarations has one entry per declaration, with a suffix naming the part
  (`lemma_7_20_one_iff_two`).  A definition of the paper is indexed in the same way (`alias`
  makes a definition for a definition and a theorem for a theorem).
* The docstring begins with the number and the TeX label, `**Lemma 7.4** (`lem:morph_adj`)`,
  checked against the manuscript, followed by one sentence stating the result.  The descriptive
  declaration keeps the number and the label in its own docstring, with the statement, the
  proof and every deviation from the paper; the entry does not repeat them.
* An entry points to the declaration that proves the result as the paper states it.  A result
  has one entry in the whole tree, in the library where that declaration is: the libraries
  `WeakApprox`, `Spaces` and `SpacesVerified` have their own modules `Index/GL26.lean` and
  `Index/LP26.lean`, with the same namespaces, so the same entry name cannot be used twice.
* An entry is not a second statement: its type is, by construction, the type of the
  declaration it names.  Pins (`StatementCheck*.lean`) stay on the descriptive names, and
  `results/COVERAGE.md` lists both names.
* Entries are added by the task that brings a directory to Mathlib's standards
  (`results/swarm/ORCHESTRATOR.md`, procedure 16), in the order of the paper, with the import of
  the module of the descriptive declaration.  Results of the literature are indexed in
  `FourierMukai/Index/Literature.lean`.

## Entries

None yet: `FourierMukai/SphericalTwist/`, the first directory brought to the standards, contains
no numbered result of GL26 (its results are indexed in `FourierMukai/Index/Literature.lean`).
-/

namespace GL26

end GL26
