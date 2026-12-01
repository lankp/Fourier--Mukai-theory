# Manuscripts

The current versions of the two papers this repository formalizes, newer than their arXiv
postings.  Statements are read from here; results are cited by number and TeX label.

| paper | files |
|---|---|
| **GL26**: E. Guisado Villalgordo and P. Lank, *Relative Fourier–Mukai theory for algebraic spaces* (arXiv:2609.01298) | `GL26/main.tex`, `GL26/mainbib.bib`, `GL26/main.pdf` |
| **LP26**: P. Lank and B. Pauwels, *Gluing weak approximability along recollements* (arXiv:2610.22161) | `LP26/main.tex`, `LP26/mainbib.bib`, `LP26/main.pdf` |

The maintainer updates these files and informs the orchestrator; nobody else edits them.

Where the formalization differs from a statement or a proof of these manuscripts, the difference
is stated in the docstring of the Lean result (a paragraph starting `Deviation (statement):`,
`Deviation (proof):` or `Deviation (stronger):`), and
[`results/SUGGESTIONS.md`](../results/SUGGESTIONS.md) lists what this suggests changing, with
replacement LaTeX in the manuscripts' macros and conventions
([`LATEX_CONVENTIONS.md`](LATEX_CONVENTIONS.md)).  After a manuscript is replaced, the entries
it resolves are removed and `results/COVERAGE.md` is re-checked against the new numbering.
