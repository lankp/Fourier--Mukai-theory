/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.SphericalTwist.Twist

/-!
# Index of the results of the literature

The results of other papers that are proved in the library `FourierMukai` (Mathlib only) on the
way to GL26 and LP26: the items of the master list `README.md`, "Also formalized along the way",
that belong to this library.  One namespace per source; each entry is an `alias` of the
declaration that carries the result under its descriptive name, with the number in the source
at the head of its docstring.

The rules for entries are those of `FourierMukai/Index/GL26.lean`.  The docstring of the
descriptive declaration says how the Lean statement differs from the source.

## Sources

* `SeidelThomas`: P. Seidel, R. Thomas, *Braid group actions on derived categories of coherent
  sheaves*, Duke Math. J. 108 (2001).
-/

namespace SeidelThomas

/-- **Proposition 2.10** of Seidel–Thomas (with **Definition 2.9**): the twist along a spherical
object is an equivalence.  Here for a pretriangulated category without a ground field, the twist
being given with its triangles and a right adjoint. -/
alias proposition_2_10 := RelativeFM.SphericalTwist.isEquivalence_twist

/-- **Proposition 2.10** of Seidel–Thomas (with **Definition 2.9**), over a field `k`: the twist
along a spherical object of a `k`-linear pretriangulated category is an equivalence. -/
alias proposition_2_10_linear := RelativeFM.SphericalTwist.isEquivalence_twist_of_linear

end SeidelThomas
