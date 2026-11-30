# wave14/gl26-spherical-twist — the Seidel–Thomas twist theorem (for GL26 Theorem 1.7)

Read `results/swarm/wave14/00-preamble.md` first.  Branch `wave14/gl26-spherical-twist` from the
latest `formalization`.  Container: the `Spaces` build only (the task is Mathlib-only).

## Target

The abstract theorem at the end of `results/swarm/wave14/gl26-theorem17-plan.md`
("E4 target statement"): in a `k`-linear pretriangulated category, the twist along a
`d`-spherical object is an autoequivalence (Seidel–Thomas, Duke Math. J. 108 (2001), Prop. 2.10,
as used in Hernández Ruipérez–López Martín–Sancho de Salas 2009, proof of Prop. 2.16).  It is a
step GL26's proof of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`) takes from the
literature, so it is proved here and recorded in the README master list.

1. First check the target statement mathematically and against the two sources: are the
   hypotheses (finite-dimensional graded Homs out of `E`, sphericity, Serre duality against `E`
   natural in the second variable, the functor `G` given by its universal property, the twist as
   a functorial cone) sufficient and not vacuous?  Adjust the statement if needed and send me the
   final form with reasons BEFORE the long proof; agree it with the §11 session
   (`session_0111iGd5nb7MnPH6FhAQCYb3`), which applies it to `D^b_coh` of a genus-one curve with
   `E = 𝒪`.
2. Prove it: left and right adjoints of the twist, the spanning class `{E} ∪ E^⊥`, full
   faithfulness on the spanning class, equivalence.  The functorial-cone issue is part of the
   task: choose a formulation (a triangulated functor `T` with a natural transformation
   `G ⟶ 𝟭 ⟶ T` giving distinguished triangles objectwise, which is what the kernel description
   provides in the application) that avoids non-functorial cones.
3. Non-vacuity: an example where all hypotheses hold (for instance a `k`-linear category of
   graded vector spaces with a suitable `E`), or the reason none is available in Mathlib and
   what is shown instead.

## Files

New `FourierMukai/SphericalTwist/` (Mathlib-only, in the default library) or
`Spaces/SphericalTwist/` if an AxiomMath categorical lemma is needed — say which and why;
the root import file and the library's `Audit.lean`.

## Report

Statement (final form), files, axioms, the seven steps, deviations from the sources, open points.
Push verified pieces as you go.  Do not edit `COVERAGE.md`.
