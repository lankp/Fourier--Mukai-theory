/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Affine
import SpacesVerified.AppendixA
import SpacesVerified.BaseChange
import SpacesVerified.BoxGeneration
import SpacesVerified.Coherence
import SpacesVerified.CoherenceEtaleLocal
import SpacesVerified.Conservative
import SpacesVerified.Dbcoh
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.Duality.Annihilator
import SpacesVerified.Duality.BaseChange
import SpacesVerified.Duality.Chi
import SpacesVerified.Duality.Domination
import SpacesVerified.Duality.EtaleShriek
import SpacesVerified.Duality.FlatBaseChange
import SpacesVerified.Duality.Independence
import SpacesVerified.Duality.Kill
import SpacesVerified.Duality.Lemma515
import SpacesVerified.Duality.Nagata
import SpacesVerified.Duality.NonVacuity
import SpacesVerified.Duality.OpenKernel
import SpacesVerified.Duality.Projective
import SpacesVerified.Duality.ProperRestriction
import SpacesVerified.Duality.RepresentedCoherent
import SpacesVerified.Duality.RepresentedCoherentNonVacuity
import SpacesVerified.Duality.Rho
import SpacesVerified.Duality.RhoComposite
import SpacesVerified.Duality.RhoProper
import SpacesVerified.Duality.ShriekBaseChange
import SpacesVerified.Duality.ShriekBounded
import SpacesVerified.Duality.Sigma
import SpacesVerified.Dualizable
import SpacesVerified.Duality.UnboundedRestriction
import SpacesVerified.InternalHom
import SpacesVerified.InternalHomCoherence
import SpacesVerified.Involution
import SpacesVerified.Kernels
import SpacesVerified.LP26
import SpacesVerified.LP26Inputs
import SpacesVerified.Lemma102
import SpacesVerified.Lemma36
import SpacesVerified.Lemma36Point
import SpacesVerified.Lemma39
import SpacesVerified.Lemma65
import SpacesVerified.Lemma67
import SpacesVerified.Lemma720Affine
import SpacesVerified.Lemma720Charts
import SpacesVerified.LocallySmall
import SpacesVerified.Mates
import SpacesVerified.PerfectFibres
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.PointHom
import SpacesVerified.PointsSupport
import SpacesVerified.Properness
import SpacesVerified.PullbackHom
import SpacesVerified.QuasiPerfect
import SpacesVerified.QuasiPerfectNonVacuity
import SpacesVerified.QuasiPerfectRest
import SpacesVerified.ReflexiveLocus
import SpacesVerified.RelPerfect
import SpacesVerified.Section6
import SpacesVerified.Section6Rest
import SpacesVerified.Section9
import SpacesVerified.Section10
import SpacesVerified.StandardWA
import SpacesVerified.Statements
import SpacesVerified.Supported
import SpacesVerified.Theorem13
import SpacesVerified.Theorem518

/-!
# Full verification of the algebraic-space layer

Discharges every tagged AxiomMath input of the `Spaces` library by the AxiomMath
theorem it names (`SpacesVerified/Discharge.lean`, `Statements.lean`, `Affine.lean`,
`Supported.lean`, `BaseChange.lean`, `LP26Inputs.lean`, `Detecting.lean`, `Conservative.lean`,
`Duality.lean`, `InternalHom.lean`, `QuasiPerfect.lean`, `BoxGeneration.lean`, `Perfectness.lean`, `PerfectLocality.lean`,
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`,
`LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`,
`InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`,
`QuasiPerfectNonVacuity.lean`, `PointHom.lean`, `Lemma36Point.lean`, `Lemma36.lean`,
`QuasiPerfectRest.lean`, `Mates.lean`, `PointsSupport.lean`, `Lemma39.lean`, `Lemma102.lean`, `Lemma720Affine.lean`,
`Lemma720Charts.lean`, `Lemma65.lean`, `Lemma67.lean`, `Dualizable.lean`, `CoherenceEtaleLocal.lean`, `Section6.lean`, `Theorem13.lean`,
`Section6Rest.lean`, `ReflexiveLocus.lean`, `Involution.lean`, `Theorem518.lean`,
`Section9.lean`, `Section10.lean`; GL26 Lemmas
2.23 and 2.24 in `Duality/`, which imports the AxiomMath duality modules directly), so that the
results over algebraic
spaces hold unconditionally with axioms `propext`, `Classical.choice`, `Quot.sound` only.
Building it compiles AxiomMath theorem modules beyond `Spaces`' definitions; see README, "Building".
-/
