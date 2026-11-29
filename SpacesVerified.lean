/- Copyright (c) 2026 Formalization of Lank--Pauwels. Released under Apache 2.0 license as described in the file LICENSE. -/
import SpacesVerified.Affine
import SpacesVerified.AppendixA
import SpacesVerified.BaseChange
import SpacesVerified.BoxGeneration
import SpacesVerified.Coherence
import SpacesVerified.Conservative
import SpacesVerified.Dbcoh
import SpacesVerified.Detecting
import SpacesVerified.Discharge
import SpacesVerified.Duality
import SpacesVerified.InternalHom
import SpacesVerified.InternalHomCoherence
import SpacesVerified.Kernels
import SpacesVerified.Duality.BaseChange
import SpacesVerified.Duality.Chi
import SpacesVerified.Duality.NonVacuity
import SpacesVerified.Duality.Sigma
import SpacesVerified.InternalHom
import SpacesVerified.InternalHomCoherence
import SpacesVerified.Kernels
import SpacesVerified.Lemma36
import SpacesVerified.Lemma36Point
import SpacesVerified.LocallySmall
import SpacesVerified.LP26
import SpacesVerified.LP26Inputs
import SpacesVerified.PerfectFibres
import SpacesVerified.PerfectLocality
import SpacesVerified.Perfectness
import SpacesVerified.PointHom
import SpacesVerified.Properness
import SpacesVerified.PullbackHom
import SpacesVerified.QuasiPerfect
import SpacesVerified.QuasiPerfectNonVacuity
import SpacesVerified.RelPerfect
import SpacesVerified.StandardWA
import SpacesVerified.Statements
import SpacesVerified.Supported

/-!
# Full verification of the algebraic-space layer

Discharges every tagged AxiomMath input of the `Spaces` library by the AxiomMath
theorem it names (`SpacesVerified/Discharge.lean`, `Statements.lean`, `Affine.lean`,
`Supported.lean`, `BaseChange.lean`, `LP26Inputs.lean`, `Detecting.lean`, `Conservative.lean`,
`Duality.lean`, `InternalHom.lean`, `QuasiPerfect.lean`, `BoxGeneration.lean`, `Perfectness.lean`, `PerfectLocality.lean`,
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`, `LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`, `InternalHomCoherence.lean`), so that the results over algebraic
`Supported.lean`, `BaseChange.lean`, `LP26Inputs.lean`, `Detecting.lean`;
consequences in `LP26.lean`, `StandardWA.lean`, `LocallySmall.lean`, `Coherence.lean`;
GL26 Lemmas 2.23 and 2.24 in `Duality/`, which imports the AxiomMath duality modules directly), so that the results over algebraic
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`, `LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`, `InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`), so that the results over algebraic
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`, `LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`, `InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`, `QuasiPerfectNonVacuity.lean`), so that the results over algebraic
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`, `LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`, `InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`, `QuasiPerfectNonVacuity.lean`, `PointHom.lean`, `Lemma36Point.lean`, `Lemma36.lean`), so that the results over algebraic
`RelPerfect.lean`; consequences in `PullbackHom.lean`, `LP26.lean`, `StandardWA.lean`,
`LocallySmall.lean`, `Coherence.lean`, `Kernels.lean`, `PerfectFibres.lean`,
`InternalHomCoherence.lean`, `Properness.lean`, `Dbcoh.lean`, `AppendixA.lean`,
`QuasiPerfectNonVacuity.lean`, `PointHom.lean`, `Lemma36Point.lean`, `Lemma36.lean`; GL26 Lemmas
2.23 and 2.24 in `Duality/`, which imports the AxiomMath duality modules directly), so that the
spaces hold unconditionally with axioms `propext`, `Classical.choice`, `Quot.sound` only.
Building it compiles AxiomMath theorem modules beyond `Spaces`' definitions; see README, "Building".
-/
