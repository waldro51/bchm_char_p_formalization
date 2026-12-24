/-
The imported conditional proof takes strict log resolution as its first argument.
ResolutionProof supplies it using the pinned upstream proof. This file stays
outside the module system because the resolution sources use legacy imports.
-/
import CanonicalRingChallengeSolved
import ResolutionProof

universe u

/-- Apply the conditional theorem without re-elaborating its statement under
the larger set of imported instances. See comparator/statement-diff/REPORT.md. -/
theorem CanonicalRingUnconditional :
    type_of% (CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}) :=
  CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}
