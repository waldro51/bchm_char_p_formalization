module

public import BCHM.Types.Strata
import BCHM.Session4.DirGeneric
import BCHM.Session4.DirBranch
import BCHM.Session4.DirPole

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Strata
variable {k : Type u} [Field k] {X : Variety k}

-- @supports dir:adjunction
-- @proof dir:floor | 859 | hard
/-- A unit divisor missing the generic point of a stratum cuts its
normalization in reduced divisors corresponding to proper substrata. -/
theorem unitCuts [IsAlgClosed k] (hf : QFactorial X) (K B : Divisor X)
    (hd : Dlt K B) (Z : Set X.S) (hz : Stratum B Z) (N : Normalization Z)
    (P : Prime X) (hp : B P = 1) (hm : ¬ Z ⊆ P.locus) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧
      support D = N.map ⁻¹' P.locus ∧
      ∀ E ∈ D.support, D E = 1 ∧ Stratum B (N.map '' E.locus) := by
  apply unitCuts_of_generic_snc hf K B hd Z hz N P hp hm
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h|h
  · exact generic_snc_of_label_adjunction (labels_of_branch (positive_branch h)) hf hd
  letI : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp h
  exact generic_snc_zero hf hd

end BCHM.Directed
end
