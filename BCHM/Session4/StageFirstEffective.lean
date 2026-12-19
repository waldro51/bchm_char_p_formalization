module

public import BCHM.BasePointFreeStages
public import BCHM.Session1.SystemsTwists
import BCHM.Session4.StageVerticalEffective
import Mathlib.Tactic.Module
import BCHM.Session2.Shifts

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Comparison
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
variable {R : Quotient π L}

/-- A proper selected point in the affine base admits a principal
hypersurface that absorbs the negative exceptional coefficient. -/
theorem firstEffectiveOfNonGeneric (A : LocalStart R) (hn : genericPoint A.U.S ≠ A.z) :
    ∃ D : Divisor A.X₁, 0 ≤ D ∧ QRel (A.extract.f ≫ A.f) A.adjoint D := by
  let f := A.extract.f ≫ A.f
  haveI : IsAffine A.U.S := A.openBase.2.2
  let C := (1/2 : ℝ) • A.S.divisor
  have hV (P : Prime A.X₁) (hP : P ∈ C.support) :
      f P.val ≠ genericPoint A.U.S := by
    have hS : P = A.S := by
      by_contra hne
      apply (Finsupp.mem_support_iff.mp hP)
      simp [C,Prime.divisor,Ne.symm hne]
    subst P
    change A.f (A.extract.f A.S.val) ≠ genericPoint A.U.S
    rw [A.exceptional.2]
    exact hn.symm
  have hsurj : Function.Surjective f :=
    A.original.1.2.2.1.comp (Resolution.surjective A.extract)
  obtain ⟨J,t,hJ,hJC⟩ := verticalDivisorBoundByPrincipal f hsurj A.pair.2.1.1 C hV
  let D := J-C
  have hD : 0 ≤ D := sub_nonneg.mpr hJC
  obtain ⟨m,hm,u,hu⟩ := A.trivial
  have hu' : Principal (m • (A.K + A.S.divisor + A.Λ)) u := by
    simpa using hu
  have hrel : m • A.adjoint - (m • D + 0) =
      m • (A.K + A.S.divisor + A.Λ) + m • (-J) := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, add_zero, LocalStart.adjoint, D,C]
    module
  have hneg : Principal (-J) t⁻¹ := by
    simpa using principalZPow hJ (-1)
  refine ⟨D,hD,m,0,hm,Bounded.twistZero f,u * t⁻¹^m,?_⟩
  rw [hrel]
  exact principalMul hu' (principalPow hneg m)

end BCHM.BPF
end
