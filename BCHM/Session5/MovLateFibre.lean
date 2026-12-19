module

public import BCHM.Session5.MovLateDegree
import BCHM.Session3.GStepsSaturation
import BCHM.Session4.StageFibreCurve
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The full closed fibre is the support of the marked prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s m η : ℝ} {S : PositivePart P s} {y : S.C.S} {J : Marked S m η y}
    {A : Extraction J.v} {R : Tilt J A}
namespace Late
variable (M : Late R)

lemma lies (hy : IsClosed ({y} : Set S.C.S))
    (x : M.φ.Y.S) (hx : x ∈ support M.F.divisor) :
    M.φ.ρ x = y := by
  rw [primeSupport] at hx
  exact ((specializes_iff_mem_closure.mpr hx).map M.φ.ρ.continuous).mem_closed hy M.marked

lemma fibreEqual (hy : IsClosed ({y} : Set S.C.S)) :
    support M.F.divisor = M.φ.ρ ⁻¹' {y} := by
  have hc : IsClosed (support M.F.divisor) := by rw [primeSupport];exact isClosed_closure
  refine Set.Subset.antisymm (M.lies hy) fun x hx => ?_
  by_contra h
  have : IsProper M.φ.ρ := isProper_of_isProjectiveMorphism _ M.φ.projective.1
  have hconn := M.φ.ρ.isConnected_preimage_singleton_of_isIso_app M.contraction.2.2.2 y
  obtain ⟨C,hv,hit,hout⟩ := BPF.exists_verticalCurve_crossing_of_connected M.contraction y hy
    _ hc hconn ⟨M.F.val,M.marked,by rw [primeSupport]; exact subset_closure rfl⟩ ⟨x,hx,h⟩
  have hη : C.f (genericPoint C.T.S) ∉ support M.F.divisor := by
    intro h
    apply hout
    rintro _ ⟨u,rfl⟩
    exact ((genericPoint_specializes u).map C.f.continuous).mem_closed hc h
  have hpos := Graphs.degree_positive_of_crossing M.φ.normal C
    (realCartierOfFactorial M.qfact _) (primeNonneg _) hη hit
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hit
  exact hpos.not_ge (M.fibreAnti C fun u => (hv u t).trans (M.lies hy _ ht))

end Late
end BCHM.NV.MovingPlace
end
