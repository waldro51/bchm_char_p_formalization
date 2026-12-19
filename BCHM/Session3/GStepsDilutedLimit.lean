module
public import BCHM.Types.Directed
import BCHM.Dilution
import BCHM.Numerical
import BCHM.Session4.DirAmple
import Mathlib.Tactic.Linarith

/-! A limiting representative for rational scaling on a retained floor.
Only the limiting boundary is diluted, preserving the numerical direction
and its bounded denominators throughout the program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] {W : Variety k}

/-- A multiple of a Cartier scaling divisor may be too large in the
given frame. Dilution in its relative linear class preserves the fixed
ample summand in the fractional boundary. -/
theorem scaling_limit_representative (hp : p.Prime) (s : Stage W)
    (hc : AmpleCartier s.π s.C) (ha : AmpleFraction s.π s.B) (u : ℝ) (hu : 0 ≤ u) :
    ∃ G, Dlt s.K G ∧ RelLinEq s.π G (s.B + u • s.C) ∧
      (∀ P, s.B P = 1 → G P = 1) ∧ AmpleFraction s.π G := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  have hpos : 0 < n := by exact_mod_cast hu.trans_lt hn
  have hsa := Directed.semiample_of_ample s.pair.1.2.1.1 _ (Session1.ampleOfCartier hc)
  obtain ⟨H,hH,hlin,_,_,hpair⟩ := Dilution.dltPerturbation hp s.π s.proj s.K s.B s.C
    s.pair hsa n (by exact_mod_cast hpos)
  obtain ⟨hDlt,_,hfloor⟩ := hpair u hu (by simpa using hn.le)
  refine ⟨s.B+u • H,hDlt,?_,fun P => (hfloor P).mpr,?_⟩
  · obtain ⟨r,c,A,hA,he⟩ := hlin
    refine ⟨r,fun i => u*c i,A,hA,?_⟩
    rw [add_sub_add_left_eq_sub,← smul_sub,he,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_smul _ _ _ |>.symm)
  · obtain ⟨A,hA,hAa,hAB⟩ := ha
    refine ⟨A,hA,hAa,le_trans hAB ?_⟩
    intro P
    by_cases he : s.B P = 1
    · rw [Fraction,Fraction,Finsupp.filter_apply,Finsupp.filter_apply,
        if_neg (not_not.mpr he),if_neg (not_not.mpr ((hfloor P).mpr he))]
    · have he' : (s.B+u • H) P ≠ 1 := mt (hfloor P).mp he
      rw [Fraction,Fraction,Finsupp.filter_apply,Finsupp.filter_apply,if_pos he,if_pos he']
      exact le_add_of_nonneg_right (smul_nonneg hu hH P)

end BCHM.Graphs
end
