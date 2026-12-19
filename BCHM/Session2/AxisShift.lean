module

public import BCHM.Session2.AxisCover
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Change back from the rational frame to the total divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}


variable {M : Divisor X} {Z : Set X.S}

theorem shiftOrder (h : Principal (M-D) t) (f : X.F) (hf : f ≠ 0) (P : Prime X) (d : ℕ) :
    (ord P (f/t^d) : ℝ) + (d:ℝ)*M P = (ord P f : ℝ) + (d:ℝ)*D P := by
  have he := h.2 P
  rw [Finsupp.sub_apply,ord] at he
  rw [ord,ord,Scheme.ord_div _ hf (pow_ne_zero _ h.1),Scheme.ord_pow,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,← he]
  ring

theorem shift (h : Principal (M-D) t) (hg : GeneratedOn D Z) :
    GeneratedOn M Z := by
  obtain ⟨d,I,V,n,f,hd,hc,hU,hs,hg,hv⟩ := hg
  refine ⟨d,I,V,n,fun i j => f i j / t^d,hd,?_,hU,fun i j => ?_,fun i x hx hi => ?_,
    fun i i' j x hx hi hi' => ?_⟩
  · have hp : Cartier (M-D) := fun _ => ⟨⊤,t,trivial,h.1,fun P _ => h.2 P⟩
    simpa [smul_sub] using cartierAdd (cartierNat hp d) hc
  · by_cases hf : f i j = 0
    · exact sectionOn.mpr fun _ _ => .inl (by simp [hf])
    exact (unroundedSectionTest _ _ _ _ (div_ne_zero hf (pow_ne_zero _ h.1))).mpr
      fun P hP => ((unroundedSectionTest _ _ _ _ hf).mp (hs i j) P hP).trans (shiftOrder h _ hf P d).ge
  · obtain ⟨j,hf,U,hx',he⟩ := hg i x hx hi
    exact ⟨j,div_ne_zero hf (pow_ne_zero _ h.1),U,hx',
      fun P hP => (shiftOrder h _ hf P d).trans (he P hP)⟩
  rw [← sub_div]
  by_cases hf : f i j - f i' j = 0
  · exact .inl (by rw [hf,zero_div])
  obtain ⟨P,hP,he⟩ := (hv i i' j x hx hi hi').resolve_left hf
  rw [Finsupp.smul_apply,nsmul_eq_mul] at he
  refine .inr ⟨P,hP,?_⟩
  rw [Finsupp.smul_apply,nsmul_eq_mul,shiftOrder h _ hf]
  exact he

end BCHM.Comparison.Axis
end
