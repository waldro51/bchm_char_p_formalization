module

public import BCHM.Types.BasePointFree
import BCHM.Numerical
import BCHM.Session1.SystemsTwists
import BCHM.Session5.AmpleSums
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session5 Bounded
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {D E : Divisor X}

/-- When both endpoints are rational, clear the weights of the Cartier base
twists in a real relative linear equivalence. -/
theorem qRelOfReal (hD : RationalDiv D) (hE : RationalDiv E) (h : RelLinEq π D E) :
    QRel π D E := by
  obtain ⟨r,c,T,hT,he⟩ := h
  let I := insert (1 : ℝ) (Finset.univ.image c)
  obtain ⟨φ,hφ,hi⟩ := integerWeights ({1} : Finset ℝ) I (by simp)
  obtain ⟨m,hm,hmφ⟩ := positiveIndex φ (hφ 1 (Finset.mem_singleton_self _))
    (hi 1 (Finset.mem_insert_self ..))
  have hRat : RationalDiv (D-E) := by
    intro P
    obtain ⟨d,hd⟩ := hD P
    obtain ⟨e,he'⟩ := hE P
    exact ⟨d-e,by rw [Finsupp.sub_apply,hd,he',Rat.cast_sub]⟩
  have hT' : m • (D-E) ∈ twists π := by
    rw [← mappedRational φ hRat hmφ, he, map_sum]
    refine (twists π).sum_mem (fun i _ => ?_)
    obtain ⟨z,hz⟩ := hi (c i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    rw [mappedCartier φ (hT i).1 hz]
    exact (twists π).zsmul_mem (hT i) z
  refine ⟨m,m • (D-E),hm,hT',1,?_⟩
  have hzero : m • D - (m • E + m • (D-E)) = 0 := by rw [smul_sub]; abel
  rw [hzero]
  exact ⟨one_ne_zero,fun _ => by simp [ord]⟩

theorem ampleOfRealEquivalent [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : ProjectiveOver π) (hD : RCartier D) (hE : Ample π E) (h : RelLinEq π D E) :
    Ample π D := by
  have hER := ampleReal hE
  have hnum := numericalOfLinear π hp hx _ _ h
  refine (ampleConeCriterion π hp hx _ hD).mpr fun α hα hne => ?_
  rw [cone_eq hD hER (fun _ hv => degree_eq hx hD hER hnum hv) hα]
  exact (ampleConeCriterion π hp hx _ hER).mp hE α hα hne

end BCHM.BPF
end
