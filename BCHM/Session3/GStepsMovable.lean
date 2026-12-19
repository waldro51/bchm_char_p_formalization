module

public import BCHM.Session3.GStepsFiniteMarkings
import BCHM.Session1.BoundedAmple
import BCHM.Session4.Mobile
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! Turning an extended finite linear system on the fixed spread into
a movable numerical class. The input on horizontal primes is exactly
the minimum-zero condition of Graphs.removeFixed, which removes the
remaining fixed vertical components. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SmallModels
open Session1
variable {k : Type u} [Field k] {X W U : Variety k} {π : X.S ⟶ W.S}

theorem mobile (π : X.S ⟶ W.S) (G : Divisor X) (hg : QCartier G)
    (F : Finset X.F) (hn : 0 ∉ F)
    (h : ∀ P : Prime X, IsLeast {z : ℝ | ∃ t ∈ F, z = G P + ord P t} 0) :
    IsMobile π G := by
  obtain ⟨m,hm,hc⟩ := hg
  refine ⟨⟨m,hm,hc⟩,m,hm,hc,fun P => ?_⟩
  obtain ⟨V,hV,hP,_⟩ := exists_isAffineOpen_mem_and_subset
    (show π P.val ∈ (⊤ : W.S.Opens) from trivial)
  obtain ⟨s,hs,he⟩ := (h P).1
  have hs0 : s ≠ 0 := fun h => hn (h ▸ hs)
  have ho (Q : Prime X) : (ord Q (s^m) : ℝ) + m*G Q =
      (m:ℝ) * (G Q + ord Q s) := by
    rw [ord,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]
    ring
  refine ⟨⟨V,hV⟩,hP,s^m,(unroundedSectionTest _ _ _ _ (pow_ne_zero m hs0)).mpr ?_,
    Bounded.generatesAtPrime (pow_ne_zero m hs0) (by rw [ho,← he,mul_zero])⟩
  intro Q _
  rw [ho]
  exact mul_nonneg (Nat.cast_nonneg m) ((h Q).2 ⟨s,hs,rfl⟩)

variable [IsAlgClosed k]

/-- Numerical equivalence to a nonnegative multiple of a mobile divisor
is sufficient, without prescribing a sign for the vertical correction. -/
theorem movable_multiple (hx : IsNormal X.S) (hf : QFactorial X)
    (D G : Divisor X) (hg : IsMobile π G) (r : ℝ) (hr : 0 ≤ r)
    (he : NumEq π D (r • G)) : Movable π D := by
  refine ⟨realCartierOfFactorial hf _,fun A ha => ?_⟩
  obtain ⟨m,c,L,hl,hA⟩ := ha
  refine ⟨m+1+1,Fin.cons r c,Fin.cons G L,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact ⟨hr,hg⟩
    · rename_i i
      simpa only [Fin.cons_succ] using
        (show 0 ≤ c i ∧ IsMobile π (L i) from ⟨(hl i).1.le,Session4.mobileAmple hx (hl i).2⟩)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← hA,NumEq,add_sub_add_right_eq_sub]
  exact he

/-- The lower-dimensional fixed-spread argument permits a separate
choice of cleared denominator and generating list at each stage. -/
theorem movable_horizontal
    (hx : IsNormal X.S) (hf : QFactorial X)
    (D : Divisor X) (m : ℕ) (hm : 0 < m) (F : Finset X.F) (hn : 0 ∉ F)
    (h : ∃ G : Divisor X, IntegralDiv G ∧ NumEq π (m • D) G ∧
      ∀ P : Prime X, IsLeast {z : ℝ | ∃ t ∈ F, z = G P + ord P t} 0) :
    Movable π D := by
  obtain ⟨G,hG,he,hmin⟩ := h
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine movable_multiple hx hf D G (mobile π G (hf _ hG) F hn hmin)
    (m:ℝ)⁻¹ (inv_pos.mpr hm').le ?_
  have hsub : D - (m:ℝ)⁻¹ • G = (m:ℝ)⁻¹ • (m • D - G) := by
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne']
  rw [NumEq,hsub]
  refine ⟨realSmul he.1 _,fun C hC => ?_⟩
  rw [degree_smul hx C he.1,he.2 C hC,mul_zero]

end BCHM.Graphs.SmallModels
end
