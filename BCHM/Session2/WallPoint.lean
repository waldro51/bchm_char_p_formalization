module

public import BCHM.Types.Comparison
import BCHM.Session2.WallHeight
import BCHM.Session2.LocalOrders
import BCHM.Session2.Lattice
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Codimension-one points of the affine bundle chart suffice for the
jet test. A nonunit on the base has a divisorial zero through any point
of the inverse image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X Z Y : Variety k}

theorem primeImage [IsAffine X.S] (hz : IsNormal Z.S) (q : Z.S ⟶ X.S) (E : Prime X)
    (he : q (genericPoint Z.S) = E.val)
    (x : Z.S) (hx : Order.coheight (q x) < 3) (hne : q x ≠ E.val) :
    ∃ P : Prime Z, q P.val = q x := by
  let U : X.S.Opens := ⟨(closure {q x})ᶜ,isClosed_closure.isOpen_compl⟩
  have hs : E.val ⤳ q x := by rw [← he]; exact (genericPoint_specializes _).map q.continuous
  have hu : E.val ∈ U := fun h =>
    hne ((specializes_iff_mem_closure.mpr h).antisymm hs).eq
  obtain ⟨t,ht,hE⟩ := (isAffineOpen_top X.S).exists_basicOpen_le (V := U) ⟨E.val,hu⟩ trivial
  let s := q.appTop t
  have hb : Z.S.basicOpen s = q ⁻¹ᵁ X.S.basicOpen t := (Scheme.preimage_basicOpen q t).symm
  have hη : genericPoint Z.S ∈ Z.S.basicOpen s := by
    rw [hb]
    change q (genericPoint Z.S) ∈ X.S.basicOpen t
    rw [he]
    exact hE
  have hx' : x ∉ Z.S.basicOpen s := by
    rw [hb]
    exact fun h => ht h (subset_closure (Set.mem_singleton _))
  let f := Z.S.germToFunctionField ⊤ s
  have hf : f ≠ 0 := (map_ne_zero_iff _ (Z.S.germToFunctionField_injective _)).mpr
    (fun e => by rw [e,Scheme.basicOpen_zero] at hη;exact hη.elim)
  by_contra! h
  have hi : Reg x f⁻¹ := by
    apply regOfLocal hz
    refine .inr fun P hp => ?_
    have h₁ : E.val ⤳ q P.val := by rw [← he];exact (genericPoint_specializes _).map q.continuous
    have h₂ : q P.val ⤳ q x := hp.map q.continuous
    have h₃ : q x < q P.val := ⟨Scheme.le_iff_specializes.mpr h₂,
      fun r => h P (h₂.antisymm (Scheme.le_iff_specializes.mp r)).eq⟩
    have hm : q P.val = E.val := by
      by_contra hn
      have h₄ : q P.val < E.val := ⟨Scheme.le_iff_specializes.mpr h₁,
        fun r => hn ((Scheme.le_iff_specializes.mp r).antisymm h₁).eq⟩
      have h₅ := Order.coheight_strictAnti h₄ (by simp [E.property])
      rw [E.property] at h₅
      have h₆ := Order.coheight_strictAnti h₃ ((Order.coheight_anti h₃.le).trans_lt
        (hx.trans_le le_top))
      have h₇ : 2 ≤ Order.coheight (q P.val) := by
        simpa only [show (1:ℕ∞)+1=2 by norm_num] using (Order.add_one_le_of_lt h₅)
      exact (not_le_of_gt hx) (by simpa only [show (2:ℕ∞)+1=3 by norm_num] using
        (Order.add_one_le_of_lt (lt_of_le_of_lt h₇ h₆)))
    have hP : P.val ∈ Z.S.basicOpen s := by rw [hb];change q P.val ∈ X.S.basicOpen t;rw [hm];exact hE
    have ho : ord P f = 0 := Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤)
      ⟨P.val,trivial⟩ hP
    rw [ord,Scheme.ord_inv,show Z.S.ord f P.val = 0 from ho,Finsupp.zero_apply]
    simp
  obtain ⟨v,hv⟩ := hi
  apply hx'
  apply (Z.S.mem_basicOpen s _ trivial).mpr
  apply isUnit_iff_exists_inv.mpr
  refine ⟨v,IsFractionRing.injective _ Z.S.functionField ?_⟩
  rw [map_mul,map_one,hv,Z.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) s]
  exact mul_inv_cancel₀ hf

theorem smallCenter [IsAffine X.S] (hz : IsNormal Z.S) (q : Z.S ⟶ X.S) (E : Prime X)
    (he : q (genericPoint Z.S) = E.val) (hp : ProjectiveOver q)
    {N : Divisor Y} (R : Bundle N) (j : Z.S ⟶ R.T.S) [IsOpenImmersion j]
    (hj : ∀ y, j y ∈ R.U₀)
    (x : X.S) (hx : Order.coheight x < 3) (hs : E.val ⤳ x) :
    ∃ y, q y = x ∧ Order.coheight (R.π (j y)) ≤ 1 := by
  by_cases h : x = E.val
  · refine ⟨genericPoint _,he.trans h.symm,?_⟩
    rw [genericPoint_eq_of_isOpenImmersion j,R.dominant,show
      Order.coheight (genericPoint Y.S) = 0 from Order.coheight_top _]
    simp
  have := isProper_of_isProjectiveMorphism q hp.1
  have hr := closure_minimal (Set.singleton_subset_iff.mpr
    (show E.val ∈ Set.range q from ⟨_,he⟩)) q.isClosedMap.isClosed_range
  obtain ⟨z,rfl⟩ := hr (specializes_iff_mem_closure.mp hs)
  obtain ⟨P,hP⟩ := primeImage hz q E he z hx h
  let Q : Prime R.T := ⟨j P.val,(coheight_eq_of_isOpenImmersion j).trans P.property⟩
  exact ⟨P.val,hP,chartHeight R Q (hj _)⟩

end BCHM.Comparison.WallChart
end
