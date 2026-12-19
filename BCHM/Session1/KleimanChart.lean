module

public import BCHM.Session1.KleimanPencil
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Affine charts for an effective representative, and for the sum
of an effective class with a divisor admitting an affine chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
variable {k : Type u} [Field k] {X : Variety k} {H G : Divisor X}

theorem generates_generic (M : Divisor X) {t : X.F} (ht : t ≠ 0) :
    GeneratesAt M 1 t (genericPoint X.S) := by
  obtain ⟨D,hD,-⟩ := principalExists t ht
  have hc : IsClosed (support (D + M)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨ht,⟨_,hc.isOpen_compl⟩,?_,fun P hp => ?_⟩
  · intro h
    obtain ⟨Q,-,hQ⟩ := Set.mem_iUnion₂.mp h
    have he : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hq := Q.property
    rw [he, show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
    exact zero_ne_one hq
  rw [Nat.cast_one, one_mul, ← hD.2, ← Finsupp.add_apply]
  exact Finsupp.notMem_support_iff.mp fun h =>
    (show P.val ∉ support (D + M) from hp) (Set.mem_iUnion₂.mpr
      ⟨P,h,subset_closure (Set.mem_singleton _)⟩)

theorem affine_effective (h : BB.AffineSystem H) :
    ∃ L : Divisor X, BB.AffineSystem L ∧ 0 ≤ L ∧ LinEq L H := by
  obtain ⟨s,_,_,hs,hs',_⟩ := h.2 (genericPoint X.S)
  obtain ⟨D,hd,_⟩ := principalExists s hs
  have hc : Cartier D := fun _ => ⟨⊤,s,trivial,hs,fun P _ => hd.2 P⟩
  refine ⟨D+H,⟨cartier_add hc h.1,fun x => ?_⟩,?_,⟨s,by rwa [add_sub_cancel_right]⟩⟩
  · obtain ⟨t,U,hx,ht,ht',ha,he⟩ := h.2 x
    have hp (P : Prime X) : (ord P (t/s) : ℝ) + (↑(1:ℕ) : ℝ) * (D+H) P =
        (ord P t : ℝ) + (↑(1:ℕ) : ℝ) * H P := by
      rw [Finsupp.add_apply,hd.2,ord,Scheme.ord_div _ ht hs,Int.cast_sub]
      unfold ord
      ring
    refine ⟨t/s,U,hx,div_ne_zero ht hs,?_,ha,fun y => (he y).trans ?_⟩
    · exact (unroundedSectionTest _ _ _ _ (div_ne_zero ht hs)).mpr fun P hP =>
        ((unroundedSectionTest _ _ _ _ ht).mp ht' P hP).trans_eq (hp P).symm
    simp only [GeneratesAt,and_iff_right ht,and_iff_right (div_ne_zero ht hs),hp]
  · intro P
    rw [Finsupp.add_apply,hd.2,Finsupp.zero_apply]
    exact (order hs).mp hs' P

theorem affine_product (h : BB.AffineSystem H) {t : X.F} (ht : t ≠ 0)
    (ht' : IsSection G ⊤ 1 t) (V : X.S.Opens)
    (hf : ∀ y, y ∈ V ↔ GeneratesAt G 1 t y)
    (hV : ∀ U : X.S.Opens, IsAffineOpen U → IsAffineOpen (U ⊓ V)) :
    ∃ (s : X.F) (W : X.S.Opens), genericPoint X.S ∈ W ∧ BB.Chart (H+G) s W := by
  obtain ⟨s, U, hx, hs, hs', hU, he⟩ := h.2 (genericPoint X.S)
  have hx' := (hf _).mpr (generates_generic G ht)
  have ha := hV U hU
  have hp (P : Prime X) :
      (ord P (s*t) : ℝ) + (↑(1:ℕ) : ℝ) * (H+G) P =
        ((ord P s : ℝ) + (↑(1:ℕ) : ℝ) * H P) + ((ord P t : ℝ) + (↑(1:ℕ) : ℝ) * G P) := by
    rw [ord, ord, ord, Scheme.ord_mul hs ht, Int.cast_add, Finsupp.add_apply]
    ring
  have hsP (P) := (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  have htP (P) := (unroundedSectionTest _ _ _ _ ht).mp ht' P trivial
  refine ⟨s*t, U ⊓ V, ⟨hx, hx'⟩, mul_ne_zero hs ht,
    (unroundedSectionTest _ _ _ _ (mul_ne_zero hs ht)).mpr (fun P _ => by
      rw [hp]; exact add_nonneg (hsP P) (htP P)), ha, fun y => ?_⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨_, W, hw, hw'⟩ := (he y).mp h₁
    obtain ⟨_, Z, hz, hz'⟩ := (hf y).mp h₂
    exact ⟨mul_ne_zero hs ht, W ⊓ Z, ⟨hw,hz⟩, fun P hP => by
      rw [hp, hw' P hP.1, hz' P hP.2, add_zero]⟩
  · rintro ⟨_, W, hw, hw'⟩
    have hn (P : Prime X) (hP : P.val ∈ W) :=
      (add_eq_zero_iff_of_nonneg (hsP P) (htP P)).mp ((hp P).symm.trans (hw' P hP))
    exact ⟨(he y).mpr ⟨hs, W, hw, fun P hP => (hn P hP).1⟩,
      (hf y).mpr ⟨ht, W, hw, fun P hP => (hn P hP).2⟩⟩


end BCHM.Session1.Kleiman
end
