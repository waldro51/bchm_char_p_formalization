module

public import BCHM.Session2.LatticeShifts
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.ResolutionGraph
import BCHM.Session4.FibreDimensions
import BCHM.Session1.FrameRelations
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The groups of simultaneous restrictions and the coefficient bound for the bare different. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ} {A : Setup k n}
  {T : Target A} {ι : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y}

theorem restrictionSub (hd : Restriction ι D G) (he : Restriction ι E H) :
    Restriction ι (D-E) (G-H) := by
  obtain ⟨d, hd, hc, hg, h⟩ := hd
  obtain ⟨e, he, hf, hh, h'⟩ := he
  have aux {V : Variety k} {B C : Divisor V}
      (hB : Cartier (d • B)) (hC : Cartier (e • C)) :
      Cartier ((d*e) • (B-C)) := by
    rw [smul_sub, mul_smul, mul_smul, smul_comm d e B, sub_eq_add_neg]
    exact cartierAdd (cartierNat hB _) (Session1.cartier_neg (cartierNat hC _))
  refine ⟨d*e, Nat.mul_pos hd he, aux hc hf, aux hg hh, fun Q => ?_⟩
  obtain ⟨a, b, ⟨U, hu, ha, ha'⟩, hb, hb0, hQ⟩ := h Q
  obtain ⟨x, y, ⟨V, hv, hx, hx'⟩, hy, hy0, hQ'⟩ := h' Q
  refine ⟨a^e / x^d, b^e / y^d, ⟨U ⊓ V, ⟨hu, hv⟩,
    div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hx), fun P hp => ?_⟩, ?_,
    div_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hy0), ?_⟩
  · have h₁ := ha' P hp.1
    have h₂ := hx' P hp.2
    rw [ord, Scheme.ord_div _ (pow_ne_zero _ ha) (pow_ne_zero _ hx), Scheme.ord_pow,
      Scheme.ord_pow]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul, ord] at h₁ h₂ ⊢
    push_cast
    rw [← h₁, ← h₂]
    ring
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    exact restrictMul (restrictPow hb _) (Session1.restrict_inv (restrictPow hy _) (pow_ne_zero _ hy0))
  · rw [Finsupp.sub_apply, ord, Scheme.ord_div _ (pow_ne_zero _ hb0) (pow_ne_zero _ hy0),
      Scheme.ord_pow, Scheme.ord_pow]
    unfold ord at hQ hQ'
    push_cast
    rw [← hQ, ← hQ']
    ring

theorem codimensionOfPrime (A : Setup k n) (E : Prime A.S) :
    Order.coheight (A.ν.ι E.val) = 2 ∧ A.ν.ι E.val ∈ A.L.locus := by
  have := A.ν.finite
  have hs : A.L.val ⤳ A.ν.ι E.val := by
    rw [← A.ν.generic]
    exact (genericPoint_specializes _).map A.ν.ι.continuous
  have hne : A.ν.ι E.val ≠ A.L.val := by
    intro he
    let F := A.ν.ι ⁻¹' ({A.L.val} : Set A.X.S)
    have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
      (A.ν.ι.isDiscrete_preimage_singleton A.L.val)
    have ht : (⟨genericPoint A.S.S, A.ν.generic⟩ : F) ⤳ ⟨E.val, he⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
    have heq : genericPoint A.S.S = E.val := congrArg Subtype.val ht.eq
    have hmax : IsMax E.val := by
      rw [← heq]
      exact fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    have hc := Order.coheight_eq_zero.mpr hmax
    rw [E.property] at hc
    exact one_ne_zero hc
  refine ⟨le_antisymm ?_ ?_, specializes_iff_mem_closure.mp hs⟩
  · have hp : ProjectiveOver A.ν.ι := ⟨Resolution.finiteProjective _, A.ν.overK⟩
    have h := Session4.dimClosure hp 0
      (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (A.ν.ι.fiber y)) E.val
    rw [Nat.cast_zero, zero_add] at h
    let y := A.ν.ι E.val
    let c := topologicalKrullDim (closure ({y} : Set A.X.S))
    have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (A.K.dim.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
    have hb : c ≠ ⊥ := fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨y, subset_closure (Set.mem_singleton _)⟩
    let m := (c.unbotD 0).toNat
    have he : c = (m : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
    have hh : (m : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ m + 2 := by
      rw [← he]
      unfold c
      rw [← Session4.dimensionAt A.X y, A.K.dim, Nat.cast_add, Nat.cast_one,
        ← A.R.dim, Session4.dimensionAt A.S E.val, E.property, WithBot.coe_one, add_assoc,
        one_add_one_eq_two]
      exact add_le_add_left h _
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
      (show (m : ℕ∞) + Order.coheight y ≤ m + 2 by
        apply WithBot.coe_le_coe.mp
        simpa only [WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_ofNat] using hh)
  · have h := Order.coheight_add_one_le (show A.ν.ι E.val < A.L.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs, fun h =>
        hne (Specializes.antisymm (Scheme.le_iff_specializes.mp h) hs).eq⟩)
    simpa only [A.L.property, one_add_one_eq_two] using h

/-- One negative multiple already forces a standard coefficient.
Use the largest nonnegative integer strictly smaller than 1/(1-x). -/
theorem standardOfBounds (K B P : Divisor X) (J : Fin r → Divisor X) (hk : IntegralDiv K)
    (h : ∀ E, B E < 1)
    (hf : ∀ (a b : ℤ) (c : Fin r → ℤ),
      FractionBound (a • (K+B) + b • P + ∑ i, c i • J i) B) : Marked K B P J := by
  refine ⟨fun E => ?_, hf⟩
  obtain ⟨z, hz⟩ := hk E
  have hb : 0 < 1 - B E := sub_pos.mpr (h E)
  let e := ⌈1 / (1 - B E)⌉
  have he : 0 < e := Int.ceil_pos.mpr (by positivity)
  have hu : 1 ≤ (e : ℝ)*(1-B E) := (div_le_iff₀ hb).mp (Int.le_ceil _)
  have hl : ((e : ℝ)-1)*(1-B E) < 1 := (lt_div_iff₀ hb).mp
    (by unfold e; linarith [Int.ceil_lt_add_one (1 / (1 - B E))])
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  have hf' := hf (1-e) 0 (fun _ => 0) E
  simp only [zero_smul, Finset.sum_const_zero, add_zero, Finsupp.smul_apply, Finsupp.add_apply,
    hz, zsmul_eq_mul, Int.cast_sub, Int.cast_one] at hf'
  have heq : ⌊(1 - (e : ℝ))*((z : ℝ) + B E)⌋ = (1-e)*(z+1) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr he') hb.le]
    · linarith only [hl]
  rw [heq] at hf'
  push_cast at hf'
  refine ⟨e.toNat, by omega, ?_⟩
  rw [show (e.toNat : ℝ) = e by exact_mod_cast Int.toNat_of_nonneg he.le]
  have eq : (e : ℝ)*(1-B E) = 1 := by linarith
  suffices 1 / (e : ℝ) = 1-B E by linarith
  rw [div_eq_iff (by positivity)]
  linarith

/-- A pair of divisors coming from a single integral shift. -/
def Joint (T : Target A) (D : Divisor A.S) (G : Divisor T.T) : Prop :=
  ∃ J : Shift A, Restriction A.ν.ι J.J D ∧
    Corresponds T (J.J - (J.θ : ℝ) • A.P) (G - (J.θ : ℝ) • T.H)

namespace Joint
variable {B B' : Divisor A.S} {C C' : Divisor T.T}

theorem sub (h : Joint T B C) (h' : Joint T B' C') : Joint T (B-B') (C-C') := by
  obtain ⟨J, hj, hc⟩ := h
  obtain ⟨K, hk, hd⟩ := h'
  have he : Corresponds T (J.J - K.J - ((J.θ-K.θ : ℚ) : ℝ) • A.P)
      (C-C' - ((J.θ-K.θ : ℚ) : ℝ) • T.H) := by
    rw [Rat.cast_sub, sub_smul, sub_smul, sub_sub_sub_comm J.J, sub_sub_sub_comm C]
    exact hc.sub hd
  refine ⟨⟨J.J - K.J, J.θ-K.θ, fun P => ?_, by simp [J.avoids, K.avoids],
    ?_⟩, restrictionSub hj hk, he⟩
  · obtain ⟨a, ha⟩ := J.integral P
    obtain ⟨b, hb⟩ := K.integral P
    exact ⟨a-b, by simp [ha, hb]⟩
  · obtain ⟨d, f, _, hd, hf, _⟩ := he
    exact ⟨d, f, hd, hf⟩

theorem weight (T : Target A) (h : Restriction A.ν.ι A.P B) : Joint T B T.H := by
  refine ⟨⟨A.P, 1, A.integral, A.Pavoids,
    ⟨1, 1, one_pos, by simpa using (principalUnit (X := A.X))⟩⟩, h, ?_⟩
  refine ⟨1, 1, 1, one_pos, by simpa using (principalUnit (X := A.X)), restrictUnit _, ?_⟩
  simpa using (principalUnit (X := T.T))

theorem zero (T : Target A) : Joint T 0 0 := by
  obtain ⟨P, hp, _⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  simpa using (weight T hp).sub (weight T hp)

theorem neg (h : Joint T B C) : Joint T (-B) (-C) := by
  simpa using (zero T).sub h

theorem add (h : Joint T B C) (h' : Joint T B' C') : Joint T (B+B') (C+C') := by
  simpa using h.sub h'.neg

theorem nat (h : Joint T B C) (a : ℕ) : Joint T (a • B) (a • C) := by
  induction a with
  | zero => simpa using zero T
  | succ a ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem int (h : Joint T B C) (a : ℤ) : Joint T (a • B) (a • C) := by
  cases a with
  | ofNat a => simpa using h.nat a
  | negSucc a =>
    change Joint T (-((↑(a+1 : ℕ)) : ℤ) • B) (-((↑(a+1 : ℕ)) : ℤ) • C)
    rw [neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]
    exact (h.nat _).neg

theorem sum (D : Fin r → Divisor A.S) (G : Fin r → Divisor T.T)
    (h : ∀ i, Joint T (D i) (G i)) (s : Finset (Fin r)) :
    Joint T (∑ i ∈ s, D i) (∑ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero T
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

end Joint
end BCHM.Comparison
end
end
