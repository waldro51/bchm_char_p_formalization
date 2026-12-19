module

public import BCHM.Session2.ResolutionPencilTorus
public import BCHM.Session2.ResolutionPencilExtension
import BCHM.Session1.ChartClearing
import BCHM.Session1.FrameRelations
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Move the lifted sections back to the pencil. Their residues at
the divisorial valuation of the exceptional floor remain the same.
A common power of the original graph coordinate then clears poles. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X Y W Z : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
variable {G : Cut C} {n r : ℕ}

theorem coordinate (T : PencilModel B G) :
    ∃ t, RestrictsFunction T.ν.ι (B.r.pull J.μ) t ∧
      T.field t = (T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g := by
  obtain ⟨a,ha,ha'⟩ := T.primitive
  obtain ⟨b,hb,hb'⟩ := T.coefficients _ _ T.resz
  have hb0 : b ≠ 0 := fun he => T.relation.1 ((map_eq_zero _).mp
    (by rw [← hb',he,map_zero]))
  refine ⟨b⁻¹ * a ^ J.g,?_,?_⟩
  · have h := restrictMul (restrict_inv hb hb0) (restrictPow ha J.g)
    have hμ : J.z⁻¹ * (C.u ^ J.a / C.t ^ J.b) ^ J.g = J.μ := by
      rw [div_pow,← pow_mul,← pow_mul,
        show J.a * J.g = J.l from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        show J.b * J.g = J.m from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
        ← mul_div_assoc]
      rfl
    rw [← hμ,map_mul,map_inv₀,map_pow]
    exact h
  · rw [map_mul,map_inv₀,map_pow,ha',hb']

theorem moveResidue (R : Torus B) (ν : Normalization R.F Y) (T : PencilModel B G)
    {b F : B.Y.F} {s : Y.F} {u : T.U.F} (hF : RestrictsFunction ν.ι (R.field F) s)
    (h : RestrictsFunction ν.ι (R.field b) s) (hb : RestrictsFunction T.ν.ι b u) :
    RestrictsFunction T.ν.ι F u := by
  by_cases e : F = b
  · rwa [e]
  have h0 := (map_ne_zero_iff _ R.field.injective).mpr (sub_ne_zero.mpr e)
  have he : RestrictsFunction ν.ι (R.field (F-b)) 0 := by
    obtain ⟨a,ha,ha'⟩ := hF
    obtain ⟨c,hc,hc'⟩ := h
    exact ⟨a-c,by rw [map_sub,ha,hc,map_sub],by rw [map_sub,ha',hc',sub_self]⟩
  have ho := (restrictZeroIff R.normal ν h0).mp he
  rw [R.ord_eq _ _ R.floor] at ho
  have hz := (restrictZeroIff B.gx.1 T.ν (sub_ne_zero.mpr e)).mpr ho
  simpa using restrictAdd hz hb

theorem moveSection (hb : B.Properties) (R : Torus B) {s : B.Y.F} (hs : R.field s ∈ Sections (n • R.M))
    (P : Prime B.Y) (hp : B.f.f P.val ∈ B.torus) (hs0 : s ≠ 0) :
    0 ≤ (ord P s : ℝ) + (n • B.P) P := by
  have := R.hj
  rw [← R.range] at hp
  obtain ⟨v,hv⟩ := hp
  have hcod : Order.coheight (B.f.f P.val) = 1 := hb.2.1 P
  let A : Prime R.V := ⟨v,by rw [← coheight_eq_of_isOpenImmersion R.j,hv,hcod]⟩
  obtain ⟨Q,hQ⟩ := (R.a.primeOver R.normalV A).exists
  have he : B.f.f P.val = R.j (R.a.f Q.val) := by rw [hQ];exact hv.symm
  have h := sectionAtPrime hs ((map_ne_zero _).mpr hs0) Q
  rw [R.ord_eq P Q he,Finsupp.nsmul_apply,← R.coeff P Q he] at h
  exact h

theorem clearCoordinate (hb : B.Properties) (s : B.Y.F)
    (hs : s ≠ 0 → ∀ P : Prime B.Y, B.f.f P.val ∈ B.torus →
      0 ≤ (ord P s : ℝ) + (n • B.P) P) :
    ∃ d : ℕ, ∀ e ≥ d, ∀ y : B.Y.S, B.f.f y ∈ B.regular →
      Local (n • B.P) y ((B.r.pull J.μ)^e*s) := by
  by_cases hs0 : s = 0
  · exact ⟨0,fun _ _ _ _ => .inl (by simp [hs0])⟩
  let z := B.s.pull (D.f.pull.symm J.μ)
  have hz : z ≠ 0 := (map_ne_zero _).mpr (mu_nonzero J)
  let V : B.Y.S.Opens := B.f.f ⁻¹ᵁ
    (⟨B.torus,(FiniteCover.regOpen z).inter (FiniteCover.regOpen z⁻¹)⟩ : B.V.S.Opens)
  let U : B.Y.S.Opens := B.f.f ⁻¹ᵁ (⟨B.regular,FiniteCover.regOpen z⟩ : B.V.S.Opens)
  let L (P : Prime B.Y) : Prime B.V := ⟨_,hb.2.1 P⟩
  have hl (P : Prime B.Y) : ord P (B.r.pull J.μ) = ord (L P) z := by
    rw [← mu_eq]
    exact B.f.ord_pull B.gw.1 B.gx.1 P (L P) rfl z
  have hreg (P : Prime B.Y) (hP : P.val ∈ U) : 0 ≤ ord (L P) z := by
    have hr : Reg (L P).val z := hP
    have := primeDVR B.gw.1 (L P)
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hr
  have htor (P : Prime B.Y) (hP : P.val ∈ V) :
      (ord P (B.r.pull J.μ) : ℝ) + (0 : Divisor B.Y) P = 0 := by
    have hr : Reg (L P).val z⁻¹ := hP.2
    have := primeDVR B.gw.1 (L P)
    have hh := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hr
    rw [Scheme.ord_inv] at hh
    rw [hl,Finsupp.zero_apply,add_zero,Int.cast_eq_zero]
    exact le_antisymm (neg_nonneg.mp hh) (hreg P hP.1)
  have hout (P : Prime B.Y) (hP : P.val ∈ U) (hP' : P.val ∉ V) :
      0 < (ord P (B.r.pull J.μ) : ℝ) + (0 : Divisor B.Y) P := by
    have := primeDVR B.gw.1 (L P)
    rw [hl,Finsupp.zero_apply,add_zero,Int.cast_pos]
    by_contra! h
    apply hP'
    refine ⟨hP,?_⟩
    change Reg (L P).val z⁻¹
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
      (by rw [Scheme.ord_inv]; exact neg_nonneg.mpr h)
  have hz' : B.r.pull J.μ ≠ 0 := by rw [← mu_eq];exact (map_ne_zero _).mpr hz
  obtain ⟨d,hd⟩ := clear_poles (V := V) (W := U) (n • B.P) 0 s _ hs0 hz'
    (hs hs0) htor hout
  refine ⟨d,fun e he y hy => .inr fun P hP => ?_⟩
  have hu := hP.mem_open U.isOpen hy
  have h := hd P hu
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,mul_comm _ s,← mul_assoc,ord,
    Scheme.ord_mul (mul_ne_zero hs0 (pow_ne_zero _ hz')) (pow_ne_zero _ hz'),
    Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [show B.Y.S.ord (B.r.pull J.μ) P.val = ord (L P) z from hl P]
  simp only [ord,smul_zero,add_zero] at h
  linarith only [h,mul_nonneg (Nat.cast_nonneg l : 0 ≤ (l : ℝ))
    (Int.cast_nonneg (R := ℝ) (hreg P hu))]

end BCHM.Comparison.PencilReturn
end
end
