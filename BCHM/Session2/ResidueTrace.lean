module

public import BCHM.Session2.TraceResidue
public import BCHM.Session2.TraceOperator
import BCHM.Session2.DilutionTrace
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.Residues
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The trace bound for rounded logarithmic sections and transport of
their residues down a commutative square of birational models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ResidueGlue
open Frobenius
variable {k : Type u} [Field k] {X Y S V : Variety k} {n p : ℕ}
  {L : Prime X} {L' : Prime Y}
  {ν : Normalization L S} {ν' : Normalization L' V}

theorem traceSection [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    (hx : IsNormal X.S) (K : Frame X n) (L : Prime X) (D : Divisor X)
    (e : ℕ) {f : X.F} (hf : f ∈ Sections (K.K + L.divisor + RoundUp ((p^e) • D))) :
    operator K p e f ∈ Sections (K.K + L.divisor + RoundUp D) := by
  by_cases h0 : operator K p e f = 0
  · exact fun _ => .inl h0
  have hf0 : f ≠ 0 := by rintro rfl; exact h0 (map_zero _)
  intro x
  refine .inr fun P _ => ?_
  obtain ⟨z,hz,_⟩ := K.coeff P
  obtain ⟨a,ha⟩ := primeIntegral L P
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have hq' : (1:ℝ) ≤ ((p^e : ℕ) : ℝ) := by exact_mod_cast hq
  have hL : 0 ≤ L.divisor P := primeEffective L P
  have h := Dilution.traceOrder hx K P e hf0 h0 (operator_trace K p e f)
  rw [Nat.cast_sub hq,Nat.cast_one] at h
  have hb := sectionAtPrime hf hf0 P
  simp only [Finsupp.add_apply,RoundUp,Finsupp.mapRange_apply,Finsupp.smul_apply,
    nsmul_eq_mul] at hb ⊢
  have hc : (⌈((p^e : ℕ) : ℝ)*D P⌉ : ℝ) ≤ ((p^e : ℕ) : ℝ)*(⌈D P⌉ : ℝ) := by
    rw [← Int.cast_natCast,← Int.cast_mul,Int.cast_le,Int.ceil_le,Int.cast_mul,Int.cast_natCast]
    exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (by positivity)
  by_contra! hneg
  have h₁ : ord P (operator K p e f) + (z+a+⌈D P⌉) < 0 := by
    rw [hz,ha] at hneg
    exact_mod_cast hneg
  have h₂ : (ord P (operator K p e f) : ℝ) + (K.K P + L.divisor P + ⌈D P⌉) ≤ -1 := by
    rw [hz,ha]
    exact_mod_cast (show ord P (operator K p e f) + (z+a+⌈D P⌉) ≤ -1 by omega)
  linarith only [hb,h,hc,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (p^e)),
    mul_nonneg (sub_nonneg.mpr hq') hL]

theorem pushImage (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : Modification Y X)
    (h : Modification V S) (comm : ν'.ι ≫ g.f = h.f ≫ ν.ι)
    {D : Divisor X} {G : Divisor Y} (hd : D L = 0) (hp : PushesTo g G D)
    {b : V.F} (hb : b ∈ Image ν' G) : h.pull.symm b ∈ Image ν D := by
  obtain ⟨f,hf,hr⟩ := hb
  let a := g.pull.symm f
  have he : g.pull a = f := g.pull.apply_symm_apply _
  have ha : a ∈ Sections D := by
    intro x
    by_cases h0 : a = 0
    · exact .inl h0
    refine .inr fun P _ => ?_
    obtain ⟨Q,hQ,_⟩ := g.primeOver hx P
    have hf' : f ≠ 0 := he ▸ (map_ne_zero_iff _ g.pull.injective).mpr h0
    rw [← g.ord_pull hx hy Q P hQ,he,← hp P Q hQ]
    exact sectionAtPrime hf hf' Q
  have hreg : Reg L.val a := by
    by_cases h0 : a = 0
    · exact ⟨0,by rw [map_zero,h0]⟩
    have := primeDVR hx L
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    simpa [hd,ord] using sectionAtPrime ha h0 L
  obtain ⟨s,hs⟩ := restrictOfReg ν hreg
  have hs' := Adjunction.restrictionSquare h g comm hs
  rw [he] at hs'
  rw [restrictUnique hr hs',RingEquiv.symm_apply_apply]
  exact ⟨a,ha,hs⟩

theorem traceImage [IsAlgClosed k] [CharP k p] [Fact p.Prime] (hy : IsNormal Y.S)
    (K : Frame Y (n+1)) (R : Frame V n) (hr : Residue ν' K R) (D : Divisor Y)
    (e : ℕ) (b z : V.F) (hb : b ∈ Image ν' (K.K+L'.divisor+RoundUp ((p^e) • D)))
    (ht : Trace R (p^e) b z) : z ∈ Image ν' (K.K+L'.divisor+RoundUp D) := by
  obtain ⟨f,hf,h⟩ := hb
  obtain ⟨s,hs,he⟩ := Frobenius.residue hy K R hr e f _ b h (operator_trace K p e f)
  rw [← (trace_iff R p e _ _).mp ht,(trace_iff R p e _ _).mp he]
  exact ⟨_,traceSection hy K L' D e hf,hs⟩

end BCHM.Comparison.ResidueGlue
end
