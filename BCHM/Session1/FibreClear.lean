module
public import BCHM.Session1.FibreIntegral
public import BCHM.Session1.FibreAmple
public import BCHM.Session1.BirationalBig
import BCHM.Session1.RealDegree
import BCHM.Session1.RationalInterior
import BCHM.Session1.Volume
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.Sections
import BCHM.Session5.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Pass from a real effective representative on the normalized fibre to
one on the ordinary generic fibre. The rational hull argument follows
the method of Session5.FieldRational, using Clearable for the horizontal
inequalities. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Generic
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}
  {D E : Divisor X} {G H : Divisor T}

namespace Horizontal

lemma scale {a : ℝ} (ha : 0 ≤ a) (hd : Clearable π D) : Clearable π (a • D) := by
  obtain ⟨n,c,A,hA,h⟩ := hd
  refine ⟨n,fun i => a*c i,A,hA,fun P hp => ?_⟩
  simp only [← smul_smul,← Finset.smul_sum,← smul_add,Finsupp.smul_apply,smul_eq_mul]
  exact mul_nonneg ha (h P hp)

lemma add (hd : Clearable π D) (he : Clearable π E) : Clearable π (D+E) := by
  obtain ⟨n,c,A,hA,h⟩ := hd
  obtain ⟨m,d,B,hB,g⟩ := he
  refine ⟨n+m,Fin.append c d,Fin.append A B,?_,fun P hp => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hA,hB]
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  rw [add_add_add_comm,Finsupp.add_apply]
  exact add_nonneg (h P hp) (g P hp)

lemma of_section (S : GenericStage F) (hx : IsNormal X.S)
    (hc : Contraction π) (hd : Cartier D) (h : F.totalMap.Weil D G)
    {z : T.F} (hz : z ≠ 0) (hs : ∀ Q : Prime T, 0 ≤ (ord Q z : ℝ) + G Q) :
    Clearable π D := by
  obtain ⟨m,w,hm,hw,hs⟩ := S.sectionDown hx hc hd h hz hs
  obtain ⟨J,hJ,_⟩ := principalExists w hw
  refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => J,fun _ => ⟨_,hJ⟩,fun P hp => ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Fin.sum_univ_one,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hJ.2,
    ← mul_nonneg_iff_of_pos_left hm',mul_add,mul_inv_cancel_left₀ hm'.ne',add_comm]
  exact hs P hp


variable {L : Divisor X →ₗ[ℝ] Divisor T}

lemma coordinates (S : GenericStage F) (hx : IsNormal X.S) (hc : Contraction π)
    (hw : ∀ A, F.totalMap.Weil A (L A))
    {n : ℕ} (A : Fin n → Divisor X) (ha : ∀ i, Cartier (A i))
    (c : Fin n → ℝ) (s : Fin n → T.F) (B : Fin n → Divisor T)
    (hb : ∀ i, Principal (B i) (s i))
    (he : 0 ≤ ∑ i, c i • (L (A i) + B i)) :
    Clearable π (∑ i, c i • A i) := by
  let P : Set (Fin n → ℝ) := {x | Clearable π (∑ i, x i • A i)}
  have hp : Convex ℝ P := by
    intro x hx y hy a b ha hb _
    change Clearable π (∑ i, (a * x i + b * y i) • A i)
    simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum]
    exact add (scale ha hx) (scale hb hy)
  let E := ∑ i, c i • (L (A i) + B i)
  change c ∈ P
  rw [← hp.convexHull_eq]
  apply Session5.rationalHull c (E.support.image E)
  intro φ _ hφ hr
  obtain ⟨N,m,hN,hm⟩ := commonMultiple _ hr
  let M := ∑ i, φ (c i) • A i
  let t := ∏ i, s i ^ m i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hb i).1
  have hM : Cartier ((N:ℝ) • M) := by
    unfold M
    rw [Finset.smul_sum]
    apply Comparison.cartierSum
    intro i
    rw [smul_smul,hm,Int.cast_smul_eq_zsmul]
    exact Comparison.cartierInt (ha i) _
  have heq (Q : Prime T) :
      (ord Q t : ℝ) + L ((N:ℝ) • M) Q = N * φ (E Q) := by
    unfold E M t ord
    rw [map_smul,map_sum,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply,map_sum,Finset.mul_sum,Scheme.ord_prod _ _ _
      (fun i _ => zpow_ne_zero _ (hb i).1),Int.cast_sum,← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨a,hQ⟩ := coeff_integer ((hw _).cartier (ha i)) Q
    rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
      Finsupp.add_apply,hQ,(hb i).2,← Int.cast_add,mul_comm (c i),← zsmul_eq_mul,
      map_zsmul,zsmul_eq_mul,Int.cast_add,mul_comm _ (φ _),← mul_assoc,hm,
      ← mul_assoc,hm,Scheme.ord_zpow,Int.cast_mul,mul_add,add_comm]
    rfl
  have hs (Q : Prime T) : 0 ≤ (ord Q t : ℝ) + L ((N:ℝ) • M) Q := by
    rw [heq]
    apply mul_nonneg (Nat.cast_nonneg _)
    by_cases hz : E Q = 0
    · rw [hz,map_zero]
    exact (hφ _ (Finset.mem_image_of_mem E (Finsupp.mem_support_iff.mpr hz))
      (lt_of_le_of_ne (he Q) (Ne.symm hz))).le
  have h := of_section S hx hc hM (hw _) ht hs
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have h' := scale (inv_nonneg.mpr hn.le) h
  rw [inv_smul_smul₀ hn.ne'] at h'
  exact h'

lemma descend (S : GenericStage F) (hx : IsNormal X.S) (hc : Contraction π)
    (hw : ∀ A, F.totalMap.Weil A (L A))
    (hd : RCartier D) {V : Variety Ω} {q : T.S ⟶ V.S} (hv : IsIso V.toSpec)
    (hb : Big q (L D)) : Clearable π D := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  obtain ⟨m,d,B,hB,h⟩ := clear_big hb
  choose s hs using hB
  let M : Fin (n+m) → Divisor X := Fin.append A 0
  let b := Fin.append c d
  let g : Fin (n+m) → T.F := Fin.append 1 s
  let R : Fin (n+m) → Divisor T := Fin.append 0 B
  have hm (i) : Cartier (M i) := by
    cases i using Fin.addCases with
    | left j => simpa only [M,Fin.append_left] using hA j
    | right j => simpa only [M,Fin.append_right,Pi.zero_apply] using Comparison.cartierZero (X:=X)
  have hr (i) : Principal (R i) (g i) := by
    cases i using Fin.addCases with
    | left j => simp [R,g,Principal,ord]
    | right j => simpa only [R,g,Fin.append_right] using hs j
  have eq : ∑ i, b i • M i = ∑ i, c i • A i := by
    simp [M,b,Fin.sum_univ_add]
  rw [← eq]
  refine coordinates S hx hc hw M hm b g R hr (fun Q => ?_)
  have hq := h Q (V.toSpec.homeomorph.injective (Subsingleton.elim _ _))
  simpa only [Fin.sum_univ_add,M,b,R,Fin.append_left,Fin.append_right,Pi.zero_apply,
    add_zero,map_zero,zero_add,map_sum,map_smul,Finsupp.zero_apply] using hq

theorem big_down [IsAlgClosed k] [IsAlgClosed Ω] (S : GenericStage F)
    (hx : IsNormal X.S) (hc : Contraction π) (hw : ∀ A, F.totalMap.Weil A (L A))
    (hd : RCartier D) (hb : AbsBig (L D)) : Big π D := by
  obtain ⟨A,⟨V,q,hv,hq,ha⟩,hle⟩ := hb
  obtain ⟨J,hJ,_⟩ := effectiveAmple hx hc.1
  have hcart := (hw _).cartier hJ.1
  obtain ⟨t,ht,hb⟩ := big_sub_small q hq F.normal
    (show Big q (L D) from ⟨A,ha,hle⟩) (realCartier hcart)
  apply big_of_clearable π hc.1 hx (pos_ample (ampleOfCartier hJ) ht)
  rw [sub_eq_add_neg,← neg_smul]
  apply descend S hx hc hw (realAdd hd (realSmul (realCartier hJ.1) _)) hv (q := q)
  rwa [map_add,map_smul]

end Horizontal

end BCHM.Generic
end
