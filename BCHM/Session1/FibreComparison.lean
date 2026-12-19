module

public import BCHM.GenericFibreSteps
import BCHM.Session1.IntegralChange
import BCHM.Session3.Rational
import BCHM.Session1.BaseEquations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Local functoriality of the real Cartier pullback at the geometric generic
point. The integer functional argument is as in Divisors and DesProper,
with a morphism of varieties over different fields of constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Generic
open Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}
  {D E : Divisor X} {G H : Divisor T}

theorem Pull.linear (h : Pull F D G) (g : Pull F E H) (r : ℝ) :
    Pull F (D + r • E) (G + r • H) := by
  obtain ⟨n,A,c,hA,rfl,hG⟩ := h
  obtain ⟨m,B,d,hB,rfl,hH⟩ := g
  refine ⟨n+m,Fin.append A B,Fin.append c (fun i => r * d i),?_,?_,fun P => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hA,hB]
  · simp [Fin.sum_univ_add, Finset.smul_sum,mul_smul]
  obtain ⟨a,ha,he⟩ := hG P
  obtain ⟨b,hb,hf⟩ := hH P
  refine ⟨Fin.append a b,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa only [Fin.append_left] using ha j
    · intro j; simpa only [Fin.append_right] using hb j
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,he,hf,Fin.sum_univ_add,Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right,mul_assoc]

theorem Pull.add (h : Pull F D G) (g : Pull F E H) : Pull F (D+E) (G+H) := by
  simpa using h.linear g 1

private lemma coord_ord {r : ℕ} (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ)
    (hn : ∀ i, φ (c i) = n i) (t : Fin r → X.F) (ht : ∀ i, t i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (t i) : ℝ)) = (ord P (∏ i, t i ^ n i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ht i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hn, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

theorem Pull.zero (hx : IsNormal X.S) (h : Pull F 0 G) : G = 0 := by
  obtain ⟨r,A,c,_,h0,h⟩ := h
  ext Q
  rw [Finsupp.zero_apply]
  by_contra hne
  obtain ⟨a,ha,he⟩ := h Q
  choose B hb hB using ha
  let V : X.S.Opens := ⟨⋂ i, (B i : Set X.S), isOpen_iInter_of_finite fun i => (B i).isOpen⟩
  obtain ⟨φ, n, hp, hn⟩ := integerFunctional c {|G Q|} (by simp [hne])
  let t := ∏ i, a i ^ n i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hB i).1
  have hz (P : Prime X) (hP : P.val ∈ V) : ord P t = 0 := by
    have hsum : (∑ i, c i * (ord P (a i) : ℝ)) = 0 := by
      have h' := congrArg (fun D : Divisor X => D P) h0.symm
      simp only [Finsupp.zero_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at h'
      exact (Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
        ((hB i).2 P (Set.mem_iInter.mp hP i)).symm).trans h'
    have hz := coord_ord c φ n hn a (fun i => (hB i).1) P
    rw [hsum, map_zero] at hz
    exact_mod_cast hz.symm
  obtain ⟨u,hu,hut⟩ := germ_unit_of_order_zero hx (V := V)
    (x := F.totalMap.f Q.val) (Set.mem_iInter.mpr hb) t ht hz
  have heq : ∏ i, F.incl (a i) ^ n i = F.incl t := by simp [t,map_prod,map_zpow₀]
  have hmap := compatible_stalk (f := F.totalMap.f) (i := F.incl) F.generic Q.val u
  have hφ : φ (G Q) = 0 := by
    rw [he,coord_ord c φ n hn (fun i => F.incl (a i))
      (fun i => (map_ne_zero F.incl).mpr (hB i).1) Q,heq,← hut,← hmap,ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (F.totalMap.f.stalkMap Q.val).hom),
      Int.cast_zero]
  have hpos := hp _ (Finset.mem_singleton_self _)
  rcases le_total 0 (G Q) with h|h
  · simp [abs_of_nonneg h,hφ] at hpos
  · simp [abs_of_nonpos h,hφ] at hpos

theorem Pull.unique (hx : IsNormal X.S) (h : Pull F D G) (g : Pull F D H) : G = H := by
  have hh := h.linear g (-1)
  rw [neg_one_smul,add_neg_cancel,neg_one_smul,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp (hh.zero hx)

theorem real_qcartier (h : QCartier D) : RCartier D := by
  obtain ⟨m,hm,h⟩ := h
  have h' := realSmul (realCartier h) (m : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h'

theorem degree_of_multiple [IsAlgClosed k] (hx : IsNormal X.S) (h : RCartier D)
    {m : ℕ} (hm : 0 < m) {t : X.F} (ht : Principal (m • D) t) (C : Curve X) :
    degree C D = 0 := by
  have hz := (TrivialOnCurves.of_principal (π := 𝟙 X.S) ht).1
  have hr : RestrictsCartier C.f (m • D) 0 := by
    refine ⟨hz,(restrict_zero C.f).2.1,t,1,⟨⊤,trivial,ht.1,fun P _ => ht.2 P⟩,
      one_ne_zero,fun P => ⟨t,1,⟨⊤,trivial,ht.1,fun Q _ => ht.2 Q⟩,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
    · rw [map_one,div_self ht.1]
    · exact map_one _
    · simp [ord]
  have hs : degree C (m • D) = 0 := by rw [degree_cartier hx C hr,map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C h] at hs
  exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end BCHM.Generic
end

