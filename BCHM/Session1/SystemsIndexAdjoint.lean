module

public import BCHM.Types.Bounded
public import BCHM.Session3.ValRegular
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedOperator
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BBTraceOperator
import BCHM.Session1.FrameRelations
import BCHM.Session1.SystemsPrimitive
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
The logarithmic adjoint system on a regular variety has no fixed part
at the generic point of the chosen prime. Generation of Frobenius
pushforwards is needed only there, so no regularity of the prime is
required. This treats contracted and uncontracted primes uniformly.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
    {K D H B : Divisor X} {n p d q : ℕ} {x : X.S}

private theorem survives_dvr (hx : IsNormal X.S) (Q : Prime X)
    (hq : 0 < q) (z : X.S.presheaf.stalk Q.val)
    (h : Scheme.ord (algebraMap _ X.S.functionField z) Q.val = 1) :
    z^(q-1) ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal
      (X.S.presheaf.stalk Q.val), w = y^q} := by
  have := primeStalkDVR hx Q
  let R := X.S.presheaf.stalk Q.val
  let a := algebraMap R X.S.functionField
  have hz : z ≠ 0 := fun he => by simp [he] at h
  have hz' : a z ≠ 0 := Scheme.algebraMap_functionField_ne_zero hz
  have hd (y : R) (hy : y ∈ IsLocalRing.maximalIdeal R) : z ∣ y := by
    by_cases h0 : y = 0
    · rw [h0];exact dvd_zero _
    have hy' := (Scheme.mem_maximalIdeal_iff_one_le_ord (X := X.S) (x := Q.val) h0).mp hy
    have ha : a y ≠ 0 := Scheme.algebraMap_functionField_ne_zero h0
    obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X.S) (x := Q.val)
      (a y / a z)).mpr (by rw [Scheme.ord_div _ ha hz',h]; exact sub_nonneg.mpr hy')
    exact ⟨b,FaithfulSMul.algebraMap_injective R X.S.functionField
      (by rw [map_mul,hb,mul_div_cancel₀ _ hz'])⟩
  have hle : Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal R, w = y^q} ≤
      Ideal.span ({z^q} : Set R) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (hd y hy) q)
  intro hm
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (hle hm)
  rw [show z^q = z^(q-1)*z by rw [← pow_succ,Nat.sub_add_cancel hq],mul_assoc] at hu
  have hun : IsUnit z := IsUnit.of_mul_eq_one u
    (mul_left_cancel₀ (pow_ne_zero (q-1) hz) (hu.symm.trans (mul_one _).symm))
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := Q.val) hun
  rw [h] at ho
  contradiction

theorem survives_mark (hx : IsNormal X.S) (hq : 0 < q) (hc : Cartier B)
    (hb : B = 0 ∨ ∃ Q : Prime X, B = Q.divisor ∧ x = Q.val) :
    ∃ z : X.S.presheaf.stalk x,
      LocalEquation ((q-1) • B) x (algebraMap _ X.S.functionField z) ∧
      z ∉ Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), w = y^q} := by
  rcases hb with rfl | ⟨Q,rfl,rfl⟩
  · refine ⟨1,⟨⊤,trivial,by simp,fun _ _ => by simp [ord]⟩,?_⟩
    have hle : Ideal.span {w | ∃ y ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x),
        w = y^q} ≤ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact Ideal.pow_mem_of_mem _ hy _ hq
    exact fun h => (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) (hle h)
  have := primeStalkDVR hx Q
  obtain ⟨V,f,hV,hf,he⟩ := hc Q.val
  have h : Scheme.ord f Q.val = 1 := by
    have ho := he Q hV
    simp only [Prime.divisor,Finsupp.single_eq_same,ord] at ho
    exact_mod_cast ho.symm
  obtain ⟨z,rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := X.S) (x := Q.val) f).mpr
    (by rw [h];decide)
  refine ⟨_,⟨V,hV,by rw [map_pow];exact pow_ne_zero _ hf,fun P hP => ?_⟩,
    survives_dvr hx Q hq z h⟩
  rw [map_pow,Finsupp.smul_apply,nsmul_eq_mul,he P hP]
  simp only [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]


theorem perfect [CharP k p] (hp : p.Prime) (hw : Graphs.Regular X) (hk : IsCanonical K)
    (e : ℕ) (he : 0 < e) : ∃ T, PerfectTrace K (p^e) T := by
  have := X.locallyFiniteType
  obtain ⟨n,hd,ω,hω,hK⟩ := hk
  let D : Comparison.Frame X n := ⟨hd,ω,hω,K,hK⟩
  obtain ⟨x,_,hs,hc⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨T,hT⟩ := BB.rationalOperator hp D e he x hs hc
  exact ⟨T,hT.1,fun y => Operator.pairing hw.normal hp D e he T hT y (hw y)⟩

variable {Y : Variety k}


def GeneratesPowers (D : Divisor Y) (q : ℕ) (x : Y.S) :=
  ∀ t, LocalEquation D x t → ∀ u : Y.S.presheaf.stalk x,
    ∃ (m : ℕ) (a : Fin m → Y.S.presheaf.stalk x) (z : Fin m → Y.F),
      (∀ i, z i ∈ complete D 1) ∧
      algebraMap _ Y.S.functionField u =
        ∑ i, (algebraMap _ Y.S.functionField (a i))^q * (t * z i)


set_option maxHeartbeats 750000 in
theorem asymptotic_generation [CharP k p] (hp : p.Prime) (hw : IsNormal X.S)
    (hd : topologicalKrullDim X.S = d) {s : Fin n → X.F}
    (hs : Embedding H s) (hh : AbsoluteAmple H) (hc : Cartier D) :
    ∀ᶠ e : ℕ in atTop, ∀ y : X.S, GeneratesPowers (D + p^e • ((d+1) • H)) (p^e) y := by
  obtain ⟨c,hc'⟩ := Generation.free_of_frobenius hw hd hs
  let M := D - c • H
  have hM : Cartier M := Generation.cartier_sub hc (Generation.cartier_nat hs.1 _)
  have hl := Generation.ample_shift hw hh (fun q => M + q • H)
    (fun q => cartier_add hM (Generation.cartier_nat hs.1 _)) (M ⊔ -M) (by
      intro q P
      simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sup_apply,
        Finsupp.neg_apply,nsmul_eq_mul,add_sub_cancel_right,← abs_eq_max_neg]
      exact le_rfl)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually hl] with e he y
  apply hc' _ (pow_pos hp.pos e) _ _ y
  rw [show D+p^e • ((d+1) • H)-(d*p^e+c) • H = M+p^e • H by
    rw [smul_smul,Nat.mul_succ,Nat.mul_comm _ d,add_smul,add_smul];unfold M;abel]
  exact he

theorem generate_of_powers [CharP k p] (hp : p.Prime) (hw : Graphs.Regular X)
    (hk : IsCanonical K) (hD : Cartier D)
    (hb : B = 0 ∨ ∃ Q : Prime X, B = Q.divisor ∧ x = Q.val)
    (hfr : ∀ᶠ e : ℕ in atTop, GeneratesPowers (K+B+p^e • D) (p^e) x) :
    ∃ z ∈ complete (K+B+D) 1, GeneratesAt (K+B+D) 1 z x := by
  have hc : Cartier B ∧ 0 ≤ B := by
    rcases hb with rfl|⟨P,rfl,_⟩
    · exact ⟨by simpa using Generation.cartier_nat hD 0,le_rfl⟩
    refine ⟨hw.integralCartier _ (integralPrime _),fun Q => ?_⟩
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  have hk' := hw.integralCartier _ (integralCanonical hk)
  have hc' := cartier_add (cartier_add hk' hc.1) hD
  obtain ⟨e,he,he'⟩ := ((eventually_gt_atTop 0).and hfr).exists
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos e
  obtain ⟨T,hT⟩ := perfect hp hw hk e he
  let E := (q-1) • B
  have hE : Cartier E := Generation.cartier_nat hc.1 _
  have hge (y : X.S) : ∃ z : X.S.presheaf.stalk y,
      LocalEquation E y (algebraMap _ X.S.functionField z) := by
    obtain ⟨V,f,hV,hf⟩ := hE y
    have h : 1 ∈ complete E 1 :=
      (unroundedSectionTest _ _ _ _ one_ne_zero).mpr (fun P _ => by
        simp only [ord,Scheme.ord_one,Pi.zero_apply,Int.cast_zero,Nat.cast_one,one_mul,zero_add,E,
          Finsupp.smul_apply,nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (hc.2 P))
    have hf' : LocalEquation E y f := ⟨V,hV,hf⟩
    obtain ⟨z,hz⟩ := Pairing.section_germ hw.normal hf' h
    exact ⟨z,by rw [hz,mul_one];exact hf'⟩
  have hsec := Pairing.trace_sections hw.normal hq hT hk' hc' hge
  have hfree : GeneratesPowers (((1:ℤ)-q) • K+q • (K+B+D)-E) q x := by
    rw [show ((1:ℤ)-q) • K+q • (K+B+D)-E = K+B+q • D by
      ext P
      simp only [E,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
        zsmul_eq_mul,nsmul_eq_mul]
      push_cast [Nat.cast_sub hq]
      ring]
    exact he'
  obtain ⟨z,hz,hg⟩ := Pairing.trace_generatesAt hw.normal hq hT hk' hc' x
    (survives_mark hw.normal hq hc.1 hb) hfree
  exact ⟨z,hsec hz,hg⟩

end BCHM.Bounded.Index
end
