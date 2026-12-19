module

public import BCHM.BoundedSteps
public import BCHM.Types.Bounded
import BCHM.Divisors
import BCHM.Session1.BoundedEmbedding
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedJets
import BCHM.Session1.BoundedPairing
import BCHM.Session1.FrameRelations
import BCHM.Session1.IntersectionOrder
import BCHM.Session1.Volume
import BCHM.Session2.DilutionRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous rounding for a bounded number of marked primes

Discreteness can be used before taking a limit. Every integral row of
bounded size that is already small on the unrounded class vanishes on
the rounded class. The common denominator is bounded independently of
the coefficients of the boundary and of the number of rows. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
variable {k : Type u} [Field k] {X : Variety k} {r l : ℕ} {δ C : ℝ}

def RowSmall (K Γ : Divisor X) (r : ℕ) (C : ℝ) (L : Divisor X →ₗ[ℝ] ℝ) : Prop :=
  (∀ D, IntegralDiv D → ∃ z : ℤ, L D = z) ∧
  (∀ Q ∈ Γ.support, |L Q.divisor| ≤ C) ∧ |L (K+Γ)| ≤ C/r

private lemma integral_lc (K : Divisor X) (hK : IntegralDiv K)
    (S : Finset (Prime X)) (z : Prime X → ℤ) (l : ℕ) :
    IntegralDiv (l • K + ∑ Q ∈ S, z Q • Q.divisor) := by
  intro P
  obtain ⟨a,ha⟩ := hK P
  refine ⟨l*a + ∑ Q ∈ S, z Q * if Q = P then 1 else 0,?_⟩
  simp [Prime.divisor,Finsupp.single_apply,
    nsmul_eq_mul,zsmul_eq_mul,ha]

private lemma sum_coordinates (Γ : Divisor X) :
    Γ = ∑ Q ∈ Γ.support, Γ Q • Q.divisor := by
  simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
    (Finsupp.sum_single Γ).symm

private lemma row_error (K Γ : Divisor X) (z : Prime X → ℤ) (L : Divisor X →ₗ[ℝ] ℝ)
    (hz : ∀ Q ∈ Γ.support, |(l:ℝ) * Γ Q - z Q| ≤ δ)
    (hL : ∀ Q ∈ Γ.support, |L Q.divisor| ≤ C) :
    |(l:ℝ)*L (K+Γ) - L (l • K + ∑ Q ∈ Γ.support, z Q • Q.divisor)| ≤
      Γ.support.card * (δ*C) := by
  have he : L Γ = ∑ Q ∈ Γ.support, Γ Q * L Q.divisor := by
    conv_lhs => rw [sum_coordinates Γ]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [map_add,map_add,map_nsmul,nsmul_eq_mul,he,mul_add,add_sub_add_left_eq_sub,
    map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [map_zsmul,zsmul_eq_mul,← mul_assoc,← sub_mul,abs_mul]
  exact (Finset.sum_le_sum fun i hi => mul_le_mul (hz i hi) (hL i hi) (abs_nonneg _)
    ((abs_nonneg _).trans (hz i hi))).trans (by simp [mul_assoc])

theorem round_rows (N : ℕ) (C ε : ℝ) (hC : 0 < C) (he : 0 < ε) :
    ∃ (B : ℕ), ∀ (k : Type u) [Field k] (X : Variety k) (K Γ : Divisor X) (r : ℕ),
      IntegralDiv K → Γ.support.card ≤ N → B < r →
      ∃ (l : ℕ) (γ : Divisor X), 0 < l ∧ l ≤ B ∧ IntegralDiv (l • γ) ∧
        (∀ Q, |(l • (γ-Γ)) Q| ≤ if Q ∈ Γ.support then ε else 0) ∧
        ∀ L, RowSmall K Γ r C L → L (l • (K+γ)) = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*(N:ℝ)*C) (1/ε))
  have h₁ := (max_lt_iff.mp hn).1
  have h₂ := (max_lt_iff.mp hn).2
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < 1/ε).trans h₂
  have hn'' : 0 < n := by exact_mod_cast hn'
  have hδ : 1/(n:ℝ) < ε := by rwa [div_lt_iff₀ hn',mul_comm,← div_lt_iff₀ he]
  obtain ⟨a,ha⟩ := exists_nat_gt (2*(n:ℝ)^N*C)
  refine ⟨n^N+a,fun k _ X K Γ r hK hΓ hr => ?_⟩
  let S := Γ.support
  let e := Finset.equivFin S
  obtain ⟨y,l,hl,hl',hy⟩ := Real.exists_pi_nat_abs_mul_sub_lt
    (fun i => Γ (e.symm i).val) hn''
  let z : Prime X → ℤ := fun Q => if h : Q ∈ S then y (e ⟨Q,h⟩) else 0
  have hz (Q) (h : Q ∈ Γ.support) : |(l:ℝ)*Γ Q - z Q| ≤ 1/(n:ℝ) := by
    have h' : Q ∈ S := h
    simpa only [z,dite_eq_left h',Equiv.symm_apply_apply] using (hy (e ⟨Q,h⟩)).le
  let Z := ∑ Q ∈ Γ.support, z Q • Q.divisor
  let γ := (l:ℝ)⁻¹ • Z
  have hγ : l • γ = Z := by rw [← Nat.cast_smul_eq_nsmul ℝ];exact smul_inv_smul₀ (by positivity) _
  have hl'' : l ≤ n^N := hl'.trans (Nat.pow_le_pow_right hn'' hΓ)
  refine ⟨l,γ,hl,by omega,?_,?_,?_⟩
  · rw [hγ]
    simpa using integral_lc (X := X) 0 (fun _ => ⟨0,by simp⟩) S z l
  · intro Q
    rw [smul_sub,hγ]
    have h : Z Q = if Q ∈ Γ.support then (z Q:ℝ) else 0 := by
      simp [Z,zsmul_eq_mul,Prime.divisor,Finsupp.single_apply]
    rw [Finsupp.sub_apply,h,Finsupp.smul_apply,nsmul_eq_mul]
    split
    · rename_i h
      rw [abs_sub_comm]
      exact (hz Q h).trans hδ.le
    · rename_i h
      simp [Finsupp.notMem_support_iff.mp h]
  intro L h
  rw [smul_add,hγ]
  obtain ⟨a',ha'⟩ := h.1 _ (integral_lc K hK S z l)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hsmall : |(l:ℝ)*L (K+Γ)| < 1/2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply lt_of_le_of_lt (mul_le_mul (Nat.cast_le.mpr hl'') h.2.2 (abs_nonneg _) (by positivity))
    rw [← mul_div_assoc,div_lt_div_iff₀ hr' (by norm_num),one_mul,Nat.cast_pow]
    have h : (a:ℝ) < r := Nat.cast_lt.mpr (by omega)
    linarith only [ha,h]
  have herr : |(l:ℝ)*L (K+Γ) - L (l • K + Z)| < 1/2 := by
    refine (row_error K Γ z L hz h.2.1).trans_lt ?_
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hΓ) (by positivity))
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_lt_div_iff₀ hn' (by norm_num)]
    linarith only [h₁]
  change L (l • K + Z) = (a':ℝ) at ha'
  have hlt : |L (l • K + Z)| < 1 := by
    rw [← sub_sub_cancel ((l:ℝ)*L (K+Γ)) (L _)]
    exact (abs_sub _ _).trans_lt (by linarith only [hsmall,herr])
  rw [ha'] at hlt ⊢
  have hz' := Int.abs_lt_one_iff.mp (show |a'| < 1 by exact_mod_cast hlt)
  simp [hz']

end BCHM.Bounded.Assembly
end

/-! # A single embedding for all twists of a fixed model -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open Session1
variable {k : Type u} [Field k] {X : Variety k} {p f : ℕ}

def PreservesAmple (D : Divisor X) : Prop :=
  Cartier D ∧ ∀ J, CanEmbed (complete J 1) J → ∀ i : ℕ, AbsoluteAmple (J + i • D)

private lemma twist_embedded {J A H : Divisor X} (h : LinEq J A)
    (he : CanEmbed (complete H 1) H) :
    CanEmbed (complete (H+(J-A)) 1) (H+(J-A)) := by
  obtain ⟨n,s,hs,_⟩ := he
  obtain ⟨t,ht⟩ := h
  have ht' : Principal (-(J-A)) t⁻¹ :=
    ⟨inv_ne_zero ht.1,fun P => by
      rw [Finsupp.neg_apply,ht.2,ord,ord,Scheme.ord_inv,Int.cast_neg]⟩
  have he' := twistEmbedding ht' hs
  rw [sub_neg_eq_add] at he'
  exact ⟨_,_,he',by rintro _ ⟨i,rfl⟩;exact (he'.2.1 i).2⟩

theorem slope_embedding (F : DescentFrame X p f) (D : Divisor X) (hD : PreservesAmple D) :
    ∃ A : Divisor X, CanEmbed (complete A 1) A ∧
      ∀ J, LinEq J A → ∀ i : ℕ, Cartier (J + i • D) ∧ VanishingSlopes F (J + i • D) := by
  have hx := Pairing.normal (X := X) fun x => (F.snc x).1
  have hs : Cartier F.S := by
    apply cartier_of_frames
    intro x
    obtain ⟨_,n,t,_,_,j,hj,ht⟩ := F.snc x
    obtain ⟨I,hI⟩ := Jets.snc_equation F.reduced t j hj ht 1
    exact ⟨_,by simpa only [one_smul] using hI⟩
  obtain ⟨n,s,he,_⟩ := F.ample
  obtain ⟨m,hm,hm'⟩ := ((GrowthBound.eventuallyEmbedded hx he (cartier_neg F.canon)).and
    (GrowthBound.eventuallyEmbedded hx he (cartier_neg (cartier_add F.canon hs)))).exists
  let A := (m+f+3) • F.H + F.H
  have hA : CanEmbed (complete A 1) A := GrowthBound.sumEmbedding hx he F.ample _
  refine ⟨A,hA,fun J hJ i => ?_⟩
  have hc : Cartier J := by
    have h := twist_embedded hJ hA
    rw [add_sub_cancel] at h
    obtain ⟨_,_,h,_⟩ := h
    exact h.1
  refine ⟨cartier_add hc (Generation.cartier_nat hD.1 _),?_⟩
  intro j hj hj'
  have h₁ := hD.2 _ (twist_embedded hJ hm) i
  have h₂ := hD.2 _ (twist_embedded hJ hm') i
  obtain ⟨U,π,hu,hπ,hH⟩ := GrowthBound.ample F.projective he
  have hε : (0:ℝ) < F.ε := by exact_mod_cast F.margin.1
  have hε' : (F.ε:ℝ) < 1 := by exact_mod_cast F.margin.2
  have hδ : (F.δ:ℝ) < 1 := by exact_mod_cast F.small.2.1
  have hj'' : (j:ℝ) ≤ f+1 := by exact_mod_cast hj'
  have h := add_ample (add_ample
    (pos_ample (ample_at_point π hu h₁) (show 0 < (F.ε:ℝ)/2 by linarith))
    (pos_ample (ample_at_point π hu h₂) (show 0 < 1-(F.ε:ℝ)/2 by linarith)))
    (pos_ample hH (show 0 < (f:ℝ)+3-j-F.δ by linarith))
  refine ⟨U,π,hu,hπ,?_⟩
  convert h using 1
  ext P
  simp only [A,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.neg_apply,
    nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

end BCHM.Bounded.Assembly
end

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
namespace BCHM.Bounded.Assembly
open Session1
variable {k : Type u} [Field k] {X : Variety k}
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

theorem generate_of_powers [CharP k p] (hp : p.Prime) (hw : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (hk : Cartier K) (htr : ∀ e : ℕ, 0 < e → ∃ T, PerfectTrace K (p^e) T) (hD : Cartier D)
    (hb : B = 0 ∨ ∃ Q : Prime X, B = Q.divisor ∧ x = Q.val)
    (hfr : ∀ᶠ e : ℕ in atTop, ∀ y : X.S, GeneratesPowers (K+B+p^e • D) (p^e) y) :
    ∃ z ∈ complete (K+B+D) 1, GeneratesAt (K+B+D) 1 z x := by
  have hc : Cartier B ∧ 0 ≤ B := by
    rcases hb with rfl|⟨P,rfl,_⟩
    · exact ⟨by simpa using Generation.cartier_nat hD 0,le_rfl⟩
    refine ⟨Dilution.primeCartierOnRegular (Pairing.normal hw) hw _,fun Q => ?_⟩
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  have hk' := hk
  have hc' := cartier_add (cartier_add hk' hc.1) hD
  obtain ⟨e,he,he'⟩ := ((eventually_gt_atTop 0).and hfr).exists
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos e
  obtain ⟨T,hT⟩ := htr e he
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
    obtain ⟨z,hz⟩ := Pairing.section_germ (Pairing.normal hw) hf' h
    exact ⟨z,by rw [hz,mul_one];exact hf'⟩
  have hsec := Pairing.trace_sections (Pairing.normal hw) hq hT hk' hc' hge
  have hfree : ∀ y : X.S, GeneratesPowers (((1:ℤ)-q) • K+q • (K+B+D)-E) q y := by
    rw [show ((1:ℤ)-q) • K+q • (K+B+D)-E = K+B+q • D by
      ext P
      simp only [E,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
        zsmul_eq_mul,nsmul_eq_mul]
      push_cast [Nat.cast_sub hq]
      ring]
    exact he'
  obtain ⟨z,hz,hg⟩ := Pairing.trace_generatesAt (Pairing.normal hw) hq hT hk' hc' x
    (survives_mark (Pairing.normal hw) hq hc.1 hb) (hfree x)
  exact ⟨z,hsec hz,hg⟩


theorem adjoint_generated [CharP k p] (h : p.Prime) (hw : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (hp : Stacks.HProjective.IsHProjective X.toSpec) (I : IntersectionForm X d)
    {s : Fin n → X.F} (hs : Embedding H s) (hk : Cartier K)
    (htr : ∀ e : ℕ, 0 < e → ∃ T, PerfectTrace K (p^e) T)
    (hb : B = 0 ∨ ∃ Q : Prime X, B = Q.divisor ∧ x = Q.val) :
    ∃ z ∈ complete (K+B+(d+1) • H) 1, GeneratesAt (K+B+(d+1) • H) 1 z x := by
  have hc : Cartier B := by
    rcases hb with rfl|⟨Q,rfl,_⟩
    · simpa using Generation.cartier_nat hs.1 0
    exact Dilution.primeCartierOnRegular (Pairing.normal hw) hw _
  refine generate_of_powers h hw hk htr (Generation.cartier_nat hs.1 _) hb ?_
  filter_upwards [asymptotic_generation h (Pairing.normal hw) I.dimension hs
    (GrowthBound.ample hp hs) (cartier_add hk hc)] with e he
  exact he

end BCHM.Bounded.Assembly
end
