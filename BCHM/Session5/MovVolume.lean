module

public import BCHM.Session5.Rational
public import BCHM.Types.Quotient
import BCHM.Session1.FrameRelations
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Positivity of a continuous homogeneous volume implies bigness.
Only the existence of sections of large multiples at rational points
of the positive locus is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {f : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

theorem rationalRealMultiple {r : ℕ} (x : Fin r → ℝ) (hx : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ (N : ℕ) (n : Fin r → ℤ), 0 < N ∧ ∀ i, (N : ℝ) * x i = n i := by
  choose q hq using hx
  let N := ∏ i, (q i).den
  have hd (i) : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  choose d hd using hd
  refine ⟨N,fun i => d i * (q i).num,Finset.prod_pos fun i _ => (q i).den_pos,fun i => ?_⟩
  have he : (q i).num = q i * (q i).den :=
    (div_eq_iff (by exact_mod_cast (q i).den_ne_zero : ((q i).den : ℚ) ≠ 0)).mp (q i).num_div_den
  rw [hq]
  norm_cast
  rw [hd i,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,he]
  ring

theorem ampleCombine {D E : Divisor X} (h : Ample f D) (h' : Ample f E)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Ample f (a • D + b • E) := by
  obtain ⟨m,c,A,hA,rfl⟩ := h
  obtain ⟨n,d,B,hB,rfl⟩ := h'
  refine ⟨m+1+n,Fin.append (m := m+1) (n := n+1) (fun i => a*c i) (fun i => b*d i),
    Fin.append (m := m+1) (n := n+1) A B,?_,?_⟩
  · intro i
    change Fin ((m+1)+(n+1)) at i
    cases i using Fin.addCases (m := m+1) (n := n+1) with
    | left i => simpa using And.intro (mul_pos ha (hA i).1) (hA i).2
    | right i => simpa using And.intro (mul_pos hb (hB i).1) (hB i).2
  erw [Fin.sum_univ_add (a := m+1) (b := n+1)]
  simp only [Fin.append_left,Fin.append_right,Finset.smul_sum,smul_smul]

theorem bigCombine {D E : Divisor X} (h : Big f D) (h' : Big f E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : a+b=1) :
    Big f (a • D + b • E) := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [zero_add] at h₁
    simpa [h₁] using h'
  rcases hb.eq_or_lt with rfl|hb
  · simp only [add_zero] at h₁
    simpa [h₁] using h
  obtain ⟨A,hA,hd⟩ := h
  obtain ⟨B,hB,he⟩ := h'
  refine ⟨_,ampleCombine hA hB ha hb,fun P => ?_⟩
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hd P) ha.le)
    (mul_le_mul_of_nonneg_left (he P) hb.le)

theorem ampleLessPrincipal {H G : Divisor X} {s : X.F} (h : AmpleCartier f H)
    (hs : Principal G s) : AmpleCartier f (H-G) := by
  have hg : Cartier G := fun _ => ⟨⊤,s,trivial,hs.1,fun P _ => hs.2 P⟩
  refine ⟨by simpa only [sub_eq_add_neg] using
    Session1.cartier_add h.1 (Session1.cartier_neg hg),fun V x hx => ?_⟩
  obtain ⟨m,t,A,hm,ht,hxA,ha,he⟩ := h.2 V x hx
  have ht' := ((he x).mp hxA).2.1
  have hu := mul_ne_zero ht' (pow_ne_zero m hs.1)
  have hq (P : Prime X) : (ord P (t*s^m) : ℝ) + m * (H-G) P = ord P t + m * H P := by
    simp only [Finsupp.sub_apply,hs.2,ord,Scheme.ord_mul ht' (pow_ne_zero m hs.1),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  refine ⟨m,t*s^m,A,hm,(unroundedSectionTest _ _ _ _ hu).mpr ?_,hxA,ha,fun y => ?_⟩
  · intro P hP
    rw [hq]
    exact (unroundedSectionTest _ _ _ _ ht').mp ht P hP
  rw [he]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨_,O,hy,ho⟩
    exact ⟨hu,O,hy,fun P hp => (hq P).trans (ho P hp)⟩
  · rintro ⟨_,O,hy,ho⟩
    exact ⟨ht',O,hy,fun P hp => (hq P).symm.trans (ho P hp)⟩

theorem hasSectionOfPositive {D : Divisor X} (h : 0 < hZero D) :
    ∃ s : X.F, s ≠ 0 ∧ IsSection D ⊤ 1 s := by
  by_contra! hn
  have hb : Submodule.span k {t : X.F | IsSection D ⊤ 1 t} = ⊥ := by
    apply bot_unique
    refine Submodule.span_le.mpr fun s hs => ?_
    exact (show s = 0 from by_contra fun h => hn s h hs)
  unfold hZero at h
  rw [hb] at h
  simp at h

variable {n : ℕ} {v : Divisor X → ℝ}

theorem volumeAlong (hv : IsVolume X n v) {M A : Divisor X}
    (hm : RCartier M) (ha : RCartier A) :
    Continuous fun t : ℝ => v (M + t • A) := by
  obtain ⟨m,c,D,hD,rfl⟩ := hm
  obtain ⟨l,d,E,hE,rfl⟩ := ha
  let F := Fin.append D E
  have hf (i) : Cartier (F i) := by cases i using Fin.addCases <;> simp [F,hD,hE]
  let e (t : ℝ) := Fin.append c (fun i => t*d i)
  have he : Continuous e := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left i => simpa [e] using (continuous_const (X := ℝ) (y := c i))
    | right i => simpa [e] using (continuous_id.mul_const (d i))
  apply ((hv.2.2 _ F hf).comp he).congr
  intro t
  simp only [Function.comp_apply,F,e,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Finset.smul_sum,smul_smul]

theorem bigAtRational (hv : IsVolume X n v) {D H : Divisor X}
    (hd : RCartier D) (hc : ∃ m : ℕ, 0 < m ∧ Cartier (m • D)) (hp : 0 < v D)
    (hh : AmpleCartier f H) {ε : ℝ} (hε : 0 < ε) : Big f (D+ε • H) := by
  obtain ⟨m,hm,hc⟩ := hc
  have hp' : 0 < v (m • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,hv.2.1 D hd _ (Nat.cast_nonneg _)]
    positivity
  have hs := (hv.1 _ hc).eventually (lt_mem_nhds hp')
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  obtain ⟨l,hl,h⟩ := (hs.and (eventually_ge_atTop N)).exists
  have hl' : 0 < hZero (l • m • D) := by
    by_contra! h0
    have hz := Nat.eq_zero_of_le_zero h0
    simp [hz] at hl
  obtain ⟨s,hs,hs'⟩ := hasSectionOfPositive hl'
  obtain ⟨G,hg,_⟩ := principalExists s hs
  let w := (l : ℝ)*m
  have hw : 1/ε < w := hN.trans_le
    ((Nat.cast_le.mpr h).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast hm : (1 : ℝ) ≤ m)))
  have hw' : 0 < w := (by positivity : 0 < 1/ε).trans hw
  have hα : 0 < ε-w⁻¹ := sub_pos.mpr ((inv_lt_iff_one_lt_mul₀ hw').mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hw))
  have hH : Ample f H := ⟨0,fun _ => 1,fun _ => H,fun _ => ⟨one_pos,hh⟩,by simp⟩
  have hG : Ample f (H-G) := ⟨0,fun _ => 1,fun _ => H-G,
    fun _ => ⟨one_pos,ampleLessPrincipal hh hg⟩,by simp⟩
  refine ⟨_,ampleCombine hH hG hα (inv_pos.mpr hw'),fun P => ?_⟩
  have hP := (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  simp only [Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul,← hg.2] at hP
  have hs'' : -(w⁻¹ * G P) ≤ D P := by
    rw [← mul_neg,inv_mul_le_iff₀ hw']
    unfold w
    linarith
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.sub_apply]
  linarith

end BCHM.NV
end

/-! Rational points of an open neighbourhood generate its centre by
convex combinations. This works for all finite coefficient spaces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {f : X.S ⟶ U.S}

theorem rationalNeighbourhood {r : ℕ} (P : Set (Fin r → ℝ)) (hp : Convex ℝ P)
    (x : Fin r → ℝ) (h : ∀ᶠ y : Fin r → ℝ in 𝓝 x, (∀ i, ∃ q : ℚ, y i = (q : ℝ)) → y ∈ P) : x ∈ P := by
  let W := {y : Fin r → ℝ | (∀ i, ∃ q : ℚ, y i = (q : ℝ)) → y ∈ P}
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (show W ∈ 𝓝 x from h)
  choose a ha ha' using fun i => exists_rat_btwn (show x i - ε < x i by linarith)
  choose b hb' hb'' using fun i => exists_rat_btwn (show x i < x i + ε by linarith)
  let S := (Finset.univ.image fun i => x i - a i) ∪ (Finset.univ.image fun i => b i - x i)
  rw [← hp.convexHull_eq]
  refine Session5.rationalHull x S P fun φ hφ hs hr => hb ?_ hr
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  intro i
  have h₁ := hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
    (fun i => x i - a i) (Finset.mem_univ i))) (sub_pos.mpr (ha' i))
  have h₂ := hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
    (fun i => b i - x i) (Finset.mem_univ i))) (sub_pos.mpr (hb' i))
  rw [map_sub,Session5.linear_rat φ hφ] at h₁ h₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ha i,hb'' i]

theorem positiveVolume {n : ℕ} {v : Divisor X → ℝ} (hv : IsVolume X n v)
    {M A : Divisor X} (hm : RCartier M) (ha : AbsAmple A)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ᶠ i in atTop, δ ≤ v (M + t i • A)) : AbsBig M := by
  obtain ⟨T,f,hi,hf,ha⟩ := ha
  have hu := (volumeAlong hv hm (Session1.ampleReal ha)).continuousAt.tendsto.comp ht
  have hpos : 0 < v M := hδ.trans_le (by
    simpa only [zero_smul,add_zero] using ge_of_tendsto hu hb)
  obtain ⟨_,_,H,hH,_⟩ := ha
  have hh := (hH 0).2
  have hc := Session1.realCartier hh.1
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < v (M + s • H 0) :=
    (volumeAlong hv hm hc).continuousAt.eventually (lt_mem_nhds (by simpa using hpos))
  obtain ⟨s,hs,hs'⟩ := (hn.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0) (a := 0))).and
    self_mem_nhdsWithin |>.exists
  have hs'' : 0 < -s := neg_pos.mpr hs'
  obtain ⟨m,c,B,hB,hM⟩ := Session1.realAdd hm (Session1.realSmul hc s)
  let D (z : Fin m → ℝ) := ∑ i, z i • B i
  let P : Set (Fin m → ℝ) := {z | Big f (D z + (-s) • H 0)}
  have hp : Convex ℝ P := by
    intro x hx y hy a b ha hb h
    have e : D (a • x + b • y) = a • D x + b • D y := by
      simp only [D,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.sum_add_distrib,
        Finset.smul_sum,smul_smul]
    change Big f (D _ + _)
    rw [e,show a • D x + b • D y + (-s) • H 0 =
      a • (D x + (-s) • H 0) + b • (D y + (-s) • H 0) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul]]
    exact bigCombine hx hy ha hb h
  have hD : c ∈ P := by
    apply rationalNeighbourhood P hp c
    have hc : 0 < v (D c) := by unfold D; rw [← hM]; exact hs
    have hn : ∀ᶠ z in 𝓝 c, 0 < v (D z) :=
      (hv.2.2 m B hB).continuousAt.eventually (lt_mem_nhds hc)
    filter_upwards [hn] with z hz
    intro hr
    obtain ⟨N,l,hN,hl⟩ := rationalRealMultiple z hr
    have hmult : Cartier (N • D z) := by
      have e : N • D z = ∑ i, l i • B i := by
        unfold D
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hl,Int.cast_smul_eq_zsmul]
      rw [e]
      exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hB i) _
    exact bigAtRational hv ⟨m,z,B,hB,rfl⟩ ⟨N,hN,hmult⟩ hz hh hs''
  change Big f ((∑ i, c i • B i)+(-s) • H 0) at hD
  rw [← hM,neg_smul,add_neg_cancel_right] at hD
  obtain ⟨L,hL,hM⟩ := hD
  exact ⟨L,⟨T,f,hi,hf,hL⟩,hM⟩

end BCHM.NV
end
