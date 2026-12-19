module

public import BCHM.Session1.BoundedMarked
public import BCHM.Session1.BoundedResolve
public import BCHM.Session1.BoundedRounding
public import BCHM.Session1.BoundedSelection
public import BCHM.Session1.KleimanDegree
public import BCHM.Session1.KleimanInduction
public import BCHM.Session1.LayerStrict
public import BCHM.Session1.SystemsIndexAtlas
public import BCHM.Session1.SystemsIndexHodge
public import BCHM.Session3.ValRegular
import BCHM.Divisors
import BCHM.Session1.AmpleTwist
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedResolveCharts
import BCHM.Session1.CurveBounds
import BCHM.Session1.HilbertDegree
import BCHM.Session1.IntersectionData
import BCHM.Session1.IntersectionOrder
import BCHM.Session1.KleimanPicard
import BCHM.Session1.Polarization
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.Volume
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral functionals and the index theorem. Polarizing integral
degrees after a large ample twist gives an integral row after
multiplication by the dimension factorial. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Assembly
open Index
open Session1

private theorem leading_integer (P : Polynomial ℚ)
    (hp : ∀ᶠ m : ℕ in atTop, ∃ z : ℤ, P.eval (m:ℚ) = z) :
    ∃ z : ℤ, (P.natDegree.factorial : ℝ) * P.leadingCoeff = z := by
  have h (n : ℕ) : ∀ᶠ m : ℕ in atTop,
      ∃ z : ℤ, (fwdDiff (1:ℚ))^[n] P.eval (m:ℚ) = z := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      filter_upwards [ih,(tendsto_add_atTop_nat 1).eventually ih] with m hm hm'
      obtain ⟨z,hz⟩ := hm
      obtain ⟨u,hu⟩ := hm'
      refine ⟨u-z,?_⟩
      rw [Function.iterate_succ_apply',fwdDiff,← Nat.cast_one (R := ℚ),← Nat.cast_add]
      exact_mod_cast (congrArg₂ (fun x y : ℚ => x-y) hu hz)
  obtain ⟨m,z,hz⟩ := (h P.natDegree).exists
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,
    mul_comm] at hz
  exact ⟨z,by exact_mod_cast hz⟩

variable {k : Type u} [Field k] {W Z : Variety k} {n : ℕ}
    {π : W.S ⟶ Z.S} {H D A : Divisor W}

theorem diagonal_integer (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) (ha : AbsAmple D) (hd : Cartier D) :
    ∃ z : ℤ, I.value (fun _ => D) = z := by
  obtain ⟨Z,π,hz,hπ,h⟩ := ha
  obtain ⟨P,he,_,hp'⟩ := sections_hilbert hw hz hπ hd h I.dimension
  have he' (m : ℕ) : Module.finrank k (Session1.sections D m) = hZero (m • D) := by
    rw [← section_scale]
    rfl
  simp_rw [he'] at hp'
  obtain ⟨z,hzc⟩ := leading_integer P (hp'.mono fun m hm =>
    ⟨(hZero (m • D):ℤ),by rw [hm,Int.cast_natCast]⟩)
  have hl := (polynomial_limit P).const_mul (P.natDegree.factorial:ℝ)
  rw [hzc,he] at hl
  refine ⟨z,tendsto_nhds_unique (I.normalized D hd ⟨Z,π,hz,hπ,h⟩) (hl.congr' ?_)⟩
  filter_upwards [hp'] with m hm
  rw [hm,Rat.cast_natCast,mul_div_assoc]

private theorem diff_integer {E : Type*} [AddCommSemigroup E] {S : E → Prop}
    {f : E → ℝ} (ha : ∀ a b, S a → S b → S (a+b))
    (hf : ∀ x, S x → ∃ z : ℤ, f x = z)
    {D : Fin n → E} (hD : ∀ i, S (D i)) {x : E} (hx : S x) :
    ∃ z : ℤ, Polar.diff f D x = z := by
  induction n generalizing x with
  | zero => exact hf _ hx
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun i => hD i.succ) (ha _ _ hx (hD 0))
    obtain ⟨u,hu⟩ := ih (fun i => hD i.succ) hx
    exact ⟨z-u,by rw [Polar.diff,hz,hu,Int.cast_sub]⟩

theorem mixed_integer (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π)
    (I : IntersectionForm W n) (hh : IntegralAmple π H)
    (G : Fin n → Divisor W) (hg : ∀ i, IntegralAmple π (G i)) :
    ∃ z : ℤ, (n.factorial:ℝ) * I.value G = z := by
  have add : ∀ D E, IntegralAmple π D → IntegralAmple π E → IntegralAmple π (D+E) :=
    fun _ _ => IntegralAmple.add
  have sep : Polar.Separate (IntegralAmple π) I.value := by
    intro A ha i D E hd he
    simpa only [one_smul,one_mul] using
      I.linear A i D E 1 (fun j => realCartier (ha j).1) (realCartier hd.1) (realCartier he.1)
  have he := Polar.diff_diagonal add sep hg hh
  rw [Polar.symSum_eq (I.symmetric G)] at he
  rw [← he]
  exact diff_integer add (fun A ha => diagonal_integer hw hp I ⟨Z,π,hz,hπ,ha.2⟩ ha.1) hg hh

theorem integer_of_twist (hw : Graphs.Regular W)
    (hz : IsIso Z.toSpec) (hh : IntegralAmple π H)
    (F : Divisor W →ₗ[ℝ] ℝ) (h : ∀ G, IntegralAmple π G → ∃ z : ℤ, F G = z)
    (hc : Cartier D) : ∃ z : ℤ, F D = z := by
  obtain ⟨m,hm,ha⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ample_twists hw.normal hz hh hc)).exists
  obtain ⟨z,hz⟩ := h _ ha
  obtain ⟨y,hy⟩ := h _ (hh.multiple hm)
  rw [map_add,hy] at hz
  exact ⟨z-y, by rw [Int.cast_sub];exact eq_sub_of_add_eq hz⟩

theorem row_integer (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (ha : AbsAmple H) (hc : Cartier H)
    (hA : Cartier A) (hD : IntegralDiv D) : ∃ z : ℤ, Index.row hw I H A D = z := by
  obtain ⟨Z,π,hz,hπ,h⟩ := ha
  have hh : IntegralAmple π H := ⟨hc,h⟩
  refine integer_of_twist hw hz hh _ (fun F hf => ?_) (hw.integralCartier D hD)
  rw [row_comm]
  refine integer_of_twist hw hz hh _ (fun G hg => ?_) hA
  exact mixed_integer hw.normal hp hz hπ I hh
    (Fin.cons G (Fin.cons F (fun _ => H))) (by
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨hg,hf,fun _ => hh⟩)

/-- A mobile multiple is sufficient here. An effective representative
may be chosen separately for every prime. -/
def Mobile (D : Divisor W) : Prop :=
  ∀ Q : Prime W, ∃ (m : ℕ) (G : Divisor W) (t : W.F),
    0 < m ∧ Cartier G ∧ 0 ≤ G ∧ G Q = 0 ∧ Principal (G-m • D) t

theorem mobile_of_free (hc : Cartier D) (hf : Generation.Free D) : Mobile D := by
  intro Q
  obtain ⟨z,hz,hz',V,hV,he⟩ := hf Q.val
  obtain ⟨G,hG,_⟩ := principalExists z hz'
  have hG' : Cartier G := fun _ => ⟨⊤,z,trivial,hz',fun P _ => hG.2 P⟩
  refine ⟨1,D+G,z,one_pos,cartier_add hc hG',?_,?_,by
    rw [one_smul,add_sub_cancel_left];exact hG⟩
  · intro P
    have h := (unroundedSectionTest _ _ _ _ hz').mp hz P trivial
    simpa [hG.2,add_comm] using h
  simpa [hG.2,add_comm] using he Q hV

theorem prime_mobile (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (Q : Prime W) (h : Mobile D) : 0 ≤ Index.row hw I H Q.divisor D := by
  obtain ⟨m,G,t,hm,hc',hG,hQ,ht⟩ := h Q
  have hi := Orders.row_principal hw hp I hh hc (hw.primeCartier Q) ht
  rw [map_sub,map_nsmul,nsmul_eq_mul,sub_eq_zero] at hi
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hm)
  rw [← hi]
  have hpos : 0 ≤ Q.divisor := by
    intro P
    simp [Prime.divisor,Finsupp.single_apply];split <;> simp
  apply mul_nonneg (Nat.cast_nonneg _)
  apply disjoint_positive hw I hh hc hG hpos _ hc' (hw.primeCartier Q)
  intro P
  by_cases e : P = Q
  · exact .inl (e.symm ▸ hQ)
  exact .inr (by simp [Prime.divisor,e,Ne.symm e])

theorem effective_mobile (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hA : 0 ≤ A) (h : Mobile D) : 0 ≤ Index.row hw I H A D := by
  have hsum : A = ∑ Q ∈ A.support, A Q • Q.divisor := by
    simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
      (Finsupp.sum_single A).symm
  rw [row_comm,hsum,map_sum]
  apply Finset.sum_nonneg
  intro P _
  rw [map_smul,smul_eq_mul,row_comm]
  exact mul_nonneg (hA P) (prime_mobile hw hp I hh hc P h)

theorem mobile_positive (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    (hA : Mobile A) (h : Mobile D) : 0 ≤ Index.row hw I H A D := by
  by_cases hn : Nonempty (Prime W)
  · obtain ⟨m,G,t,hm,_,hG,_,ht⟩ := hA hn.some
    have hj : Index.row hw I H D (G-m • A) = 0 := by
      rw [row_comm]
      let Z := G-m • A
      have he : D = ∑ Q ∈ D.support, D Q • Q.divisor := by
        simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
          (Finsupp.sum_single D).symm
      rw [he,map_sum]
      exact Finset.sum_eq_zero fun Q _ => by
        rw [map_smul,row_comm,Orders.row_principal hw hp I hh hc (hw.primeCartier Q) ht,smul_zero]
    rw [map_sub,map_nsmul,nsmul_eq_mul,sub_eq_zero] at hj
    rw [row_comm]
    apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hm)
    rw [← hj,row_comm]
    exact effective_mobile hw hp I hh hc hG h
  have hz : D = 0 := by ext P;exact (hn ⟨P⟩).elim
  rw [hz,map_zero]

/-- Uniform control of the rows for the polarization, canonical class and marks.
The additional test class P is mobile, so its possibly fractional coefficients
do not enter the bound. -/
theorem control_rows (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (hh : AbsAmple H) (hc : Cartier H)
    {P R K Γ : Divisor W} {c r : ℕ} {C : ℝ} (hr : 0 < r)
    (hR : R = K + c • H) (hK : Cartier K)
    (hmain : ∃ z, Principal (P + r • (K+Γ)) z)
    (hgood : ∀ D ∈ ({H,R,P} ∪ Γ.support.image Prime.divisor : Finset (Divisor W)),
      |Index.row hw I H H D| ≤ C ∧ 0 ≤ Index.row hw I H D (R+D))
    (hvol : 1 ≤ Index.row hw I H H H) (hR' : Mobile R) :
    ∀ A ∈ ({H,K} ∪ Γ.support.image Prime.divisor : Finset (Divisor W)),
      RowSmall K Γ r ((1+c:ℝ)*(6*C^2)) (Index.row hw I H A) := by
  let S := fun D => D ∈ ({H,R,P} ∪ Γ.support.image Prime.divisor : Finset (Divisor W))
  let p := Index.row hw I H
  have h₀ : S H := by simp [S]
  have h₁ : S R := by simp [S]
  have h₂ : S P := by simp [S]
  have h₃ (Q) (hQ : Q ∈ Γ.support) : S Q.divisor :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)
  have hg (A B) (ha : S A) (hb : S B) : |p A B| ≤ 6*C^2 :=
    pair_estimate p H R (row_comm hw I H) (Orders.hodge_upper hw hp I hh hc hvol)
      (mobile_positive hw hp I hh hc hR' hR') (hgood _ h₁).1
      A B (hgood _ ha).2 (hgood _ ha).1 (hgood _ hb).2 (hgood _ hb).1
  intro A ha
  have hA : Cartier A ∧ (S A ∨ A = K) := by
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at ha
    rcases ha with (rfl|rfl)|⟨Q,hQ,rfl⟩
    · exact ⟨hc,.inl h₀⟩
    · exact ⟨hK,.inr rfl⟩
    exact ⟨hw.primeCartier Q,.inl (h₃ Q hQ)⟩
  have aux (X) (hX : S X) : |Index.row hw I H A X| ≤ (1+c:ℝ)*(6*C^2) := by
    rw [row_comm]
    exact translate_estimate p H R (row_comm hw I H) h₀ h₁ hg hR hX A hA.2
  refine ⟨fun D hd => row_integer hw hp I hh hc hA.1 hd,fun Q hQ => aux _ (h₃ Q hQ),?_⟩
  obtain ⟨z,hz⟩ := hmain
  have he := Orders.row_principal hw hp I hh hc hA.1 hz
  rw [map_add,map_nsmul,nsmul_eq_mul,add_eq_zero_iff_eq_neg] at he
  have hle := aux _ h₂
  rw [he,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm] at hle
  exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr hle

end BCHM.Bounded.Assembly
end

/-! # The equality case in the Hodge inequality over a nonclosed base

Adapt the Session1 layer argument to a real linear functional computed
on Cartier divisors using the degree of the pulled back line bundle.
The degree normalization on the projective curve follows from the
ample criterion and comparison of the two additive maps.
-/
@[expose] public noncomputable section
open AlgebraicGeometry Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss.Slope
open Brunn
variable {k : Type u} [Field k] {X : Variety k} {r d : ℕ}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ}
  {a b t : ℝ} {C : Divisor X →ₗ[ℝ] ℝ}

def cost (I : (Fin (d+1) → Divisor X) → ℝ) (C : Divisor X →ₗ[ℝ] ℝ) (a b : ℝ)
    (D : Divisor X) (s : ℝ) :=
  diag I D / ((d+1).factorial:ℝ) - s^d * (a * C D + s*b)

lemma cost_scale (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    {D : Divisor X} (hD : RCartier D) (u : ℝ) :
    cost I C a b (u • D) (u*t) = u^(d+1) * cost I C a b D t := by
  unfold cost diag
  rw [hi.smul (fun _ => D) (fun _ => hD) u,map_smul C,smul_eq_mul,mul_pow,pow_succ]
  ring

lemma cost_limit (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    (hE : ∀ i, RCartier (E i)) {x : Fin r → ℝ} (y : ℕ → Fin r → ℕ) (s : ℕ → ℕ)
    (hy : ∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i)))
    (hs : Tendsto (fun m => (s m:ℝ)/m) atTop (𝓝 t)) :
    Tendsto (fun m => cost I C a b (mix E (weights (y m))) (s m) / (m:ℝ)^(d+1))
      atTop (𝓝 (cost I C a b (mix E x) t)) := by
  let z := fun m : ℕ => (m:ℝ)⁻¹ • weights (y m)
  have hz (i) : Tendsto (fun m => z m i) atTop (𝓝 (x i)) := by
    simpa only [z,Pi.smul_apply,weights,smul_eq_mul,div_eq_inv_mul] using hy i
  have hh : Tendsto (fun m => diag I (mix E (z m))) atTop (𝓝 (diag I (mix E x))) := by
    simpa only [diag,mix,zero_add] using Top.sum_tendsto hi realZero E hE x z hz
  have hdeg : Tendsto (fun m => C (mix E (z m))) atTop (𝓝 (C (mix E x))) := by
    have he (w : Fin r → ℝ) : C (mix E w) = ∑ i, w i * C (E i) := by
      simp only [mix,map_sum,map_smul,smul_eq_mul]
    simp_rw [he]
    exact tendsto_finsetSum _ fun i _ => (hz i).mul_const _
  have hc := (hh.div_const ((d+1).factorial:ℝ)).sub ((hs.pow d).mul
    ((hdeg.const_mul a).add (hs.mul_const b)))
  refine hc.congr fun m => ?_
  change cost I C a b (mix E (z m)) ((s m:ℝ)/m) = _
  unfold z
  rw [mix_scale,div_eq_inv_mul,cost_scale hx hi (mix_real hE _),inv_pow,← div_eq_inv_mul]

def IntegralBound (E : Fin r → Divisor X) (c : Fin r → ℕ)
    (I : (Fin (d+1) → Divisor X) → ℝ) (C : Divisor X →ₗ[ℝ] ℝ) (a b : ℝ) : Prop :=
  ∀ (x y : Fin r → ℕ) (s t : ℕ), 0 < s → 0 < t →
    (∀ i, s*c i < x i) → (∀ i, t*c i < y i) →
    4^(d+1) * cost I C a b (mix E (weights x)) s * cost I C a b (mix E (weights y)) t ≤
      cost I C a b (mix E (weights (x+y))) (s+t : ℕ) ^ 2

private lemma approx_weights {x : Fin r → ℝ} {s : ℝ} {c : Fin r → ℕ}
    (hs : 0 < s) (h : ∀ i, s*c i < x i) :
    ∃ (y : ℕ → Fin r → ℕ) (u : ℕ → ℕ),
      (∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i))) ∧
      Tendsto (fun m => (u m:ℝ)/m) atTop (𝓝 s) ∧
      ∀ᶠ m in atTop, 0 < u m ∧ ∀ i, u m*c i < y m i := by
  let y := fun (m : ℕ) i => ⌈x i * m⌉₊
  let u := fun (m : ℕ) => ⌈s * m⌉₊
  have ht {w : ℝ} (hw : 0 ≤ w) : Tendsto (fun m : ℕ => (⌈w*m⌉₊:ℝ)/m) atTop (𝓝 w) :=
    (tendsto_nat_ceil_mul_div_atTop hw).comp tendsto_natCast_atTop_atTop
  have hy (i) := ht (show 0 ≤ x i from le_trans (by positivity) (h i).le)
  have hu := ht hs.le
  refine ⟨y,u,hy,hu,?_⟩
  have hh (i) := (hu.mul_const (c i:ℝ)).eventually_lt (hy i) (h i)
  filter_upwards [eventually_all.mpr hh,hu.eventually (lt_mem_nhds hs),
    eventually_gt_atTop 0] with m hm hu' hm'
  have hpos : (0:ℝ) < m := by positivity
  change 0 < (u m:ℝ) / m at hu'
  refine ⟨by exact_mod_cast (div_pos_iff_of_pos_right hpos).mp hu',fun i => ?_⟩
  have h' : (u m:ℝ) / m * c i < (y m i:ℝ) / m := hm i
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hpos] at h'
  exact_mod_cast h'

theorem IntegralBound.real {c : Fin r → ℕ} (h : IntegralBound E c I C a b)
    (hx : IsNormal X.S) (hi : Degree.LinearSlots I) (hE : ∀ i, RCartier (E i))
    {x y : Fin r → ℝ} {s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : ∀ i, s*c i < x i) (h₂ : ∀ i, t*c i < y i) :
    4^(d+1) * cost I C a b (mix E x) s * cost I C a b (mix E y) t ≤
      cost I C a b (mix E x + mix E y) (s+t) ^ 2 := by
  obtain ⟨X₁,S,hX₁,hS,hS'⟩ := approx_weights hs h₁
  obtain ⟨X₂,T,hX₂,hT,hT'⟩ := approx_weights ht h₂
  have hx' (i) : Tendsto (fun m => ((X₁ m i + X₂ m i : ℕ):ℝ)/m) atTop (𝓝 ((x+y) i)) := by
    simpa only [Pi.add_apply,Nat.cast_add,add_div] using (hX₁ i).add (hX₂ i)
  have hy' : Tendsto (fun m => ((S m + T m : ℕ):ℝ)/m) atTop (𝓝 (s+t)) := by
    simpa only [Nat.cast_add,add_div] using hS.add hT
  rw [← mix_add]
  apply le_of_tendsto_of_tendsto (((cost_limit (C := C) (a := a) (b := b) hx hi hE X₁ S hX₁ hS).const_mul ((4:ℝ)^(d+1))).mul
    (cost_limit (C := C) (a := a) (b := b) hx hi hE X₂ T hX₂ hT)) ((cost_limit (C := C) (a := a) (b := b) hx hi hE (X₁+X₂) (S+T) hx' hy').pow 2)
  filter_upwards [hS',hT'] with m hm hm'
  rw [← mul_div_assoc ((4:ℝ)^(d+1)),div_mul_div_comm,div_pow,sq ((m:ℝ)^(d+1))]
  exact div_le_div_of_nonneg_right (h _ _ _ _ hm.1 hm'.1 hm.2 hm'.2) (by positivity)

end BCHM.Session1.Loss.Slope
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss.Slope
open Brunn
variable {k : Type u} [Field k] {X : Variety k}
  {D H : Divisor X} {r n : ℕ} {E : Fin r → Divisor X}
  {I : (Fin (n+2) → Divisor X) → ℝ} {C : Divisor X →ₗ[ℝ] ℝ}
  {c : Fin r → ℕ} {a b : ℝ} {u v : Fin r → ℝ}

private lemma path_positive (hu : ∀ i, 0 < u i) (v : Fin r → ℝ) (c : Fin r → ℕ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝 0,
      0 < s*(1+t) ∧ ∀ i, (s*(1+t)) * c i < (u + (t*x) • v) i := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s * c i < u i := by
    refine eventually_all.mpr fun i => ?_
    exact (ht.mul_const (c i:ℝ)).eventually (gt_mem_nhds (by simpa using hu i))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs0
  have h := (ht.const_add 1).const_mul s
  rw [add_zero,mul_one] at h
  refine (h.eventually (lt_mem_nhds (show 0 < s from hs0))).and (eventually_all.mpr ?_)
  intro i
  have h' := ((ht.mul_const x).mul_const (v i)).const_add (u i)
  simp only [zero_mul,add_zero] at h'
  exact (h.mul_const (c i:ℝ)).eventually_lt h' (hs i)

theorem IntegralBound.detect_degree (h : IntegralBound E c I C a b) (ha : 0 < a)
    (hx : IsNormal X.S) (hi : Form I) (hE : ∀ i, RCartier (E i))
    (hu : ∀ i, 0 < u i) (he : mix E u = H) (he' : mix E v = D)
    (hp : 0 < diag I H) (ho : diag (fix I D) H = 0)
    (hq : diag (fix (fix I D) D) H = 0) :
    C D = 0 := by
  have hh : RCartier H := he ▸ mix_real hE u
  have hd : RCartier D := he' ▸ mix_real hE v
  obtain ⟨f,hf,hf'⟩ := hi.second hh hd
  rw [hq,mul_zero] at hf
  simp only [ho,mul_zero,add_zero] at hf'
  let N := ((n+2).factorial:ℝ)
  let F := fun y : ℝ => diag I (H+y • D) / N
  have hv : 0 < diag I H / N := div_pos hp (by unfold N; positivity)
  have hF (t : ℝ) : F t = diag I H / N + t^2 * (f t / N) := by
    unfold F
    rw [hf',add_div,mul_div_assoc]
  have hft := hf.div_const N
  rw [zero_div] at hft
  have hcost (t s : ℝ) :
      perturbed (n+1) F (a * C H) (a * C D) b t s =
        cost I C a b (H+t • D) s := by
    unfold perturbed cost F N
    rw [map_add C,map_smul C,smul_eq_mul,mul_add a,mul_left_comm a t]
  apply (mul_eq_zero.mp (detect (a := a * C H) (b := a * C D) (c := b)
    (Nat.succ_pos n) hv hft hF ?_)).resolve_left ha.ne'
  intro x
  filter_upwards [path_positive hu v c x] with s hs
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  filter_upwards [hs,hn.eventually hs] with t ht ht'
  have hmid := h.real hx hi.linear hE ht.1 ht'.1 ht.2 ht'.2
  have hsum : H+(t*x) • D+(H+ (-t*x) • D) = (2:ℝ) • H := by
    rw [neg_mul,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,two_smul]
  rw [mix_add,mix_add,mix_scale,mix_scale,he,he',hsum,
    show s*(1+t)+s*(1+ -t) = 2*s by ring,cost_scale hx hi.linear hh,
    mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_assoc] at hmid
  rw [hcost,hcost,hcost,zero_smul,add_zero]
  exact le_of_mul_le_mul_left hmid (by positivity)

end BCHM.Session1.Loss.Slope
end

@[expose] public noncomputable section
open AlgebraicGeometry Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss.Slope
open Brunn
variable {k R F K : Type u} [Field k] [CommRing R] [Field F] [Field K]
  [Algebra k R] [Algebra k F] [Algebra k K] {r d : ℕ} {X : Variety k}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ} {C : Divisor X →ₗ[ℝ] ℝ}
  {A : Fin r → Submodule k R} {p : R →ₐ[k] K} {f : R →ₐ[k] F}
  {q a b : ℝ} {c : Fin r → ℕ}

/-- Each positive multidegree provides sections, normalized by a local frame. -/
structure Model (p : R →ₐ[k] K) (f : R →ₐ[k] F) (A : Fin r → Submodule k R)
    (E : Fin r → Divisor X) (I : (Fin (d+1) → Divisor X) → ℝ) (C : Divisor X →ₗ[ℝ] ℝ) (q : ℝ) : Prop where
  fg : ∀ i, (A i).FG
  one : ∀ i, 1 ∈ A i
  real : ∀ i, RCartier (E i)
  localizes : ∀ x, (∀ i, 0 < x i) → Clears p (grid A x)
  fraction : ∀ x, (∀ i, 0 < x i) → Degree.Clears ((grid A x).map f.toLinearMap)
  ambient : ∀ x, (∀ i, 0 < x i) → Rate (d+1) (grid A x)
    (diag I (mix E (weights x)) / ((d+1).factorial:ℝ))
  restricted : ∀ x, (∀ i, 0 < x i) → Rate 1 ((grid A x).map p.toLinearMap)
    (q * C (mix E (weights x)))

lemma bound_of_rates (hf : Function.Injective f) (h : ProductBound k F (d+1))
    (p : R →ₐ[k] K) (A : Fin r → Submodule k R)
    (hr : ∀ x s, 0 < s → (∀ i, s*c i < x i) →
      (layer p A c x s).FG ∧ Degree.Clears ((layer p A c x s).map f.toLinearMap) ∧
      Rate (d+1) (layer p A c x s) (cost I C a b (mix E (weights x)) s)) :
    IntegralBound E c I C a b := by
  intro x y s t hs ht hx hy
  obtain ⟨h₁,_,h₁'⟩ := hr x s hs hx
  obtain ⟨h₂,_,h₂'⟩ := hr y t ht hy
  obtain ⟨_,h₃,h₃'⟩ := hr (x+y) (s+t) (by omega) (fun i => by
    rw [Pi.add_apply,add_mul]; exact Nat.add_lt_add (hx i) (hy i))
  rw [← layer_mul p A hx hy] at h₃ h₃'
  rw [Submodule.map_mul] at h₃
  refine h.limit (h₁.map _) (h₂.map _) h₃ ((rate_map f hf _).mpr h₁')
    ((rate_map f hf _).mpr h₂') ?_
  rw [← Submodule.map_mul]
  exact (rate_map f hf _).mpr h₃'

variable [IsLocalRing R] [IsNoetherianRing R]

theorem Model.bound (hm : Model p f A E I C q)
    (hx : IsNormal X.S) (hf : Function.Injective f) (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hd : ringKrullDim R = d) (hd' : 0 < d) (hq : 0 < q) (h : ProductBound k F (d+1)) :
    ∃ (c : Fin r → ℕ) (a b : ℝ), 0 < a ∧ IntegralBound E c I C a b := by
  have hne : ringKrullDim R ≠ 0 := hd ▸ (by positivity : (d : WithBot ℕ∞) ≠ 0)
  obtain ⟨c,hc,hc',hV,hk⟩ := pick f hf hne p hr A hm.fg hm.one
    (hm.localizes _ (fun _ => Nat.zero_lt_one)) (hm.fraction _ (fun _ => Nat.zero_lt_one))
  let W := grid A c
  let V := vanish p W
  have hV' : V.map f.toLinearMap ≠ ⊥ := by
    intro hz
    have hz' := Submodule.map_injective_of_injective (f := f.toLinearMap) hf
      (hz.trans (Submodule.map_bot _).symm)
    apply max_ne_bot hne
    rw [← hc']
    exact Submodule.span_eq_bot.mpr (fun z hz => (Submodule.mem_bot k).mp
      (hz' ▸ (show z ∈ V from hz)))
  have hw := grid_fg hm.fg c
  have hv : V ≤ W := inf_le_left
  obtain ⟨b,hb⟩ := rate_subspace f hf hw hv (hm.ambient c hc)
  obtain ⟨u,hu,hu'⟩ := colength_growth R hd
  let G := mix E (weights c)
  let w := diag I G / ((d+1).factorial:ℝ)
  refine ⟨c,u*q,w-b-u*q*C G,mul_pos hu hq,bound_of_rates hf h p A ?_⟩
  intro x s hs hxs
  let y := fun i => x i - s*c i
  have hy : ∀ i, 0 < y i := fun i => Nat.sub_pos_of_lt (hxs i)
  have he : x = y + (fun i => s*c i) :=
    funext fun i => (Nat.sub_add_cancel (hxs i).le).symm
  have hW : grid A x = grid A y * W^s := by
    rw [he,grid_add,grid_scale]
  have hG : mix E (weights x) = mix E (weights y) + (s:ℝ) • G := by
    rw [he,weights_add,mix_add,show weights (fun i => s*c i) = (s:ℝ) • weights c by
      ext i; simp [weights],mix_scale]
  refine ⟨(grid_fg hm.fg y).mul ((finite_of_le hw hv).pow s),?_,?_⟩
  · unfold layer
    rw [Submodule.map_mul,Submodule.map_pow]
    exact clears_product ((grid A y).map f.toLinearMap) (V.map f.toLinearMap) ⟨1,grid_one hm.one y,map_one f⟩ hV hV' hs
  have ht := hm.ambient x (fun i => (Nat.zero_le _).trans_lt (hxs i))
  rw [hW] at ht
  have hk' : ∀ᶠ j : ℕ in atTop, vanish p (grid A y ^ j) * W ≤ grid A y ^ j * V := by
    filter_upwards with j
    rw [← grid_scale]
    exact hk _
  have hl := volume_loss f hf p (grid_fg hm.fg y) (grid_one hm.one y)
    (hm.localizes y hy) hw hv (grid_one hm.one c) hc' hr hk' (hm.fraction c hc) hV
    (hm.restricted y hy) hu' (hm.ambient c hc) hb hs ht
  unfold cost
  rw [show C (mix E (weights x)) = C (mix E (weights y)) + s*C G by
    rw [hG,map_add C,map_smul C,smul_eq_mul]]
  convert hl using 1
  · rfl
  unfold w G
  rw [pow_succ]
  ring

end BCHM.Session1.Loss.Slope
end

/-! # Degree of the pullback to an arbitrary proper normal curve -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open Stacks.Picard
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss.Slope
open Degree Brunn Kleiman
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X : Variety k} {π : X.S ⟶ (Kleiman.base k).S}
  {H D : Divisor X} {C : Curve X} {n : ℕ}

def pull_degree (hx : IsNormal X.S) (C : Curve X) : integral X →+ ℤ :=
  (deg C).comp ((schemePullbackClassHom C.f).comp (pic hx))

theorem extend_degree (hr : Graphs.Regular X) (f : integral X →+ ℤ) :
    ∃ L : Divisor X →ₗ[ℝ] ℝ, ∀ D : integral X, L D.val = f D := by
  let e : Prime X → integral X := fun i => ⟨i.divisor,hr.primeCartier i⟩
  let L := Finsupp.linearCombination ℝ (fun i => (f (e i) : ℝ))
  have he (i) : L (e i).val = f (e i) := by
    change L (Finsupp.single i 1) = _
    simp [L]
  refine ⟨L,fun D => ?_⟩
  have hD : Cartier D.val := D.property
  have hi (P : Prime X) : ∃ n : ℤ, D.val P = n := by
    obtain ⟨_,_,h,_,hh⟩ := hD P.val
    exact ⟨_,hh P h⟩
  choose a ha using hi
  have hd : D = ∑ i ∈ D.val.support, a i • e i := by
    apply Subtype.ext
    change D.val = (integral X).subtype _
    rw [map_sum]
    have heq : D.val = ∑ i ∈ D.val.support, D.val i • i.divisor := by
      simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
        (Finsupp.sum_single D.val).symm
    exact heq.trans (Finset.sum_congr rfl fun i _ => by
      rw [ha i,Int.cast_smul_eq_zsmul,map_zsmul]; rfl)
  change L ((integral X).subtype D) = _
  rw [hd,map_sum,map_sum,map_sum,Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [map_zsmul,zsmul_eq_mul,AddSubgroup.subtype_apply,he,Int.cast_mul,Int.cast_id]

theorem curve_form (C : Curve X) :
    ∃ (J : (Fin 1 → Divisor C.T) → ℝ) (q : ℝ), Normalized (toBase C.T) J ∧ 0 < q ∧
      ∀ D : integral C.T, J (fun _ => D.val) = q * deg C (pic C.normal D) := by
  have hu : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hρ := projective C.proper
  have hdim : topologicalKrullDim C.T.S = (1:ℕ) := by simpa using C.dim
  obtain ⟨J,hs,hl,hg⟩ := intersection_data C.normal C.proper hu hρ hdim
  have hn : Normalized (toBase C.T) J := by
    refine ⟨fun A i D G c _ _ _ => hl i A D G c,hs,fun D hd => ?_⟩
    exact tendsto_nhds_unique (hg D hd) (by simpa only [mul_div_assoc] using
      ((volume_spec C.normal hu hρ hdim hd).2.const_mul ((1:ℕ).factorial : ℝ)))
  let g := fun D => J (fun _ => D)
  have lin (D H : Divisor C.T) (t : ℝ) : g (D+t • H) = g D + t*g H := by
    have he (D : Divisor C.T) : Function.update (fun _ : Fin 1 => H) 0 D = fun _ => D := by
      ext i
      rw [Subsingleton.elim i 0,Function.update_self]
    simpa only [he] using hl 0 (fun _ => H) D H t
  let v : integral C.T →+ ℝ := {
    toFun := fun D => g D.val
    map_add' := fun D E => by simpa using lin D.val E.val 1
    map_zero' := by simpa using lin 0 0 1 }
  obtain ⟨H,hh,_⟩ := effectiveAmple C.normal hρ
  have hv (D : integral C.T) (hd : 0 < deg C (pic C.normal D)) : 0 < v D := by
    have h : IntegralAmple (toBase C.T) D.val := ⟨D.property,ampleOfCartier ((ample_iff C D).mpr hd)⟩
    change 0 < J (fun _ => D.val)
    rw [hn.diagonal D.val h]
    exact mul_pos (by positivity) (volume_spec C.normal hu hρ hdim h).1
  obtain ⟨c,hc,he⟩ := proportional ((deg C).comp (pic C.normal)) v hv
    ⟨H,hh.1⟩ ((ample_iff C ⟨H,hh.1⟩).mp hh)
  exact ⟨J,c,hn,hc,he⟩

theorem restricted_rates (hx : IsNormal X.S) (L : Divisor X →ₗ[ℝ] ℝ)
    (hL : ∀ D : integral X, L D.val = pull_degree hx C D)
    (ht : Algebra.trdeg k (X.S.residueField (imagePoint C)) = 1)
    (hf : letI := (residual C).toAlgebra
          Module.Finite (X.S.residueField (imagePoint C)) C.T.F) :
    ∃ q : ℝ, 0 < q ∧ ∀ H A, Framed π (imagePoint C) H A →
      Rate 1 (A.map (reduce X (imagePoint C)).toLinearMap) (q * L H) := by
  letI := (residual C).toAlgebra
  letI := residual_tower C
  letI : Module.Finite (X.S.residueField (imagePoint C)) C.T.F := hf
  have hu : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨J,u,hj,hu',he⟩ := curve_form C
  let d := finrank (X.S.residueField (imagePoint C)) C.T.F
  have hd : (0:ℝ) < d := by exact_mod_cast (finrank_pos : 0 < d)
  refine ⟨u/d,div_pos hu' hd,fun H A ha => ?_⟩
  let B : integral X := ⟨H,ha.ample.1⟩
  obtain ⟨G,hG⟩ := represented C.normal (schemePullbackClass C.f (pic hx B))
  obtain ⟨c,hc,hc'⟩ := ha.restrict hx (of_pull hx C.normal C.f B G hG.symm)
  obtain ⟨v,hv⟩ := curve_rate (ha.fg.map (reduce X (imagePoint C)).toLinearMap) ht.le
  have hh := curve_slope C.normal C.proper hu (projective C.proper) C.dim hj (ha.fg.map _)
    ha.clears_residue hv hc hc'
  rw [he G,hG] at hh
  change Rate 1 _ (u/d * L B.val)
  rw [hL,div_mul_eq_mul_div]
  change Rate 1 (A.map (reduce X (imagePoint C)).toLinearMap) (u * (deg C (schemePullbackClass C.f (pic hx B)) : ℝ) / d)
  rw [hh,mul_div_cancel_left₀ _ hd.ne']
  exact hv

theorem strict_index (hr : Graphs.Regular X) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (C : Curve X) (dx : topologicalKrullDim X.S = ↑(n+2 : ℕ)) (h : ProductBound k X.F (n+2))
    {I : (Fin (n+2) → Divisor X) → ℝ} (hi : Normalized (toBase X) I)
    (hh : IntegralAmple (toBase X) H) (D : integral X)
    (ho : diag (fix I D.val) H = 0) (hq : diag (fix (fix I D.val) D.val) H = 0) :
    deg C (schemePullbackClass C.f (pic hx D)) = 0 := by
  have hu : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hπ := projective hp
  obtain ⟨L,hL⟩ := extend_degree hr (pull_degree hx C)
  let y := imagePoint C
  obtain ⟨ht,hf,hdim⟩ := local_dim (d := n+1) dx C
  obtain ⟨q,hq',hr⟩ := restricted_rates (π := toBase X) hx L hL ht hf
  obtain ⟨r,E,u,v,he,hu',hU,hV⟩ := ample_direction hx hu hh (realCartier D.property)
    (fun H => ∃ A, Framed (toBase X) y H A) (fun _ => framed_multiple hx hu hπ y)
  choose A hA using he
  have hm : Model (reduce X y) (incl X y) A E I L q :=
    ⟨fun i => (hA i).fg,fun i => (hA i).one,fun i => realCartier (hA i).ample.1,
      fun z hz => (framed_grid hA z hz).localizes,
      fun z hz => (framed_grid hA z hz).fraction,
      fun z hz => (framed_grid hA z hz).ambient hx hp hu hπ dx hi,
      fun z hz => hr _ _ (framed_grid hA z hz)⟩
  obtain ⟨c,a,b,ha,hb⟩ := hm.bound hx (FaithfulSMul.algebraMap_injective _ X.S.functionField)
    (fun z hz => (IsLocalRing.residue_eq_zero_iff z).mpr hz) hdim (Nat.succ_pos _) hq' h
  apply Int.cast_eq_zero (α := ℝ) |>.mp
  change (pull_degree hx C D : ℝ) = 0
  rw [← hL D]
  refine hb.detect_degree ha hx ⟨hi.linear,hi.symmetric⟩ hm.real hu' hU hV ?_ ho hq
  unfold diag
  rw [hi.diagonal _ hh]
  exact mul_pos (by positivity) (volume_spec hx hu hπ dx hh).1

end BCHM.Session1.Loss.Slope
end

/-! The test divisors for rounding are the polarization, the canonical
divisor and the prime components of the discrepancy divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Assembly
open Index Session1 Session1.Kleiman
variable {k : Type u} [Field k] {W : Variety k} {n a l : ℕ}
    {H D M Γ γ : Divisor W} {s : Fin a → W.F}

private theorem embedded_ample (he : Embedding H s) :
    AmpleCartier (toBase W) H := by
  have : Subsingleton (base k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine ⟨he.1,?_⟩
  intro V x hx
  obtain ⟨i,hi⟩ := he.2.2.1 x
  obtain ⟨A,_,ha,hgen,_⟩ := he.2.2.2 i
  have hv (y : W.S) : toBase W y ∈ V.val := by
    rwa [Subsingleton.elim (toBase W y) (toBase W x)]
  refine ⟨1,s i,A,one_pos,?_,(hgen x).mpr hi,ha,fun y => ?_⟩
  · exact ((he.2.1 i).2 : IsSection H ⊤ 1 _).imp_right fun h P _ => h P trivial
  · exact (hgen y).trans ⟨fun h => ⟨hv y,h⟩,fun h => h.2⟩

private theorem normalized (hw : IsNormal W.S) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W n) : Degree.Normalized (toBase W) I.value := by
  have hu : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  refine ⟨I.linear,I.symmetric,fun D hd => ?_⟩
  have ht := I.normalized D hd.1 ⟨_,_,hu,projective hp,hd.2⟩
  have he (m : ℕ) : hZero (m • D) = Module.finrank k (Session1.sections D m) := by
    rw [← section_scale]
    rfl
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht (by simpa only [mul_div_assoc] using
    ((volume_spec hw hu (projective hp) I.dimension hd).2.const_mul (n.factorial : ℝ)))

private theorem direct_absolute (hp : IsHProjective W.toSpec)
    (hD : AmpleCartier (toBase W) D) : AbsoluteAmple D :=
  ⟨base k,toBase W,inferInstanceAs (IsIso (𝟙 _)),projective hp,ampleOfCartier hD⟩

private theorem linear_zero (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W 1) (he : Embedding H s) (hD : Cartier D)
    (hz : slice hw I H D = 0) : PreservesAmple D := by
  have hu : IsIso (base k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hdim : topologicalKrullDim W.S = 1 := by simpa using I.dimension
  have hn : Nontrivial W.S := by
    by_contra h
    have hsub : Subsingleton W.S := not_nontrivial_iff_subsingleton.mp h
    have h0 : topologicalKrullDim W.S = 0 := topologicalKrullDim_eq_zero_of_subsingleton
    exact zero_ne_one (h0.symm.trans hdim)
  let C : Curve W := ⟨W,hw.normal,hdim,hp,𝟙 _,Category.id_comp _,exists_pair_ne _⟩
  let v : integral W →+ ℝ := (slice hw I H).toAddMonoidHom.comp (integral W).subtype
  let u : integral W →+ ℤ := (deg C).comp (pic hw.normal)
  have hv (E : integral W) (h : 0 < u E) : 0 < v E := by
    have hE : IntegralAmple (toBase W) E.val :=
      ⟨E.property,ampleOfCartier ((ample_iff C E).mpr h)⟩
    have hc : Fin.cons E.val (fun _ : Fin 0 => H) = fun _ => E.val := by
      funext i
      refine Fin.cases (by simp) (fun j => Fin.elim0 j) i
    change 0 < I.value (Fin.cons E.val (fun _ => H))
    rw [hc,(normalized hw.normal hp I).diagonal _ hE]
    exact mul_pos (by positivity) (volume_spec hw.normal hu (projective hp) I.dimension hE).1
  obtain ⟨c,hc,hv'⟩ := proportional u v hv ⟨H,he.1⟩ ((ample_iff C _).mp (embedded_ample he))
  refine ⟨hD,fun J hj i => ?_⟩
  obtain ⟨_,_,hJ,_⟩ := hj
  let B : integral W := ⟨J,hJ.1⟩
  let E : integral W := ⟨D,hD⟩
  have hz' : u E = 0 := by
    change v E = 0 at hz
    rw [hv',mul_eq_zero] at hz
    exact Int.cast_eq_zero.mp (hz.resolve_left hc.ne')
  apply direct_absolute hp
  apply (ample_iff C (B + i • E)).mpr
  change 0 < u (B + i • E)
  rw [map_add,map_nsmul,hz',smul_zero,add_zero]
  exact (ample_iff C B).mp (embedded_ample hJ)

private theorem square_zero [Infinite k]
    (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (he : Embedding H s) (hD : Cartier D)
    (hz : Index.row hw I H H D = 0) (hq : Index.row hw I H D D = 0) :
    PreservesAmple D := by
  have hf : ((n+2).factorial:ℝ) ≠ 0 := by positivity
  rw [row_slice,mul_eq_zero] at hz
  change ((n+2).factorial:ℝ) * I.pair H D D = 0 at hq
  let E : integral W := ⟨D,hD⟩
  have hh : IntegralAmple (toBase W) H := ⟨he.1,ampleOfCartier (embedded_ample he)⟩
  have hd (C : Curve W) := Session1.Loss.Slope.strict_index hw hw.normal hp C I.dimension
    (Orders.product_bound hw I.dimension) (normalized hw.normal hp I) hh E
    (hz.resolve_left hf) ((mul_eq_zero.mp hq).resolve_left hf)
  refine ⟨hD,fun J hj i => ?_⟩
  obtain ⟨_,_,hJ,_⟩ := hj
  apply direct_absolute hp
  have hi := Generation.cartier_nat hD i
  have hz' (C : Curve W) (_ : AlgebraicGeometry.IsFinite C.f) :
      deg C (Stacks.Picard.schemePullbackClass C.f (pic hw.normal ⟨i • D,hi⟩)) = 0 := by
    change deg C (Stacks.Picard.schemePullbackClassHom C.f (pic hw.normal (i • E))) = 0
    rw [map_nsmul,map_nsmul,map_nsmul]
    change i • deg C (Stacks.Picard.schemePullbackClass C.f (pic hw.normal E)) = 0
    rw [hd C,smul_zero]
  exact Kleiman.ample_add_of_zero hw.normal hp (embedded_ample hJ) hi hz'

private theorem round_square [Infinite k]
    (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (he : Embedding H s)
    (hM : Cartier M) (hg : IntegralDiv (l • γ)) (hl : 0 < l)
    {ε : ℝ} (hd : ∀ Q, |(l • (γ-Γ)) Q| ≤ if Q ∈ Γ.support then ε else 0)
    (hz : ∀ A ∈ ({H,M} ∪ Γ.support.image Prime.divisor : Finset (Divisor W)),
      Index.row hw I H A (l • (M+γ)) = 0) : PreservesAmple (l • (M+γ)) := by
  have hc : Cartier (l • (M+γ)) := by
    rw [smul_add]
    exact cartier_add (Generation.cartier_nat hM l) (hw.integralCartier _ hg)
  refine square_zero hw hp I he hc (hz H (by simp)) ?_
  have hsub : γ.support ⊆ Γ.support := by
    intro Q hQ
    by_contra h
    have hh := hd Q
    rw [if_neg h,abs_nonpos_iff,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp h,sub_zero] at hh
    exact (Finsupp.mem_support_iff.mp hQ)
      ((mul_eq_zero.mp hh).resolve_left (Nat.cast_pos.mpr hl).ne')
  let A := l • (M+γ)
  have hγ : Index.row hw I H A γ = 0 := by
    have hsum : γ = ∑ Q ∈ γ.support, γ Q • Q.divisor := by
      simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one] using
        (Finsupp.sum_single γ).symm
    rw [hsum,map_sum]
    exact Finset.sum_eq_zero fun Q hQ => by
      rw [map_smul,row_comm,hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hsub hQ))),
        smul_zero]
  change Index.row hw I H A (l • (M+γ)) = 0
  rw [map_nsmul,map_add,hγ,add_zero,row_comm,hz M (by simp),smul_zero]

end BCHM.Bounded.Assembly
end

/-! To use the same pigeonhole argument in all dimensions we give the
linear degree row in dimension one its own bound. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open Index Session1
variable {k : Type u} [Field k] {W : Variety k} {n a l p r : ℕ}
    {H M Γ γ P : Divisor W} {s : Fin a → W.F} {C : ℝ}
attribute [local instance] Variety.scalars

theorem mobile_member {k : Type u} [Field k] {X : Variety k}
    {L : Type u} [Field L] [Infinite L] [Algebra L X.F] {W : Variety L}
    {τ : X.F ≃ₐ[L] W.F} {U P : Divisor W} {K : Divisor X}
    {d : ℕ} {ε : ℝ} (h : Fano K d ε) (hw : Graphs.Regular W)
    (hu : ∀ Q, Displays τ K Q (U Q)) {z : W.F} (hz : Principal (P + r • U) z) :
    Mobile P := by
  intro Q
  obtain ⟨m,hm,hf⟩ := free_Fano h
  have hf' := hf.nsmul r
  rw [← mul_smul,mul_comm r] at hf'
  have hk := h.2.2.2.2.1
  obtain ⟨hi,y,hy,hy',he⟩ := attain h.1 hk hw.normal hu hf' {Q}
  obtain ⟨Y,hY,_⟩ := principalExists y hy'
  let G := Y - (m*r) • U
  have heq (T : Prime W) : G T = (ord T y : ℝ) - ((m*r:ℕ):ℝ) * U T := by
    unfold G
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,hY.2]
  have hint : IntegralDiv G := by
    intro T
    obtain ⟨b,hb⟩ := hi T
    exact ⟨ord T y-b,by rw [heq,hb,Int.cast_sub]⟩
  refine ⟨m,G,y/z^m,hm,hw.integralCartier G hint,?_,?_,div_ne_zero hy' (pow_ne_zero m hz.1),?_⟩
  · intro T
    rw [Finsupp.zero_apply,heq]
    exact sub_nonneg.mpr (section_bound h.1 hk hw.normal hu _ y hy hy' _)
  · rw [heq,he Q (by simp),sub_self]
  intro T
  have hp := hz.2 T
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at hp
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,heq,Nat.cast_mul]
  unfold ord at *
  rw [Scheme.ord_div _ hy' (pow_ne_zero m hz.1),Scheme.ord_pow,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hp]
  ring

theorem nonneg_slice (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+1)) (he : Embedding H s)
    {P : Divisor W} (hP : 0 ≤ P) : 0 ≤ slice hw I H P := by
  obtain ⟨g,hg,hg'⟩ := Cost.monotone_degree hw.normal hp hw I H (complete_embedding he)
  have h0 := hg hP
  rw [map_zero,hg'] at h0
  exact h0

theorem linear_row (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W 1) (he : Embedding H s)
    (hr : 0 < r) (hP : 0 ≤ P) (hc : mixedDeg I H P ≤ C)
    (hz : ∃ z, Principal (P + r • (M+Γ)) z)
    (hQ : ∀ Q ∈ Γ.support, mixedDeg I H Q.divisor ≤ C) :
    RowSmall M Γ r C (slice hw I H) := by
  refine ⟨fun D hD => ?_,fun Q hq => ?_,?_⟩
  · obtain ⟨Z,π,hu,hπ,ha⟩ := GrowthBound.ample hp he
    have hh : IntegralAmple π H := ⟨he.1,ha⟩
    refine integer_of_twist hw hu hh _ (fun E hE => ?_) (hw.integralCartier _ hD)
    have heq : Fin.cons E (fun _ : Fin 0 => H) = fun _ => E := by
      funext i
      refine Fin.cases (by simp) (fun j => Fin.elim0 j) i
    change ∃ z : ℤ, I.value (Fin.cons E (fun _ => H)) = z
    rw [heq]
    exact diagonal_integer hw.normal hp I ⟨Z,π,hu,hπ,hE.2⟩ hE.1
  · have h : 0 ≤ Q.divisor := by
      intro T
      simp [Prime.divisor,Finsupp.single_apply]; split <;> simp
    rw [abs_of_nonneg (nonneg_slice hw hp I he h)]
    exact hQ Q hq
  obtain ⟨z,hz⟩ := hz
  have h0 : slice hw I H (P + r • (M+Γ)) = 0 :=
    degree_principal hw.normal hp hw I he hz
  rw [map_add,map_nsmul,nsmul_eq_mul,add_eq_zero_iff_eq_neg] at h0
  have h₀ : |slice hw I H P| ≤ C := by
    rw [abs_of_nonneg (nonneg_slice hw hp I he hP)]
    exact hc
  rw [h0,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm] at h₀
  exact (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr h₀

def rowCost (C : ℝ) : ℕ → ℝ
  | 0 => C
  | n+1 => (1+((n+3:ℕ):ℝ)) *
      (6 * (((n+2).factorial:ℝ)*(C + ((n+3:ℕ):ℝ)*C))^2)

theorem rowCost_pos (hc : 0 < C) (n : ℕ) : 0 < rowCost C n := by
  cases n <;> rw [rowCost] <;> positivity

set_option maxHeartbeats 1200000 in
theorem test_rows [CharP k p] (h : p.Prime)
    (hw : Graphs.Regular W) (hp : IsHProjective W.toSpec)
    (I : IntersectionForm W (n+2)) (he : Embedding H s)
    (hM : Cartier M) (htr : ∀ e : ℕ, 0 < e → ∃ T, PerfectTrace M (p^e) T)
    (hr : 0 < r) (hP : Mobile P) (hc : 0 < C)
    (h₀ : mixedDeg I H H ≤ C) (h₁ : mixedDeg I H M ≤ C) (h₂ : mixedDeg I H P ≤ C)
    (hz : ∃ z, Principal (P + r • (M+Γ)) z)
    (hQ : ∀ Q ∈ Γ.support, mixedDeg I H Q.divisor ≤ C) :
    ∀ A ∈ ({H,M} ∪ Γ.support.image Prime.divisor : Finset (Divisor W)),
      RowSmall M Γ r (rowCost C (n+1)) (Index.row hw I H A) := by
  let R := M + (n+3) • H
  have hh := GrowthBound.ample hp he
  have hH : Generation.Free H := fun x => by
    obtain ⟨i,hi⟩ := he.2.2.1 x
    exact ⟨s i,(he.2.1 i).2,hi⟩
  have hR : Generation.Free R := fun x => by
    simpa only [add_zero] using
      (adjoint_generated (x := x) (B := 0) h hw hp I he hM htr (.inl rfl))
  have hRc : Cartier R := cartier_add hM (Generation.cartier_nat he.1 _)
  have hh' := mobile_of_free he.1 hH
  have hr' := mobile_of_free hRc hR
  have hvol : 1 ≤ Index.row hw I H H H := by
    rw [row_slice]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n+2))
      (GrowthBound.mixedDegree hw.normal hp hw I (complete_embedding he) (complete_embedding he))
  refine control_rows hw hp I hh he.1 (P := P) (R := R) hr rfl hM hz ?_ hvol hr'
  intro D hd
  have hle : C ≤ C + ((n+3:ℕ):ℝ)*C := le_add_of_nonneg_right (by positivity)
  have upper (E : Divisor W) (hpos : 0 ≤ Index.row hw I H H E)
      (hE : slice hw I H E ≤ C + ((n+3:ℕ):ℝ)*C) :
      |Index.row hw I H H E| ≤ ((n+2).factorial:ℝ)*(C+((n+3:ℕ):ℝ)*C) := by
    rw [abs_of_nonneg hpos,row_slice]
    exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have mob (E : Divisor W) (hm : Mobile E)
      (hE : slice hw I H E ≤ C + ((n+3:ℕ):ℝ)*C) :=
    And.intro (upper E (mobile_positive hw hp I hh he.1 hh' hm) hE)
      (show 0 ≤ Index.row hw I H E (R+E) by
        rw [map_add]
        exact add_nonneg (mobile_positive hw hp I hh he.1 hm hr')
          (mobile_positive hw hp I hh he.1 hm hm))
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image] at hd
  rcases hd with (rfl|rfl|rfl)|⟨Q,hq,rfl⟩
  · exact mob _ hh' (h₀.trans hle)
  · refine mob R hr' ?_
    unfold R
    rw [map_add,map_nsmul,nsmul_eq_mul]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
  · exact mob _ hP (h₂.trans hle)
  refine ⟨upper _ ?_ ((hQ Q hq).trans hle),?_⟩
  · rw [row_comm]
    exact prime_mobile hw hp I hh he.1 Q hh'
  apply Orders.adjoint_prime hw hp I hh he.1 (cartier_add hRc (hw.primeCartier Q))
  rw [show R + Q.divisor = M + Q.divisor + (n+3) • H from add_right_comm _ _ _]
  exact adjoint_generated h hw hp I he hM htr (.inr ⟨Q,rfl,rfl⟩)

end BCHM.Bounded.Assembly
end

/-! The degree bound supplies a single denominator for a rounded
adjoint which preserves ampleness after every integral twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open Index Session1

theorem uniform_round (p n N : ℕ) (h : p.Prime) (C ε : ℝ) (hc : 0 < C) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] [Infinite k] [CharP k p] (W : Variety k)
      (I : IntersectionForm W (n+1)) (a r : ℕ) (H M Γ P : Divisor W) (s : Fin a → W.F),
      Graphs.Regular W → IsHProjective W.toSpec → Embedding H s → Cartier M →
      (∀ e : ℕ, 0 < e → ∃ T, PerfectTrace M (p^e) T) →
      B < r → 0 ≤ P → Mobile P → mixedDeg I H H ≤ C → mixedDeg I H M ≤ C →
      mixedDeg I H P ≤ C → (∃ z, Principal (P + r • (M+Γ)) z) →
      Γ.support.card ≤ N → (∀ Q ∈ Γ.support, mixedDeg I H Q.divisor ≤ C) →
      ∃ (l : ℕ) (γ : Divisor W), 0 < l ∧ l ≤ B ∧
        (∀ Q, |(l • (γ-Γ)) Q| ≤ if Q ∈ Γ.support then ε else 0) ∧
        PreservesAmple (l • (M+γ)) := by
  obtain ⟨B,hB⟩ := round_rows.{u} N (rowCost C n) ε (rowCost_pos hc n) hε
  refine ⟨B,fun k _ _ _ W I a r H M Γ P s hw hp he hm ht hr hP hm' h₀ h₁ h₂ hz hΓ hQ => ?_⟩
  obtain ⟨l,γ,hl,hl',hg,hd,hh⟩ :=
    hB k W M Γ r (Cost.integral_cartier hm) hΓ hr
  refine ⟨l,γ,hl,hl',hd,?_⟩
  have hr' : 0 < r := (Nat.zero_le B).trans_lt hr
  cases n with
  | zero =>
    apply linear_zero hw hp I he
    · rw [smul_add]
      exact cartier_add (Generation.cartier_nat hm l) (hw.integralCartier _ hg)
    exact hh _ (linear_row hw hp I he hr' hP h₂ hz hQ)
  | succ n =>
    refine round_square hw hp I he hm hg hl hd (fun A hA => hh _ ?_)
    exact test_rows h hw hp I he hm ht hr' hm' hc h₀ h₁ h₂ hz hQ A hA

end BCHM.Bounded.Assembly
end

/-! # A regular model of a graded series -/
@[expose] public noncomputable section
open scoped Classical Pointwise Topology
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant
attribute [local instance] Variety.scalars
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    {f D n p r : ℕ} {s : Fin n → E}

lemma generators_power (S : Series F E) {c : ℕ} (hs : ∀ i, s i ∈ S.V c) (a : ℕ) :
    span F (Set.range s ^ a) ≤ S.V (a*c) := by
  apply span_le.mpr
  induction a with
  | zero =>
    rw [pow_zero,zero_mul]
    change ({1} : Set E) ⊆ _
    apply Set.singleton_subset_iff.mpr
    exact S.one
  | succ a ih =>
    rw [pow_succ,Nat.succ_mul]
    rintro _ ⟨x,hx,_,⟨i,rfl⟩,rfl⟩
    exact S.mul _ _ _ (ih hx) _ (hs i)

lemma generators_mul (S : Series F E) (hs : ∀ i, s i ∈ S.V 1) (a : ℕ) :
    span F (Set.range s ^ a) ≤ S.V a := by
  simpa using generators_power S hs a

lemma degree_coordinates (S : Series F E) (hs : ∀ i, s i ∈ S.V 1)
    (hd : Algebra.trdeg F E = f) (hb : GradedBound S.V f D)
    (X : Variety F) (e : E ≃ₐ[F] X.F) (H : Divisor X) (he : Embedding H (e ∘ s)) :
    EmbeddedDegree H (e ∘ s) D := by
  have hx : topologicalKrullDim X.S = f := by
    rw [X.genericDimension.2,← e.trdeg_eq,hd]
    simp
  obtain ⟨v,hv⟩ := Moving.exist_degree hx (Set.range (e ∘ s))
    (Module.Finite.span_of_finite _ (Set.finite_range _))
  refine ⟨he,f,v,hx,hv,?_⟩
  obtain ⟨l,w,g,hl,hw,hg,h⟩ := hb
  apply le_trans _ hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (l:ℝ)^f)
  apply le_of_tendsto_of_tendsto' (Loss.growth_scale hv l hl) hg
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  dsimp only
  rw [Loss.products_pow,Set.range_comp,← Set.image_pow]
  change finrank F (span F (e.toLinearEquiv.toLinearMap '' (Set.range s ^ (j*l)))) ≤ g j
  rw [← Submodule.map_span,e.toLinearEquiv.finrank_map_eq]
  have hm := (h j).1
  exact (Submodule.finrank_mono (generators_mul S hs (j*l))).trans (h j).2

def imageSize (f D : ℕ) := f + 2^f * D + 1 + D

theorem coordinate_model (S : Series F E)
    (hd : Algebra.trdeg F E = f) (hb : GradedBound S.V f D) :
    ∃ (X : Variety F) (e : E ≃ₐ[F] X.F) (H : Divisor X) (n : ℕ) (s : Fin n → E),
      IsHProjective X.toSpec ∧ n ≤ imageSize f D ∧ EmbeddedDegree H (e ∘ s) (imageSize f D) ∧
      ∀ i, s i ∈ S.V 1 := by
  obtain ⟨n,s,hn,hsize,hz,hs,hg⟩ := coordinates_of_bound S hd hb
  obtain ⟨X,e,H,hp,he⟩ := Index.projective_model F s hz hg hn
  exact ⟨X,e,H,n,s,hp,hsize.trans (Nat.le_add_right _ _),
    Resolve.degree_le (degree_coordinates S hs hd hb X e H he) (Nat.le_add_left _ _),hs⟩

/-- The coordinates of the model are actual elements of the prescribed
graded piece. This avoids treating sections of the normalization as
sections downstairs. -/
structure RegularImage (S : Series F E) (B : ℕ) where
  X : Variety F
  e : E ≃ₐ[F] X.F
  H : Divisor X
  n : ℕ
  c : ℕ
  s : Fin n → X.F
  projective : IsHProjective X.toSpec
  regular : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)
  embedded : EmbeddedDegree H s B
  card : n ≤ B
  power : 0 < c ∧ c ≤ B
  sections : ∀ j, e.symm (s j) ∈ S.V c

lemma uniform_rank (p d N : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] [CharP k p] (r : ℕ), r ≤ d → pRankBound k p r →
      ∀ (n l : ℕ) (_ : n ≤ N) (_ : l ≤ N) (D : Resolve.Input k n l N), Resolve.Good D B := by
  choose f hf using fun i : Fin (d+1) => Resolve.uniform.{u} p i.val N hp
  refine ⟨Finset.univ.sup f,fun k _ _ r hr hb n l hn hl D => ?_⟩
  let i : Fin (d+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  exact Resolve.Good.increase D (hf i k hb n l hn hl D) (Finset.le_sup (f := f) (Finset.mem_univ i))

theorem regular_image (p d f D : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [CharP F p],
      ∀ r : ℕ, r ≤ d → pRankBound F p r → ∀ S : Series F E, Algebra.trdeg F E = f →
      GradedBound S.V f D → Nonempty (RegularImage S B) := by
  obtain ⟨B,hB⟩ := uniform_rank.{u} p d (imageSize f D) hp
  refine ⟨B,fun F E _ _ _ _ r hb' hr S hd hb => ?_⟩
  obtain ⟨X,e,H,n,s,hp,hn,he,hs⟩ := coordinate_model S hd hb
  let A : Resolve.Input F n 0 (imageSize f D) :=
    ⟨X,H,e ∘ s,fun j => Fin.elim0 j,hp,hn,he,fun j => Fin.elim0 j⟩
  obtain ⟨Y,a,m,G,M,T,t,c,hy,hm,hg,_,_,hr,_,_,_,hc,hc',_,_,ht⟩ :=
    hB F r hb' hr n 0 hn (Nat.zero_le _) A
  let φ : E ≃ₐ[F] Y.F := e.trans (AlgEquiv.ofCommutes a.pull (Resolve.pull_scalar a))
  refine ⟨⟨Y,φ,G,m,c,t,hy,fun x => (hr x).1,hg,hm,⟨hc,hc'⟩,fun j => ?_⟩⟩
  have hh : t j ∈ (span F (Set.range (φ ∘ s))) ^ c := ht j
  rw [Set.range_comp,Submodule.span_pow,← Set.image_pow] at hh
  change t j ∈ span F (φ.toLinearEquiv.toLinearMap '' (Set.range s ^ c)) at hh
  rw [← Submodule.map_span] at hh
  obtain ⟨z,hz,hj⟩ := hh
  change φ z = t j at hj
  rw [← hj,AlgEquiv.symm_apply_apply]
  exact generators_mul S hs _ hz

end BCHM.Bounded.Assembly
end

/-! Mark the support of the discrepancy divisor and resolve once more.
The extra condition on the coordinates in the graph theorem allows
one to multiply the two degree bounds. -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory Stacks.HProjective Submodule
universe u
namespace BCHM.Bounded.Assembly
open Invariant
attribute [local instance] Variety.scalars
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {S : Series F E}
  {B N : ℕ} {W : Variety F}

lemma prime_avoid (P : Prime W) : P.locus ≠ Set.univ := by
  intro he
  have hi : genericPoint W.S ∈ P.locus := he.symm ▸ Set.mem_univ _
  have hx : P.val = genericPoint W.S :=
    ((specializes_iff_mem_closure.mpr hi).antisymm (genericPoint_specializes _)).eq
  have h := P.property
  rw [hx,show Order.coheight (genericPoint W.S) = 0 from Order.coheight_top _] at h
  exact zero_ne_one h

lemma prime_mem (D : Divisor W) (P : Prime W) (h : P.val ∈ support D) : D P ≠ 0 := by
  obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp h
  have hle : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr hq)
  have he : P = Q := by
    apply Subtype.ext
    by_contra hn
    have hlt : P.val < Q.val := lt_of_le_not_ge hle fun h' => hn
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp h')).eq.symm
    have hq' := Order.coheight_strictAnti hlt (by simp [Q.property])
    rw [P.property,Q.property] at hq'
    exact (lt_irrefl _ hq')
  exact he.symm ▸ Finsupp.mem_support_iff.mp hQ

def Replaces (A : RegularImage S B) (Γ : Divisor A.X) (C : RegularImage S N)
    (T : Divisor C.X) : Prop :=
  (∀ y : C.X.S, SNCAt T y) ∧ (∀ P, T P = 0 ∨ T P = 1) ∧
  ∃ (a : Modification C.X A.X) (O : A.X.S.Opens), (∀ z, C.e z = a.pull (A.e z)) ∧
    IsIso (a.f ∣_ O) ∧ ∀ P : Prime C.X, T P = 0 →
      a.f P.val ∈ O ∧ a.f P.val ∉ support Γ

set_option maxHeartbeats 1600000 in
theorem second_image (p d f B N : ℕ) (hp : p.Prime) :
    ∃ B' : ℕ, ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [CharP F p],
      ∀ r : ℕ, r ≤ d → pRankBound F p r → ∀ (S : Series F E) (A : RegularImage S B)
      (I : IntersectionForm A.X (f+1)) (Γ : Divisor A.X), Γ.support.card ≤ N →
      (∀ P ∈ Γ.support, mixedDeg I A.H P.divisor ≤ N) →
      ∃ (C : RegularImage S B') (T : Divisor C.X), Replaces A Γ C T := by
  obtain ⟨b,hb⟩ := uniform_rank.{u} p d (B+N) hp
  refine ⟨b+b*B,fun F E _ _ _ _ r hr hk S A I Γ hΓ hm => ?_⟩
  let e := (Finset.equivFin Γ.support).symm
  let Z := fun j => (e j).val.locus
  have hz (j) : MarkedDegree A.H A.s (Z j) (B+N) ∧ Z j ≠ Set.univ :=
    ⟨prime_mark (Pairing.normal A.regular) A.projective A.regular I A.embedded.1 (e j).val
      ((hm _ (e j).property).trans (Nat.cast_le.mpr (Nat.le_add_left N B))),
      prime_avoid (e j).val⟩
  let D : Resolve.Input F A.n Γ.support.card (B+N) :=
    ⟨A.X,A.H,A.s,Z,A.projective,A.card.trans (Nat.le_add_right _ _),
      Resolve.degree_le A.embedded (Nat.le_add_right _ _),hz⟩
  obtain ⟨Y,a,m,G,M,T,t,c,hy,hm',hg,_,⟨O,hO,ho⟩,hs,hs',ht,_,hc,hc',_,_,ht'⟩ :=
    hb F r hr hk A.n Γ.support.card D.size (hΓ.trans (Nat.le_add_left _ _)) D
  let φ : E ≃ₐ[F] Y.F := A.e.trans (AlgEquiv.ofCommutes a.pull (Resolve.pull_scalar a))
  let u := A.e.symm ∘ A.s
  have hs'' (j) : φ.symm (t j) ∈ S.V (c*A.c) := by
    have heq : a.pull ∘ D.s = φ ∘ u := by
      funext i
      change a.pull (A.s i) = a.pull (A.e (A.e.symm (A.s i)))
      rw [AlgEquiv.apply_symm_apply]
    have hh := ht' j
    rw [heq,Set.range_comp,Submodule.span_pow,← Set.image_pow] at hh
    change t j ∈ span F (φ.toLinearEquiv.toLinearMap '' (Set.range u ^ c)) at hh
    rw [← Submodule.map_span] at hh
    obtain ⟨z,hz,hj⟩ := hh
    change φ z = t j at hj
    rw [← hj,AlgEquiv.symm_apply_apply]
    exact generators_power S (s := u) A.sections _ hz
  let C : RegularImage S (b+b*B) :=
    ⟨Y,φ,G,m,c*A.c,t,hy,fun x => (hs x).1,Resolve.degree_le hg (Nat.le_add_right _ _),
      hm'.trans (Nat.le_add_right _ _),⟨Nat.mul_pos hc A.power.1,
        (Nat.mul_le_mul hc' A.power.2).trans (Nat.le_add_left _ _)⟩,hs''⟩
  refine ⟨C,T,hs,hs',a,O,fun _ => rfl,ho,fun P hP => ?_⟩
  have hbad : a.f P.val ∉ Resolve.bad D.X D.Z := fun h =>
    prime_mem T P (by rw [ht];exact h) hP
  refine ⟨?_,fun h => ?_⟩
  · change a.f P.val ∈ (O : Set D.X.S)
    rw [hO]
    exact hbad
  obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp h
  apply hbad
  apply Or.inl
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨Q,hQ⟩,?_⟩
  change a.f P.val ∈ (e (e.symm ⟨Q,hQ⟩)).val.locus
  rw [Equiv.apply_symm_apply]
  exact hq

end BCHM.Bounded.Assembly
end

/-! On either of the regular models, the fixed geometric bound controls
the absolute canonical form, the displayed anticanonical systems and
the marked prime divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison Session1 Session1.Kleiman Invariant
attribute [local instance] Variety.scalars
variable {p d f D r B N : ℕ} {ε η C : ℝ}

lemma image_bounds (p d f D B : ℕ) (hp : p.Prime) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ (B:ℝ) ≤ C ∧
      ((d*orderCost.{u} p d B hp*B:ℕ):ℝ) ≤ C ∧
      ((B:ℝ)+2)^(f+1)*D ≤ C ∧
      C + ((d+2:ℕ):ℝ)*C ≤ min ε 1 * N := by
  let v := (((d*orderCost.{u} p d B hp*B:ℕ):ℝ))
  let t := ((B:ℝ)+2)^(f+1)*D
  let C := max (max ((B:ℝ)+1) v) t
  have hb : (B:ℝ)+1 ≤ C := (le_max_left _ v).trans (le_max_left _ _)
  have he : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N,hN⟩ := exists_nat_gt ((C + ((d+2:ℕ):ℝ)*C)/min ε 1)
  refine ⟨C,N,lt_of_lt_of_le (by positivity) hb,(le_add_of_nonneg_right zero_le_one).trans hb,
    (le_max_right _ _).trans (le_max_left _ _),le_max_right _ _,?_⟩
  rw [mul_comm (min ε 1)]
  exact ((div_lt_iff₀ he).mp hN).le

lemma model_intersection {F E : Type u} [Field F] [Field E] [Algebra F E]
    {S : Series F E} (A : RegularImage S B) (h : Algebra.trdeg F E = f) :
    Nonempty (IntersectionForm A.X f) := by
  have hu : IsIso (base F).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hd : topologicalKrullDim A.X.S = f := by
    rw [A.X.genericDimension.2,← A.e.trdeg_eq,h]
    simp
  obtain ⟨g,hs,hl,hg⟩ := intersection_data (Pairing.normal A.regular) A.projective hu
    (projective A.projective) hd
  refine ⟨⟨hd,g,hs,fun E i D G c _ _ _ => hl i E D G c,?_⟩⟩
  intro H hc ha
  have he (m : ℕ) : hZero (m • H) = Module.finrank F (Session1.sections H m) := by
    rw [← section_scale]
    rfl
  simp_rw [he]
  exact hg H ⟨hc,ample_at_point _ hu ha⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k p] {X : Variety k}

structure ImageData (K : Frame X d) (hr : FirstDegree K.K r)
    (W : Witness K.K r d p (f+1) D η)
    (A : RegularImage (restricted_system W.base hr W.member W.nz) B)
    (C : ℝ) (N : ℕ) where
  I : IntersectionForm A.X (f+1)
  M : Divisor A.X
  U : Divisor A.X
  P : Divisor A.X
  frame : AbsoluteFrame A.e K.ω M
  canon : Cartier M
  shown : ∀ Q, Displays A.e K.K Q (U Q)
  member : ∃ z, Principal (P + r • U) z
  positive : 0 ≤ P
  bound : mixedDeg I A.H P ≤ C
  cost : mixedDeg I A.H M ≤ C
  card : (U-M).support.card ≤ N
  primes : ∀ Q ∈ (U-M).support, mixedDeg I A.H Q.divisor ≤ N
  series : ∀ j, ∀ z ∈ RestrictedSeries K.K A.e.toRingEquiv j, z ≠ 0 →
    ∃ R : Divisor A.X, Principal (R + j • U) z ∧ 0 ≤ R ∧ mixedDeg I A.H R ≤ C*j/r

set_option maxHeartbeats 1600000 in
theorem image_data (hp : p.Prime) (K : Frame X d) (h : Fano K.K d ε) (hε : 0 < ε)
    (hr : FirstDegree K.K r) (W : Witness K.K r d p (f+1) D η)
    (S : Separating K r p)
    (A : RegularImage (restricted_system W.base hr W.member W.nz) B)
    (hm : ((d*orderCost.{u} p d B hp*B:ℕ):ℝ) ≤ C)
    (ht : ((B:ℝ)+2)^(f+1)*D ≤ C)
    (hn : C + ((d+2:ℕ):ℝ)*C ≤ min ε 1 * N) :
    ∃ Z : ImageData K hr W A C N, ∀ Q, ε ≤ 1 + Z.M Q - Z.U Q := by
  have : Algebra.EssFiniteType k W.base := IntermediateField.essFiniteType_iff.mpr W.field.1
  have : CharP W.base p := CharP.of_ringHom_of_ne_zero (algebraMap k W.base) p hp.ne_zero
  have : Infinite W.base := Infinite.of_injective _ (algebraMap k W.base).injective
  have hw := Pairing.normal A.regular
  obtain ⟨I⟩ := model_intersection A W.dimension
  obtain ⟨M,hM,hc,hb⟩ := frame_cost hp K W.bound W.finite A.e A.projective A.regular I
    A.card A.embedded
  obtain ⟨U,hU⟩ := display hp K h hw hM
  have hu := fun Q => (hU Q).1
  have hg (j) (z) (hz : z ∈ RestrictedSeries K.K A.e.toRingEquiv j) (hz' : z ≠ 0) :
      ∃ R : Divisor A.X, Principal (R + j • U) z ∧ 0 ≤ R ∧ mixedDeg I A.H R ≤ C*j/r := by
    obtain ⟨R,hR,hR',hl⟩ := control W.base A.e h hr W.member W.nz hw A.projective A.regular
      I A.embedded.1 A.sections W.series hu z hz hz'
    refine ⟨R,hR,hR',hl.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans ?_ ht) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr A.power.2) _) _)
      (Nat.cast_nonneg _)
  have hz : A.e S.z ≠ 0 := (map_ne_zero_iff A.e A.e.injective).mpr S.principal.1
  obtain ⟨P,hP,hP',hb'⟩ := hg r _ (restricted_member K.K A.e.toRingEquiv _ _ S.member) hz
  rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hr.1.1).ne'] at hb'
  have hm' : mixedDeg I A.H M ≤ C := hb.trans hm
  obtain ⟨hc',hd⟩ := support_estimate hp h hε hr.1.1 A.projective A.regular I A.embedded.1
    S hM hU hP hP' ((add_le_add hm' (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _))).trans hn)
  exact ⟨⟨I,M,U,P,hM,hc,hu,⟨_,hP⟩,hP',hb',hm',hc',hd,hg⟩,fun Q => (hU Q).2⟩

end BCHM.Bounded.Assembly
end

/-! Uniform choices of the two descent margins. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Assembly
open BCHM.Comparison Session1 Invariant
attribute [local instance] Variety.scalars

structure Margins (ε C : ℝ) where
  e : ℚ
  δ : ℚ
  η : ℝ
  margin : 0 < e ∧ e < 1
  le : (e:ℝ) ≤ ε
  pos : 0 < δ ∧ δ < 1
  small : (δ:ℝ) * C < (e:ℝ)/4
  positive : 0 < η
  error : 4*C*η ≤ 1
  loss : 2*C*η < δ

theorem margins {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) : Nonempty (Margins ε C) := by
  obtain ⟨e,he,he'⟩ := exists_rat_btwn (lt_min he one_pos)
  obtain ⟨δ,hd,hd'⟩ := exists_rat_btwn (lt_min (by positivity : 0 < (e:ℝ)/4/C) one_pos)
  let η := (δ:ℝ)/(4*C)
  have he' := lt_min_iff.mp he'
  have hd' := lt_min_iff.mp hd'
  have he'' : 4*C*η = δ := mul_div_cancel₀ _ (by positivity)
  exact ⟨⟨e,δ,η,⟨by exact_mod_cast he,by exact_mod_cast he'.2⟩,he'.1.le,
    ⟨by exact_mod_cast hd,by exact_mod_cast hd'.2⟩,(lt_div_iff₀ hc).mp hd'.1,
    div_pos hd (by positivity),he''.le.trans hd'.2.le,by linarith only [he'',hd]⟩⟩

variable {p d f D r B B' N N' : ℕ} {ε η C C' : ℝ}
    {k : Type u} [Field k] [IsAlgClosed k] [CharP k p] {X : Variety k}
    {K : Frame X d} {hr : FirstDegree K.K r} {W : Witness K.K r d p (f+1) D η}
    {A : RegularImage (restricted_system W.base hr W.member W.nz) B}
    {Y : RegularImage (restricted_system W.base hr W.member W.nz) B'}

theorem clean_transfer (h : Fano K.K d ε)
    (Z : ImageData K hr W A C N) (Z' : ImageData K hr W Y C' N')
    (T : Divisor Y.X) (ht : Replaces A (Z.U-Z.M) Y T)
    (P : Prime Y.X) (he : T P = 0) : (Z'.U-Z'.M) P = 0 := by
  obtain ⟨a,O,hσ,ho,hh⟩ := ht.2.2
  exact transfer_support K h (Pairing.normal A.regular) (Pairing.normal Y.regular)
    a hσ Z'.frame Z.frame Z.shown Z'.shown ho (hh P he).1 (hh P he).2

theorem margin_rows (Z : ImageData K hr W A C N) (T : Divisor A.X)
    (hT : ∀ Q, T Q = 0 ∨ T Q = 1)
    (hzero : ∀ Q, T Q = 0 → (Z.U-Z.M) Q = 0)
    (hU : ∀ Q, ε ≤ 1 + Z.M Q - Z.U Q)
    (m : Margins ε C) {l : ℕ} {γ : Divisor A.X}
    (hd : ∀ Q, |(l • (γ-(Z.U-Z.M))) Q| ≤
      if Q ∈ (Z.U-Z.M).support then (m.e:ℝ)/8 else 0) :
    Z.U-Z.M ≤ (1-(m.e:ℝ)) • T ∧
      l • (γ-(Z.U-Z.M)) ≤ ((m.e:ℝ)/8) • T := by
  constructor
  · intro Q
    rw [Finsupp.smul_apply,smul_eq_mul]
    rcases hT Q with ht|ht
    · rw [ht,mul_zero,hzero Q ht]
    rw [ht,mul_one,Finsupp.sub_apply]
    linarith only [m.le,hU Q]
  intro Q
  refine (le_abs_self _).trans ((hd Q).trans ?_)
  rw [Finsupp.smul_apply,smul_eq_mul]
  rcases hT Q with ht|ht
  · rw [ht,mul_zero,if_neg (Finsupp.notMem_support_iff.mpr (hzero Q ht))]
  have he : 0 < (m.e:ℝ) := by exact_mod_cast m.margin.1
  rw [ht,mul_one]
  split
  · exact le_rfl
  exact le_of_lt (by positivity)

theorem ImageData.prepare (hp : p.Prime) (h : Fano K.K d ε) (Z : ImageData K hr W A C N)
    (m : Margins ε C)
    (T : Divisor A.X) (ht : ∀ x, SNCAt T x) (ht' : ∀ Q, T Q = 0 ∨ T Q = 1)
    (hc : (B:ℝ) ≤ C) :
    ∃ F : DescentFrame A.X p f, F.K = Z.M ∧ F.S = T ∧ F.ε = m.e ∧ F.δ = m.δ ∧
      ControlledSeries F (RestrictedSeries K.K A.e.toRingEquiv) (Z.U-Z.M) r C ∧
      TraceSupply F (RestrictedSeries K.K A.e.toRingEquiv) r η := by
  have hw := Pairing.normal A.regular
  have h0 : 0 ≤ (m.δ:ℝ) := by exact_mod_cast m.pos.1.le
  have hd := (mul_le_mul_of_nonneg_left
    ((geom_upper hw A.projective Z.I A.embedded).trans hc) h0).trans_lt m.small
  have hi := Infinite.of_injective _ (algebraMap k W.base).injective
  let F : DescentFrame A.X p f :=
    ⟨hi,⟨W.rank,W.finite⟩,A.projective,Z.I,Z.M,A.H,T,Z.canon,complete_embedding A.embedded.1,
      ht,ht',m.e,m.δ,m.margin,m.pos.1,m.pos.2,hd⟩
  refine ⟨F,rfl,rfl,rfl,rfl,⟨restricted_eventual _ _ h,fun j z hz hz' => ?_⟩,
    Witness.supply K W hp hr.1.1 h.1 F A.e Z.frame⟩
  obtain ⟨R,hR,hR',hR''⟩ := Z.series j z hz hz'
  refine ⟨R,?_,hR',hR''⟩
  change Principal (R + j • (Z.M + (Z.U-Z.M))) z
  rw [add_sub_cancel]
  exact hR

end BCHM.Bounded.Assembly
end
