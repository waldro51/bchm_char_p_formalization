module
public import BCHM.Session5.DesDefect
public import BCHM.Session5.IntersectionVariation
public import BCHM.Session1.AmpleTwist
import BCHM.Session1.RealDegree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The leading contribution of an integral divisor equals the sum of
the contributions of its primes, with their multiplicities. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1
variable {k : Type u} [Field k] {X : Variety k}
variable {H E F T B D : Divisor X} {P : Prime X} {n : ℕ}

lemma shiftLimit (n b : ℕ) : Tendsto (fun m : ℕ => ((m+b : ℕ) : ℝ)^n / (m : ℝ)^n)
    atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (b : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at ht
  have hh := ht.pow n
  rw [one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← div_pow,Nat.cast_add,add_div,div_self (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0)]

lemma shifted {f : ℕ → ℝ} {L : ℝ} (h : Tendsto (fun m : ℕ => f m / (m : ℝ)^n) atTop (𝓝 L))
    (b : ℕ) : Tendsto (fun m : ℕ => f (m+b) / (m : ℝ)^n) atTop (𝓝 L) := by
  have hb : Tendsto (fun m => m+b) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m b) tendsto_id
  have h' := (h.comp hb).mul (shiftLimit n b)
  rw [mul_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : ((m+b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply]
  field_simp

def incrementLimit (H E : Divisor X) (n : ℕ) (L : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (n.factorial : ℝ) * defect E (m • H) / (m : ℝ)^n) atTop (𝓝 L)

lemma primeLim (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (h : AffineSystem H) {L : ℝ} (hl : incrementLimit H P.divisor n L)
    (ht : IntegralDiv T) :
    Tendsto (fun m : ℕ => (n.factorial : ℝ)*defect P.divisor (m • H+T)/(m:ℝ)^n)
      atTop (𝓝 L) := by
  obtain ⟨b,hb⟩ := ready.twist hx h ht {P}
  obtain ⟨c,hc⟩ := ready.twist hx h (T := -T) (by
    intro Q
    obtain ⟨a,ha⟩ := ht Q
    exact ⟨-a,by rw [Finsupp.neg_apply,ha,Int.cast_neg]⟩) {P}
  let f := fun m : ℕ => (n.factorial : ℝ) * defect P.divisor (m • H)
  refine (growth_translate (f := f) hl b).squeeze' (shifted (f := f) hl c) ?_ ?_
  · filter_upwards [eventually_ge_atTop b] with m hm
    have hle := single_le hx hp hb (Finset.mem_singleton_self P) ((m-b) • H)
    rw [← add_assoc,← add_smul,Nat.sub_add_cancel hm] at hle
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
  filter_upwards with m
  have hle := single_le hx hp hc (Finset.mem_singleton_self P) (m • H+T)
  rw [add_add_add_comm,add_neg_cancel,add_zero,← add_smul] at hle
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)

def evaluation (w : Prime X → ℝ) : Divisor X →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ w

lemma eval_prime (w : Prime X → ℝ) (P : Prime X) : evaluation w P.divisor = w P := by
  simp [Prime.divisor,evaluation]

lemma divisorLim (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (h : AffineSystem H) (w : Prime X → ℝ)
    (hl : ∀ P : Prime X, incrementLimit H P.divisor n (w P))
    (he : 0 ≤ E) (hi : IntegralDiv E) : incrementLimit H E n (evaluation w E) := by
  obtain ⟨L,rfl,hL⟩ := nonnegList he hi
  clear he hi hL
  induction L with
  | nil =>
    unfold incrementLimit
    simp [defect]
  | cons P L ih =>
    let T := (L.map Prime.divisor).sum
    have ht : IntegralDiv T := by
      unfold T
      clear ih
      induction L with
      | nil => intro Q; exact ⟨0,by simp⟩
      | cons U L ih =>
        intro Q
        obtain ⟨a,ha⟩ := ih Q
        by_cases hqu : Q = U
        · exact ⟨1+a,by simpa [Prime.divisor,hqu] using congrArg (fun r : ℝ => 1+r) ha⟩
        exact ⟨a,by simpa [Prime.divisor,Finsupp.single_eq_of_ne hqu] using ha⟩
    rw [List.map_cons,List.sum_cons,add_comm,map_add,eval_prime]
    unfold incrementLimit at *
    simp only [defect_add,mul_add,add_div]
    exact ih.add (primeLim hx hp h (hl P) ht)

end BCHM.NV.Increment
end
/-! A telescoping estimate, uniform in the number of steps. Both signs
of a shift are used to avoid any positivity assumption on the divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1
variable {k : Type u} [Field k] {X : Variety k}
variable {H E F T B D : Divisor X} {P : Prime X} {n : ℕ}
variable {S : Finset (Prime X)} {m b : ℕ}

lemma ready.reduce (h : ready (b • H + D) S) (ha : AffineSystem H)
    {i j : ℕ} (hij : i ≤ j) : ready ((j*b) • H + i • D) S := by
  have h' := ((ready.affine (S := S) ha).nat ((j-i)*b)).add (h.nat i)
  rw [smul_add,← mul_smul,← add_assoc,← add_smul,← Nat.add_mul,Nat.sub_add_cancel hij] at h'
  exact h'

lemma ready.perturb (hx : IsNormal X.S) (ha : AffineSystem H) (hd : IntegralDiv D)
    (S : Finset (Prime X)) :
    ∃ b : ℕ, ready (b • H + D) S ∧ ready (b • H + -D) S := by
  obtain ⟨b,hb⟩ := ready.twist hx ha hd S
  obtain ⟨c,hc⟩ := ready.twist hx ha (T := -D)
    (fun Q => by obtain ⟨a,ha⟩ := hd Q; exact ⟨-a,by simp [ha]⟩) S
  refine ⟨b+c,?_,?_⟩
  · rw [add_smul,add_comm (b • H),add_assoc];exact ((ready.affine ha).nat c).add hb
  rw [add_smul,add_assoc];exact ((ready.affine ha).nat b).add hc

lemma band (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AffineSystem H) (hb : ready (b • H + D) S) (hc : ready (b • H + -D) S)
    (hi : IntegralDiv E) (he : 0 ≤ E) (hs : E.support ⊆ S)
    (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    defect E ((j*m) • H) ≤ defect E ((j*(m+b)) • H + i • D) ∧
    defect E ((j*(m+b)) • H + i • D) ≤ defect E ((j*(m+b+b)) • H) := by
  have hu := defect_le hx hp (hb.reduce ha hij) hi he hs ((j*m) • H)
  have hv := defect_le hx hp (hc.reduce ha hij) hi he hs ((j*(m+b)) • H + i • D)
  rw [← add_assoc,← add_smul,← Nat.mul_add] at hu
  rw [smul_neg,add_add_add_comm,add_neg_cancel,add_zero,← add_smul,← Nat.mul_add] at hv
  exact ⟨hu,hv⟩

lemma totalBounds (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AffineSystem H) (hb : ready (b • H + D) S) (hc : ready (b • H + -D) S)
    (hi : IntegralDiv E) (he : 0 ≤ E) (hs : E.support ⊆ S)
    (hi' : IntegralDiv F) (hf : 0 ≤ F) (hs' : F.support ⊆ S)
    (hd : D = E-F) (m j : ℕ) :
    j*(defect E ((j*m) • H) - defect F ((j*(m+b+b)) • H)) ≤
      defect (j • D) ((j*(m+b)) • H) ∧
    defect (j • D) ((j*(m+b)) • H) ≤
      j*(defect E ((j*(m+b+b)) • H) - defect F ((j*m) • H)) := by
  let U := (j*(m+b)) • H
  suffices h : ∀ i ≤ j, i*(defect E ((j*m) • H) - defect F ((j*(m+b+b)) • H)) ≤
      defect (i • D) U ∧ defect (i • D) U ≤
      i*(defect E ((j*(m+b+b)) • H) - defect F ((j*m) • H)) from h j le_rfl
  intro i
  induction i with
  | zero => simp [defect]
  | succ i ih =>
    intro hij
    obtain ⟨h1,h2⟩ := ih (by omega)
    have h3 : defect E ((j*m) • H) ≤ defect E (U+i • D) ∧
        defect E (U+i • D) ≤ defect E ((j*(m+b+b)) • H) :=
      band hx hp ha hb hc hi he hs m (Nat.le_of_succ_le hij)
    have h4 : defect F ((j*m) • H) ≤ defect F (U+(i+1) • D) ∧
        defect F (U+(i+1) • D) ≤ defect F ((j*(m+b+b)) • H) :=
      band hx hp ha hb hc hi' hf hs' m hij
    have step : defect ((i+1) • D) U =
        defect (i • D) U + defect E (U+i • D) - defect F (U+(i+1) • D) := by
      have ht : U + (i+1) • D + F = U + i • D + E := by
        rw [succ_nsmul,hd]
        abel
      unfold defect
      rw [ht]
      ring
    rw [step,Nat.cast_succ]
    constructor <;> linarith only [h1,h2,h3.1,h3.2,h4.1,h4.2]

end BCHM.NV.Increment
end
/-! The derivative of the top intersection polynomial recovers the same
prime-by-prime expression. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open BB Session1
variable {k : Type u} [Field k] {X : Variety k}
variable {H E F T B D : Divisor X} {P : Prime X} {n : ℕ}
variable {S : Finset (Prime X)} {m b : ℕ} {L K : ℝ}

private lemma boundLimit (he : incrementLimit H E n L) (hf : incrementLimit H F n K)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun j : ℕ => ((n+1).factorial : ℝ) *
      (j*(defect E ((j*a) • H) - defect F ((j*b) • H))) / (j:ℝ)^(n+1)) atTop
      (𝓝 ((n+1 : ℕ) * (L*(a:ℝ)^n - K*(b:ℝ)^n))) := by
  let f := fun (T : Divisor X) (m : ℕ) => (n.factorial:ℝ)*defect T (m • H)
  have h₁ := growth_multiple (f := f E) ha he
  have h₂ := growth_multiple (f := f F) hb hf
  refine ((h₁.sub h₂).const_mul ((n+1 : ℕ):ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  unfold f
  field_simp

private lemma volumeBounds (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AffineSystem H) (hb : ready (b • H + D) S) (hc : ready (b • H + -D) S)
    (hi : IntegralDiv E) (he : 0 ≤ E) (hs : E.support ⊆ S)
    (hi' : IntegralDiv F) (hf : 0 ≤ F) (hs' : F.support ⊆ S)
    (hd : D = E-F) (hD : Cartier D) (I : IntersectionForm X (n+1))
    (hE : incrementLimit H E n L) (hF : incrementLimit H F n K)
    (hm : 0 < m) (hu : AbsAmple ((m+b) • H)) (hv : AbsAmple ((m+b) • H + D)) :
    (n+1 : ℕ) * (L*(m:ℝ)^n - K*((m+b+b:ℕ):ℝ)^n) ≤
      I.value (fun _ => (m+b) • H + D) - I.value (fun _ => (m+b) • H) ∧
    I.value (fun _ => (m+b) • H + D) - I.value (fun _ => (m+b) • H) ≤
      (n+1 : ℕ) * (L*((m+b+b:ℕ):ℝ)^n - K*(m:ℝ)^n) := by
  have hu' := cartierNat ha.1 (m+b)
  have h := (I.normalized _ (cartier_add hu' hD) hv).sub (I.normalized _ hu' hu)
  have h' (j : ℕ) := totalBounds hx hp ha hb hc hi he hs hi' hf hs' hd m j
  have hm' : 0 < m+b+b := by omega
  constructor
  · apply le_of_tendsto_of_tendsto (boundLimit hE hF hm hm') h
    filter_upwards with j
    rw [← sub_div,← mul_sub,smul_add,← mul_smul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h' j).1 (by positivity))
      (by positivity)
  apply le_of_tendsto_of_tendsto h (boundLimit hE hF hm' hm)
  filter_upwards with j
  rw [← sub_div,← mul_sub,smul_add,← mul_smul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h' j).2 (by positivity))
    (by positivity)

private lemma outerLimit (I : IntersectionForm X (n+1)) (hD : RCartier D)
    (hH : RCartier H) (b : ℕ) :
    Tendsto (fun m : ℕ => (I.value (fun _ => (m+b) • H + D) -
      I.value (fun _ => (m+b) • H)) / (m:ℝ)^n) atTop
      (𝓝 ((n+1 : ℕ) * q I D H)) := by
  obtain ⟨g,hg,hg₀,hg'⟩ := expandTop I hD hH
  have hb : Tendsto (fun m => m+b) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right m b) tendsto_id
  have hl : Tendsto (fun m : ℕ => ((m+b:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hb)
  have h := (shiftLimit n b).mul ((hg.tendsto _).comp hl)
  rw [one_mul,hg₀] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : ((m+b:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have shift : (m+b) • H + D = ((m+b:ℕ):ℝ) • (H + ((m+b:ℕ):ℝ)⁻¹ • D) := by
    rw [smul_add,smul_inv_smul₀ hm',Nat.cast_smul_eq_nsmul]
  rw [shift,← Nat.cast_smul_eq_nsmul ℝ (m+b) H,
    scaleTop I (realAdd hH (realSmul hD _)),scaleTop I hH,hg',Function.comp_apply,pow_succ]
  field_simp
  ring

private lemma extract (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AffineSystem H) (h : AbsAmple H) (hi : IntegralDiv E) (he : 0 ≤ E)
    (hi' : IntegralDiv F) (hf : 0 ≤ F) (hd : D = E-F) (hD : Cartier D)
    (I : IntersectionForm X (n+1)) (hE : incrementLimit H E n L) (hF : incrementLimit H F n K) :
    q I D H = L-K := by
  let S := E.support ∪ F.support
  obtain ⟨b,hb,hc⟩ := ready.perturb hx ha (coeff_integer hD) S
  have hl := outerLimit I (realCartier hD) (realCartier ha.1) b
  have h₁ : Tendsto (fun m : ℕ => ((n+1:ℕ):ℝ)*(L - K*(((m+(b+b):ℕ):ℝ)^n / (m:ℝ)^n)))
      atTop (𝓝 (((n+1:ℕ):ℝ)*(L-K))) := by
    simpa using (tendsto_const_nhds (x := L) |>.sub ((shiftLimit n (b+b)).const_mul K)).const_mul
      ((n+1:ℕ):ℝ)
  have h₂ : Tendsto (fun m : ℕ => ((n+1:ℕ):ℝ)*(L*(((m+(b+b):ℕ):ℝ)^n / (m:ℝ)^n) - K))
      atTop (𝓝 (((n+1:ℕ):ℝ)*(L-K))) := by
    simpa using (((shiftLimit n (b+b)).const_mul L).sub (tendsto_const_nhds (x := K))).const_mul
      ((n+1:ℕ):ℝ)
  apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
  refine tendsto_nhds_unique hl (h₁.squeeze' h₂ ?_ ?_)
  all_goals
    obtain ⟨U,π,hu,hπ,hH⟩ := h
    have hB : IntegralAmple π H := ⟨ha.1,hH⟩
    have ht : Tendsto (fun m => m+b) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.le_add_right m b) tendsto_id
    filter_upwards [eventually_gt_atTop 0,ht.eventually (ample_twists hx hu hB hD)] with m hm hm'
    have hm0 : (m:ℝ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
    have hu' : AbsAmple ((m+b) • H) := ⟨U,π,hu,hπ,(hB.multiple (by omega : 0 < m+b)).2⟩
    have hv' : AbsAmple ((m+b) • H + D) :=
      ⟨U,π,hu,hπ,by rw [add_comm];exact hm'.2⟩
    have hV := volumeBounds hx hp ha hb hc hi he (Finset.subset_union_left)
      hi' hf (Finset.subset_union_right) hd hD I hE hF hm hu' hv'
    rw [← Nat.add_assoc]
  · convert div_le_div_of_nonneg_right hV.1 (by positivity : 0 ≤ (m:ℝ)^n) using 1
    field_simp
  convert div_le_div_of_nonneg_right hV.2 (by positivity : 0 ≤ (m:ℝ)^n) using 1
  field_simp

lemma defectFormula (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AffineSystem H) (h : AbsAmple H) (I : IntersectionForm X (n+1))
    (w : Prime X → ℝ) (hl : ∀ P : Prime X, incrementLimit H P.divisor n (w P))
    (hD : Cartier D) : q I D H = evaluation w D := by
  let E := D ⊔ 0
  let F := -D ⊔ 0
  have hd : D = E-F := by
    ext P
    change D P = max (D P) 0 - max (-(D P)) 0
    rcases le_total (D P) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring
  have hi : IntegralDiv E := by
    intro P
    obtain ⟨a,ha⟩ := coeff_integer hD P
    change ∃ z : ℤ, max (D P) 0 = (z:ℝ)
    exact ⟨max a 0,by simp [ha]⟩
  have hi' : IntegralDiv F := by
    intro P
    obtain ⟨a,ha⟩ := coeff_integer hD P
    change ∃ z : ℤ, max (-(D P)) 0 = (z:ℝ)
    exact ⟨max (-a) 0,by simp [ha]⟩
  rw [extract hx hp ha h hi le_sup_right hi' le_sup_right hd hD I
    (divisorLim hx hp ha w hl le_sup_right hi) (divisorLim hx hp ha w hl le_sup_right hi'),
    ← map_sub,← hd]

end BCHM.NV.Increment
end
