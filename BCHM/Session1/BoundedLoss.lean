module

import BCHM.Session3.Frames
public import BCHM.Session1.BoundedJets
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import BCHM.Session1.BoundedHilbert
public import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedChart
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.BBVeryAmple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Summing the cost of the successive primary-ideal layers.
The argument uses the binomial basis, so a fixed offset in any of the
growth estimates costs nothing in the leading coefficient. -/
@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Loss

variable {f d : ℕ} {H A B L h : ℕ → ℕ} {c v D V : ℝ}

private def cost (H : ℕ → ℕ) (f n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((n-1-i+f).choose f : ℝ) * ((H (i+1) : ℝ) - H i)

private theorem cost_zero (h₀ : H 0 = 0) (n : ℕ) : cost H 0 n = H n := by
  simp only [cost,Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [Finset.sum_range_sub (fun i => (H i : ℝ)) n, h₀, Nat.cast_zero,sub_zero]

private theorem cost_pos (hm : Monotone H) (f n : ℕ) : 0 ≤ cost H f n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Nat.cast_le.mpr (hm (Nat.le_succ i))))

private theorem cost_succ (H : ℕ → ℕ) (f n : ℕ) :
    cost H (f+1) (n+1) = cost H f (n+1) + cost H (f+1) n := by
  unfold cost
  rw [Finset.sum_range_succ,Finset.sum_range_succ,add_right_comm,← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n+1-1-i+(f+1) = (n+1-1-i+f)+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
      add_mul,show n+1-1-i+f = n-1-i+(f+1) by omega]
  · simp

private theorem cost_lower (h₀ : H 0 = 0) (hm : Monotone H) (d b : ℕ) (c : ℝ)
    (hc : ∀ n, c * n.choose d ≤ (H (n+b) : ℝ)) (f n : ℕ) :
    c * n.choose (d+f) ≤ cost H f (n+b) := by
  induction f generalizing n with
  | zero => simpa only [Nat.add_zero,cost_zero h₀] using hc n
  | succ f ih =>
    induction n with
    | zero =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < d+f.succ)]
      simpa using cost_pos hm (f+1) b
    | succ n hn =>
      rw [show n.succ+b = n+b+1 by omega,cost_succ,Nat.add_succ d f,Nat.choose_succ_succ,
        Nat.cast_add,mul_add]
      refine add_le_add ((ih n).trans ?_) hn
      by_cases hf : f = 0
      · rw [hf,cost_zero h₀,cost_zero h₀]
        exact Nat.cast_le.mpr (hm (Nat.le_succ _))
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
      rw [cost_succ]
      exact le_add_of_nonneg_left (cost_pos hm _ _)

theorem growth_scale (hc : Growth h d c) (m : ℕ) (hm : 0 < m) :
    Growth (fun n => h (n*m)) d ((m:ℝ)^d*c) := by
  have hlim : Tendsto (fun n : ℕ => n*m) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hm) tendsto_id
  apply ((Tendsto.comp (show Tendsto _ atTop _ from hc) hlim).const_mul ((m:ℝ)^d)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  field_simp

theorem growth_nonneg (hc : Growth h d c) : 0 ≤ c := by
  apply ge_of_tendsto (show Tendsto _ atTop _ from hc)
  filter_upwards with n
  positivity

private theorem offset_lower (hc : Growth h d c) {x : ℝ} (hx : 0 ≤ x) (hxc : x < c)
    (j : ℕ) : ∃ b : ℕ, ∀ n, x * (n+j).choose d ≤ (h (n+b) : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => x * ((d.factorial:ℝ)*n.choose d/(n:ℝ)^d))
      atTop (𝓝 x) := by simpa using (Jets.normalized_choose d).const_mul x
  unfold Growth at hc
  have ht := hlim.eventually_lt hc hxc
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.and (eventually_gt_atTop (0:ℕ)))
  refine ⟨B+j,fun n => ?_⟩
  obtain ⟨h,hn⟩ := hB (n+(B+j)) (by omega)
  rw [← mul_div_assoc,mul_left_comm,div_lt_div_iff_of_pos_right (by positivity)] at h
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.choose_le_choose _ (show n+j ≤ n+(B+j) by omega))) hx).trans
    (le_of_mul_le_mul_left h.le (by positivity))

theorem leading_loss (h₀ : H 0 = 0) (hm : Monotone H) (hL : Growth L d c)
    (hl : ∀ n, L n ≤ H (n+1)) (hh : Growth h f v) (hA : Growth A (d+f) V)
    (hB : Growth B (d+f) D) (s : ℕ)
    (hstep : ∀ N b : ℕ, B (N+b+s) +
      ∑ i ∈ Finset.range N, h (N-1-i+b) * (H (i+1)-H i) ≤ A (N+b+s)) :
    c*v ≤ V-D := by
  have hnonneg : 0 ≤ V-D := by
    refine sub_nonneg.mpr (le_of_tendsto_of_tendsto
      (Jets.offset hB s) (Jets.offset hA s) ?_)
    filter_upwards with n
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)) (by positivity)
    simpa only [add_zero] using (Nat.le_add_right _ _).trans (hstep n 0)
  by_contra! hlt
  have hc := growth_nonneg hL
  have hv := growth_nonneg hh
  have hc' : 0 < c := pos_of_mul_pos_left (hnonneg.trans_lt hlt) hv
  obtain ⟨y,hy,hy'⟩ := exists_between ((div_lt_iff₀' hc').mpr hlt)
  have hy0 : 0 < y := (div_nonneg hnonneg hc).trans_lt hy
  obtain ⟨x,hx,hx'⟩ := exists_between ((div_lt_iff₀ hy0).mpr ((div_lt_iff₀' hc').mp hy))
  have hx0 : 0 < x := (div_nonneg hnonneg hy0.le).trans_lt hx
  obtain ⟨a,ha⟩ := offset_lower hL hx0.le hx' 0
  obtain ⟨b,hb⟩ := offset_lower hh hy0.le hy' f
  let u := a+1
  have hh' (n : ℕ) : x * n.choose d ≤ (H (n+u) : ℝ) := by
    simpa [u,← add_assoc] using (ha n).trans (Nat.cast_le.mpr (hl (n+a)))
  have hcost (n : ℕ) :
      x*y*(n.choose (d+f) : ℝ) ≤ (A (n+(u+b+s)):ℝ) - B (n+(u+b+s)) := by
    rw [mul_right_comm,mul_comm _ y]
    refine (mul_le_mul_of_nonneg_left (cost_lower h₀ hm d u x hh' f n) hy0.le).trans ?_
    rw [le_sub_iff_add_le',← add_assoc,← add_assoc]
    refine le_trans ?_ (Nat.cast_le.mpr (hstep (n+u) b))
    rw [Nat.cast_add,Nat.cast_sum]
    refine add_le_add le_rfl ?_
    unfold cost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc,Nat.cast_mul,Nat.cast_sub (hm (Nat.le_succ _))]
    exact mul_le_mul_of_nonneg_right (hb _) (sub_nonneg.mpr (Nat.cast_le.mpr (hm (Nat.le_succ _))))
  have hlim : Tendsto (fun n : ℕ => ((d+f).factorial : ℝ) *
      (x*y*(n.choose (d+f):ℝ))/(n:ℝ)^(d+f)) atTop (𝓝 (x*y)) := by
    have hf := (Jets.normalized_choose (d+f)).const_mul (x*y)
    rw [mul_one] at hf
    apply hf.congr
    intro n
    ring
  apply ((div_lt_iff₀ hy0).mp hx).not_ge
  refine le_of_tendsto_of_tendsto hlim
    ((Jets.offset hA (u+b+s)).sub (Jets.offset hB (u+b+s))) ?_
  filter_upwards with n
  rw [← sub_div,← mul_sub]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcost n)
    (Nat.cast_nonneg _)) (by positivity)

end BCHM.Bounded.Loss
end
end

/-! Cost of a layer in a local ideal filtration. Adding a single socle
class to an ideal changes its colength by one. If its scalar multiples
lift to the given space of sections, the change in its evaluation rank is
at least the dimension of the corresponding space in the residue field. -/
@[expose] public section
noncomputable section
open IsLocalRing Submodule Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module.Finite k E]

def colength (I : Ideal R) : ℕ := (Module.length R (R ⧸ I)).toNat

def rank (V : E →ₗ[k] R) (I : Ideal R) : ℕ :=
  finrank k (LinearMap.range ((I.mkQ.restrictScalars k).comp V))

private def lift (I : Ideal R) (g : R) (hm : ∀ r ∈ maximalIdeal R, r*g ∈ I) :
    (R ⧸ maximalIdeal R) →ₗ[R] R ⧸ I :=
  (maximalIdeal R).liftQ (I.mkQ.comp (LinearMap.mulRight R g))
    (fun r hr => (Submodule.Quotient.mk_eq_zero _).mpr (hm r hr))

private theorem lift_injective (I : Ideal R) (g : R) (hg : g ∉ I)
    (hm : ∀ r ∈ maximalIdeal R, r*g ∈ I) : Function.Injective (lift I g hm) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro r hr
  change I.mkQ (r*g) = 0 at hr
  by_contra h
  exact hg ((Ideal.unit_mul_mem_iff_mem I (notMem_maximalIdeal.mp h)).mp
    ((Submodule.Quotient.mk_eq_zero I).mp hr))

private def projection {I J : Ideal R} (h : I ≤ J) : (R ⧸ I) →ₗ[R] R ⧸ J :=
  I.liftQ J.mkQ (fun _ hr => (Submodule.Quotient.mk_eq_zero _).mpr (h hr))

private theorem proj_surj {I J : Ideal R} (h : I ≤ J) :
    Function.Surjective (projection h) := by
  intro x
  obtain ⟨r,rfl⟩ := J.mkQ_surjective x
  exact ⟨I.mkQ r,rfl⟩

theorem length_le {I J : Ideal R} (h : I ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ I) :=
  Module.length_le_of_surjective (projection h) (proj_surj h)

private theorem colength_step (I : Ideal R) (g : R) (hg : g ∉ I)
    (hm : ∀ r ∈ maximalIdeal R, r*g ∈ I)
    (hfin : Module.length R (R ⧸ I) ≠ ⊤) :
    colength I = colength (I ⊔ Ideal.span {g}) + 1 := by
  let J := I ⊔ Ideal.span {g}
  have h : I ≤ J := le_sup_left
  have he : Function.Exact (lift I g hm) (projection h) := by
    intro x
    obtain ⟨r,rfl⟩ := I.mkQ_surjective x
    change J.mkQ r = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hr
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨(maximalIdeal R).mkQ c,?_⟩
      change I.mkQ (c*g) = I.mkQ (a+c*g)
      rw [map_add,show I.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha,zero_add]
    · rintro ⟨z,hz⟩
      obtain ⟨a,rfl⟩ := (maximalIdeal R).mkQ_surjective z
      have hz' := congrArg (projection h) hz
      change J.mkQ (a*g) = J.mkQ r at hz'
      apply (Submodule.Quotient.mk_eq_zero J).mp
      change J.mkQ r = 0
      rw [← hz']
      exact (Submodule.Quotient.mk_eq_zero J).mpr
        (Ideal.mul_mem_left J a ((show Ideal.span {g} ≤ I ⊔ Ideal.span {g} from le_sup_right) (Ideal.subset_span (Set.mem_singleton g))))
  have h₁ : Module.length R (R ⧸ maximalIdeal R) = 1 :=
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩)
  change colength I = colength J + 1
  have hn := lt_top_iff_ne_top.mp ((length_le h).trans_lt (lt_top_iff_ne_top.mpr hfin))
  unfold colength
  rw [Module.length_eq_add_of_exact _ _ (lift_injective I g hg hm) (proj_surj h) he,
    h₁,add_comm,ENat.toNat_add hn ENat.one_ne_top,ENat.toNat_one]

private theorem rank_step (V : E →ₗ[k] R) (W : Set (R ⧸ maximalIdeal R))
    (I : Ideal R) (g : R) (hg : g ∉ I)
    (hm : ∀ r ∈ maximalIdeal R, r*g ∈ I)
    (hl : ∀ w ∈ W, ∃ r : R, (maximalIdeal R).mkQ r = w ∧ r*g ∈ LinearMap.range V) :
    rank V (I ⊔ Ideal.span {g}) + finrank k (Submodule.span k W) ≤ rank V I := by
  let J := I ⊔ Ideal.span {g}
  have h : I ≤ J := le_sup_left
  let p := (I.mkQ.restrictScalars k).comp V
  let p' := (J.mkQ.restrictScalars k).comp V
  let T := (lift I g hm).restrictScalars k
  let U := Submodule.span k W
  let q := ((projection h).restrictScalars k).comp (LinearMap.range p).subtype
  have hr : LinearMap.range q = LinearMap.range p' := by
    ext x
    constructor
    · rintro ⟨⟨_,v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨⟨_,v,rfl⟩,rfl⟩
  have hi : U ≤ (LinearMap.range p).comap T := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨r,rfl,v,hv⟩ := hl w hw
    refine ⟨v,?_⟩
    change I.mkQ (V v) = I.mkQ (r*g)
    rw [hv]
  let i : U →ₗ[k] LinearMap.range p := (T.comp U.subtype).codRestrict _ (fun u => hi u.property)
  have hinj : Function.Injective i := fun _ _ e =>
    Subtype.ext (lift_injective I g hg hm (congrArg Subtype.val e))
  have hker : LinearMap.range i ≤ LinearMap.ker q := by
    rintro _ ⟨w,rfl⟩
    change projection h (lift I g hm w.val) = 0
    obtain ⟨r,hr⟩ := (maximalIdeal R).mkQ_surjective w.val
    rw [← hr]
    change J.mkQ (r*g) = 0
    exact (Submodule.Quotient.mk_eq_zero J).mpr
      (Ideal.mul_mem_left J r ((show Ideal.span {g} ≤ I ⊔ Ideal.span {g} from le_sup_right) (Ideal.subset_span (Set.mem_singleton g))))
  have hl' := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hinj] at hl'
  have he := q.finrank_range_add_finrank_ker
  rw [hr] at he
  exact (Nat.add_le_add_left hl' _).trans he.le

theorem layer [IsNoetherianRing R] (V : E →ₗ[k] R) (W : Set (R ⧸ maximalIdeal R))
    (I J : Ideal R) (hi : I ≤ J) (hfin : Module.length R (R ⧸ I) ≠ ⊤)
    (hl : ∀ K : Ideal R, I ≤ K → K < J → ∃ g ∈ J, g ∉ K ∧
      (∀ r ∈ maximalIdeal R, r*g ∈ K) ∧
      (∀ w ∈ W, ∃ r : R, (maximalIdeal R).mkQ r = w ∧ r*g ∈ LinearMap.range V)) :
    rank V J + finrank k (Submodule.span k W) * (colength I - colength J) ≤ rank V I := by
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
  induction I using hw.induction with
  | h I ih =>
    by_cases h : I = J
    · simp [h]
    obtain ⟨g,hg,hg',hm,hl'⟩ := hl I le_rfl (lt_of_le_of_ne hi h)
    let K := I ⊔ Ideal.span {g}
    have hik : I < K := lt_of_le_not_ge le_sup_left
      (fun h' => hg' (h' ((show Ideal.span {g} ≤ I ⊔ Ideal.span {g} from le_sup_right) (Ideal.subset_span (Set.mem_singleton g)))))
    have hkj : K ≤ J := sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
    have hk := lt_top_iff_ne_top.mp ((length_le hik.le).trans_lt (lt_top_iff_ne_top.mpr hfin))
    have h' := ih K hik hkj hk (fun T hT => hl T (hik.le.trans hT))
    have he : colength I = colength K + 1 := colength_step I g hg' hm hfin
    have hr : rank V K + finrank k (Submodule.span k W) ≤ rank V I :=
      rank_step V W I g hg' hm hl'
    have hle : colength J ≤ colength K := ENat.toNat_le_toNat (length_le hkj) hk
    rw [he,show colength K + 1 - colength J = colength K - colength J + 1 by omega,
      Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
    exact (Nat.add_le_add_right h' _).trans hr

end BCHM.Bounded.Loss
end
end

/-! A finite list of local coefficients suffices at every level of a
primary-ideal filtration. Multiplication by these coefficients and by
products of the original jets presents all socle directions needed in
the preceding estimate. -/
@[expose] public section
noncomputable section
open IsLocalRing Submodule Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [AddCommGroup E] [Module k E] [Module.Finite k E] [IsNoetherianRing R]

theorem span_pow (s : Set R) (d : ℕ) :
    Ideal.span (s ^ d) = (Ideal.span s)^d := by
  induction d with
  | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Ideal.span_singleton_eq_top.mpr isUnit_one
  | succ d ih => rw [pow_succ,pow_succ,← Ideal.span_mul_span,ih]

theorem directions (S : Set R) (c : ℕ) (hc : maximalIdeal R ^ c ≤ Ideal.span S) :
    ∃ T : Set R, T.Finite ∧ ∀ n : ℕ, ∀ K : Ideal R,
      (Ideal.span S)^(n+1) ≤ K → K < (Ideal.span S)^n →
      ∃ g ∈ T * S^n, g ∉ K ∧ ∀ r ∈ maximalIdeal R, r*g ∈ K := by
  obtain ⟨M,hM⟩ := IsNoetherian.noetherian (maximalIdeal R)
  let m := maximalIdeal R
  let I := Ideal.span S
  let T := ⋃ i ∈ Finset.range c, (M : Set R)^i
  have ht (n : ℕ) : ((M : Set R)^n).Finite := by
    induction n with
    | zero => rw [pow_zero]; exact Set.finite_one
    | succ n ih => rw [pow_succ]; exact ih.mul M.finite_toSet
  refine ⟨T,(Finset.finite_toSet (Finset.range c)).biUnion (fun i _ => ht i),?_⟩
  intro n K hi hk
  have h : ∃ i : ℕ, m^i * I^n ≤ K := ⟨c,(Ideal.mul_mono_left hc).trans
    (by rw [← pow_succ']; exact hi)⟩
  let i := Nat.find h
  have hi' : m^i * I^n ≤ K := Nat.find_spec h
  have hic : i ≤ c := Nat.find_min' h ((Ideal.mul_mono_left hc).trans
    (by rw [← pow_succ']; exact hi))
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,pow_zero,one_mul] at hi'
    exact hk.not_ge hi')
  have hne : ¬m^(i-1)*I^n ≤ K := Nat.find_min h (Nat.sub_lt hi0 one_pos)
  have he (j : ℕ) : m^j*I^n = Ideal.span ((M : Set R)^j*S^n) := by
    rw [← Ideal.span_mul_span,span_pow,span_pow,show Ideal.span (M : Set R) = m from hM]
  rw [he,Ideal.span_le] at hne
  obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp hne
  obtain ⟨u,hu,v,hv,huv⟩ := Set.mem_mul.mp hg
  refine ⟨g,Set.mem_mul.mpr ⟨u,Set.mem_iUnion₂.mpr
    ⟨i-1,Finset.mem_range.mpr (by omega),hu⟩,v,hv,huv⟩,hg',fun r hr => ?_⟩
  apply hi'
  rw [show i = i-1+1 by omega,pow_succ',mul_assoc,he]
  exact Ideal.mul_mem_mul hr (Ideal.subset_span hg)

theorem finite_power (S : Set R) (c : ℕ) (hc : maximalIdeal R ^ c ≤ Ideal.span S)
    (n : ℕ) : Module.length R (R ⧸ (Ideal.span S)^n) ≠ ⊤ := by
  exact lt_top_iff_ne_top.mp ((length_le (Ideal.pow_right_mono hc n)).trans_lt
    (lt_top_iff_ne_top.mpr (by
      rw [← pow_mul]
      exact Module.length_ne_top_iff.mpr (Session1.jet_finite_length R _))))

theorem filtered (V : E →ₗ[k] R) (W : ℕ → Set (R ⧸ maximalIdeal R))
    (S : Set R) (c : ℕ) (hc : maximalIdeal R ^ c ≤ Ideal.span S)
    (T : Set R) (hT : ∀ n : ℕ, ∀ K : Ideal R,
      (Ideal.span S)^(n+1) ≤ K → K < (Ideal.span S)^n →
      ∃ g ∈ T * S^n, g ∉ K ∧ ∀ r ∈ maximalIdeal R, r*g ∈ K)
    (N : ℕ) (hV : ∀ i < N, ∀ t ∈ T, ∀ a ∈ S^i, ∀ w ∈ W i,
      ∃ r : R, (maximalIdeal R).mkQ r = w ∧ r*(t*a) ∈ LinearMap.range V) :
    (∑ i ∈ Finset.range N, finrank k (Submodule.span k (W i)) *
      (colength ((Ideal.span S)^(i+1)) - colength ((Ideal.span S)^i))) ≤
      rank V ((Ideal.span S)^N) := by
  let I := Ideal.span S
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := layer V (W N) (I^(N+1)) (I^N) (Ideal.pow_le_pow_right (Nat.le_succ _))
      (finite_power S c hc _) (by
        intro K hi hk
        obtain ⟨g,hg,hg',hm⟩ := hT N K hi hk
        obtain ⟨t,ht,a,ha,rfl⟩ := Set.mem_mul.mp hg
        have ha' : a ∈ I^N := by rw [show I^N = _ from (span_pow S N).symm]; exact Ideal.subset_span ha
        exact ⟨_,Ideal.mul_mem_left _ t ha',hg',hm,hV N (Nat.lt_succ_self _) t ht a ha⟩)
    exact (Nat.add_le_add_right (ih (fun i hi => hV i (Nat.lt_succ_of_lt hi))) _).trans hstep

end BCHM.Bounded.Loss
end
end

/-! At the generic point of a component of a base locus, the germs of
the sections generate a primary ideal. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {L D : Divisor X} {x y : X.S} {s t : X.F}
    {m a : ℕ}
attribute [local instance] Variety.scalars

theorem power_equation (ht : LocalEquation D y t) (n : ℕ) :
    LocalEquation (n • D) y (t^n) := by
  obtain ⟨U,hU,ht,h⟩ := ht
  exact ⟨U,hU,pow_ne_zero _ ht,fun P hP => by simp [ord,h P hP,nsmul_eq_mul]⟩

theorem gen_nat : GeneratesAt (m • L) 1 s y ↔ GeneratesAt L m s y := by
  simp only [GeneratesAt,Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul]

theorem from_eqn (ht : Equation D y t) : LocalEquation D y t :=
  ⟨ht.2.choose,ht.2.choose_spec.1,ht.1,ht.2.choose_spec.2⟩

theorem gen_unit (hn : IsNormal X.S) (ht : LocalEquation D y t) (hg : GeneratesAt D 1 s y) :
    ∃ u : X.S.presheaf.stalk y, IsUnit u ∧ algebraMap _ X.S.functionField u = t*s := by
  obtain ⟨hs,U,hU,h⟩ := hg
  have hs' : LocalEquation D y s⁻¹ := by
    refine ⟨U,hU,inv_ne_zero hs,fun P hP => ?_⟩
    have h₁ := h P hP
    rw [Nat.cast_one,one_mul] at h₁
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h₁
  simpa only [div_inv_eq_mul] using Session1.ratio_unit hn ht hs'

def germs (y : X.S) (V : Set X.F) (t : X.F) : Set (X.S.presheaf.stalk y) :=
  {u | ∃ s ∈ V, algebraMap _ X.S.functionField u = t*s}

theorem vanishing (hn : IsNormal X.S) (ht : LocalEquation (m • L) y t)
    (hv : Vanishes L m s y a) (z : X.S.presheaf.stalk y)
    (hz : algebraMap _ X.S.functionField z = t*s) : z ∈ maximalIdeal _ ^ a := by
  obtain ⟨u,hu,w,hw,he⟩ := hv
  obtain ⟨v,_,hv⟩ := Session1.ratio_unit hn ht (from_eqn hu)
  have heq : z = v*w := by
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    rw [hz,map_mul,hv,he,← mul_assoc,div_mul_cancel₀ _ hu.1]
  exact heq ▸ Ideal.mul_mem_left _ v hw

theorem primary (hn : IsNormal X.S) (ht : LocalEquation (m • L) y t)
    (V : Set X.F) (hv : V ⊆ complete L m)
    (hy : componentAt {z | ∀ s ∈ V, ¬ GeneratesAt L m s z} x y) :
    ∃ c : ℕ, maximalIdeal (X.S.presheaf.stalk y)^c ≤ Ideal.span (germs y V t) := by
  let R := X.S.presheaf.stalk y
  let I := Ideal.span (germs y V t)
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  intro P hP
  let p : PrimeSpectrum R := ⟨P,hP.2⟩
  let f := X.S.fromSpecStalk y
  let z := f p
  have hy' : f (closedPoint R) = y := Scheme.fromSpecStalk_closedPoint
  have hz : z ⤳ y := by
    have h : p ⤳ closedPoint R := (PrimeSpectrum.le_iff_specializes _ _).mp
      (le_maximalIdeal hP.2.ne_top)
    exact hy' ▸ h.map f.continuous
  have hz' : y = z := by
    refine hy.2.2 z (closure_minimal (Set.singleton_subset_iff.mpr
      (specializes_iff_mem_closure.mp hz)) isClosed_closure) ?_
    intro w hw s hs hg
    have hzw := specializes_iff_mem_closure.mpr hw
    have hg' : GeneratesAt (m • L) 1 s z := by
      obtain ⟨hs,U,hU,h⟩ := gen_nat.mpr hg
      exact ⟨hs,U,hzw.mem_open U.isOpen hU,h⟩
    have ht' : LocalEquation (m • L) z t := by
      obtain ⟨U,hU,h⟩ := ht
      exact ⟨U,hz.mem_open U.isOpen hU,h⟩
    obtain ⟨u,hu,heu⟩ := gen_unit hn ht' hg'
    obtain ⟨r,hr⟩ := Pairing.section_germ hn ht
      (show s ∈ complete (m • L) 1 by rw [nsmul_complete]; exact hv hs)
    have hr' : r ∈ P := hP.1 (Ideal.subset_span ⟨s,hs,hr⟩)
    let π := X.S.presheaf.stalkSpecializes hz
    let q := closedPoint (X.S.presheaf.stalk z)
    have hq : p = Spec.map π q := by
      apply f.injective
      change z = (Spec.map (X.S.presheaf.stalkSpecializes hz) ≫ X.S.fromSpecStalk y) q
      rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact Scheme.fromSpecStalk_closedPoint.symm
    have hmem : r ∈ p.asIdeal := hr'
    rw [hq] at hmem
    have he : π r = u := by
      apply FaithfulSMul.algebraMap_injective _ X.S.functionField
      rw [heu,← hr]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes z) hz)) r
    exact (notMem_maximalIdeal.mpr hu) (he ▸ (show π r ∈ maximalIdeal _ from hmem))
  have h : closedPoint R = p := f.injective (hy'.trans hz')
  exact (congrArg PrimeSpectrum.asIdeal h).le

theorem powers (hn : IsNormal X.S) (ht : LocalEquation (m • L) y t)
    (V : Set X.F) (hv : V ⊆ complete L m)
    (hy : componentAt {z | ∀ s ∈ V, ¬ GeneratesAt L m s z} x y)
    (ho : ∀ s ∈ V, Vanishes L m s y a) :
    Ideal.span (germs y V t) ≤ maximalIdeal _ ^ max a 1 := by
  apply Ideal.span_le.mpr
  rintro u ⟨s,hs,hu⟩
  rcases le_total a 1 with h|h
  · rw [max_eq_right h,pow_one]
    by_contra hu'
    exact hy.2.1 (subset_closure rfl) s hs (gen_nat.mp
      (Pairing.unit_generates ht u (notMem_maximalIdeal.mp hu') hu))
  rw [max_eq_left h]
  exact vanishing hn ht (ho s hs) u hu

end BCHM.Bounded.Loss
end
end

/-! Clearing any fixed finite set of germ denominators away from a chosen point. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Loss
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {L H D : Divisor X} {y : X.S}
    {n : ℕ} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

theorem embedding_of_ample (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AbsoluteAmple L) : ∃ (n : ℕ) (D : Divisor X) (s : Fin n → X.F), Embedding D s := by
  obtain ⟨Y,π,hY,_,_,_,_,h,_⟩ := ha
  obtain ⟨_,_,hc,n,s,hs⟩ := BB.veryAmplePower hn hp (BB.affinePower hY (h 0).2)
  exact ⟨n,_,s,hc,hs⟩

private theorem frame_of_gen {t : X.F} (hg : GeneratesAt H 1 t y) :
    LocalEquation H y t⁻¹ := by
  obtain ⟨ht,U,hU,h⟩ := hg
  refine ⟨U,hU,inv_ne_zero ht,fun P hP => ?_⟩
  have h' := h P hP
  rw [Nat.cast_one,one_mul] at h'
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_right h'

theorem clear_one (hn : IsNormal X.S) (he : Embedding H s) (r : X.S.presheaf.stalk y) :
    ∃ (D : Divisor X) (w : X.F), Cartier D ∧ w ∈ complete D 1 ∧ GeneratesAt D 1 w y ∧
      w * algebraMap _ X.S.functionField r ∈ complete D 1 := by
  obtain ⟨i,hi⟩ := he.2.2.1 y
  obtain ⟨U,hU,hA,hg,h⟩ := he.2.2.2 i
  let R := X.S.presheaf.stalk y
  let ι := algebraMap R X.S.functionField
  let f := X.S.germToFunctionField U
  let z := fun j => s j / s i
  have hxU := (hg y).mpr hi
  let v : U := ⟨y,hxU⟩
  let γ := X.S.presheaf.germ U y hxU
  have hγ (t : Γ(X.S,U)) : ι (γ t) = f t := X.S.algebraMap_germ_eq_germToFunctionField hxU _
  have hpoly (t : Γ(X.S,U)) : ∀ᶠ m : ℕ in atTop, (s i)^m * ι (γ t) ∈ complete (m • H) 1 := by
    have ht : f t ∈ Algebra.adjoin k (Set.range z) := (Set.ext_iff.mp h _).mp ⟨t,rfl⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at ht
    obtain ⟨P,hP⟩ := ht
    filter_upwards [eventually_ge_atTop P.totalDegree] with m hm
    rw [hγ,← hP]
    exact bounded_eval hn he i z (fun j => ⟨j,rfl⟩) m _ hm
  let := X.S.presheaf.algebra_section_stalk v
  have := hA.isLocalization_stalk v
  obtain ⟨⟨a,c⟩,hr⟩ := IsLocalization.surj (hA.primeIdealOf v).asIdeal.primeCompl r
  have hc : IsUnit (γ c.val) := IsLocalization.map_units R c
  change r * γ c.val = γ a at hr
  obtain ⟨m,h₁,h₂⟩ := ((hpoly c.val).and (hpoly a)).exists
  refine ⟨_,_,Generation.cartier_nat he.1 m,h₁,Pairing.unit_generates
    (power_equation (frame_of_gen hi) m) _ hc ?_,?_⟩
  · rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hi.1)]
  · change (s i)^m * ι (γ c.val) * ι r ∈ _
    rw [mul_assoc,mul_comm (ι (γ c.val)),← map_mul,hr]
    exact h₂

theorem clear_finite (hn : IsNormal X.S) (he : Embedding H s)
    (T : Set (X.S.presheaf.stalk y)) (hT : T.Finite) :
    ∃ (D : Divisor X) (w : X.F), Cartier D ∧ w ∈ complete D 1 ∧ GeneratesAt D 1 w y ∧
      ∀ r ∈ T, w * algebraMap _ X.S.functionField r ∈ complete D 1 := by
  induction T,hT using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i,hi⟩ := he.2.2.1 y
    exact ⟨H,_,he.1,(he.2.1 i).2,hi,by simp⟩
  | @insert r T hr hT ih =>
    obtain ⟨D,w,hD,hw,hg,h⟩ := ih
    obtain ⟨E,z,hE,hz,hg',h'⟩ := clear_one hn he r
    refine ⟨_,_,Session1.cartier_add hD hE,multiply hw hz,
      (ProductChart.gen_mul hg.1 hg'.1 hw hz y).mpr ⟨hg,hg'⟩,?_⟩
    rintro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · rw [mul_assoc]; exact multiply hw h'
    rw [mul_right_comm]; exact multiply (h a ha) hz

theorem clear_ample (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AbsoluteAmple L) (N : ℕ) (hN : 0 < N) (hd : Cartier (N • L))
    (T : Set (X.S.presheaf.stalk y)) (hT : T.Finite) :
    ∃ (b : ℕ) (w : X.F), GeneratesAt ((b+1) • N • L) 1 w y ∧
      ∀ r ∈ T, w * algebraMap _ X.S.functionField r ∈ complete ((b+1) • N • L) 1 := by
  obtain ⟨n,H,s,he⟩ := embedding_of_ample hn hp ha
  obtain ⟨D,w,hD,hw,hg,h⟩ := clear_finite hn he T hT
  have ha' : AbsoluteAmple (N • L) := by
    obtain ⟨Y,π,hY,hp,n,c,A,h,hA⟩ := ha
    refine ⟨Y,π,hY,hp,n,fun i => N*c i,A,fun i =>
      ⟨mul_pos (Nat.cast_pos.mpr hN) (h i).1,(h i).2⟩,?_⟩
    rw [hA,← Nat.cast_smul_eq_nsmul ℝ,Finset.smul_sum]
    simp_rw [mul_smul]
  let F := fun q : ℕ => q • N • L - D
  have hF (q) : Cartier (F q) :=
    Generation.cartier_sub (Generation.cartier_nat hd q) hD
  have hB (q : ℕ) (P : Prime X) :
      |F q P - q*(N • L) P| ≤ (D ⊔ -D) P := by
    unfold F
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,
      sub_right_comm,sub_self,zero_sub,abs_neg,Finsupp.sup_apply,Finsupp.neg_apply,abs_eq_max_neg]
  obtain ⟨b,hb,hb'⟩ := ((Generation.ample_shift hn ha' F hF _ hB).and (eventually_gt_atTop 0)).exists
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
  obtain ⟨z,hz,hz'⟩ := hb y
  refine ⟨a,z*w,?_,fun r hr => ?_⟩
  · simpa only [F,sub_add_cancel] using (ProductChart.gen_mul hz'.1 hg.1 hz hw y).mpr ⟨hz',hg⟩
  · rw [mul_assoc]
    simpa only [F,sub_add_cancel] using multiply hz (h r hr)

end BCHM.Bounded.Loss
end
end

/-! Grouping the jets into blocks compatible with a chosen Cartier index
of the restricted degree. The change of local equation is a unit. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {L D : Divisor X} {x y : X.S} {t u : X.F}
    {m h a : ℕ} {V : Set X.F}
attribute [local instance] Variety.scalars

theorem products_pow {F : Type u} [Field F] (V : Set F) (n : ℕ) : products V n = V^n := by
  induction n with
  | zero =>
    ext x
    simp [products]
  | succ n ih =>
    rw [pow_succ',← ih]
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine Set.mem_mul.mpr ⟨_,hs 0,_,⟨fun i => s i.succ,fun i => hs _,rfl⟩,?_⟩
      rw [Fin.prod_univ_succ]
    · intro hx
      obtain ⟨a,ha,b,⟨s,hs,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
      refine ⟨Fin.cons a s,fun i => Fin.cases (by simpa using ha)
        (fun j => by simpa using hs j) i,?_⟩
      simp [Fin.prod_univ_succ]

theorem sections_pow (hv : V ⊆ complete D 1) (n : ℕ) :
    V^n ⊆ complete (n • D) 1 := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,Set.mem_one] at hx
    rw [hx,zero_smul]
    exact Or.inr fun P _ => by simp [ord]
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    exact multiply (ih ha) (hv hb)

theorem germs_pow (hn : IsNormal X.S) (ht : LocalEquation D y t)
    (hv : V ⊆ complete D 1) (n : ℕ) :
    germs y (V^n) (t^n) = (germs y V t)^n := by
  let ι := algebraMap (X.S.presheaf.stalk y) X.S.functionField
  have hi : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  induction n with
  | zero =>
    ext a
    simp only [pow_zero,germs,Set.mem_setOf_eq,Set.mem_one,one_mul]
    exact ⟨fun ⟨_,h,e⟩ => hi (e.trans (h.trans (map_one _).symm)),fun e =>
      ⟨1,rfl,by rw [e,map_one]⟩⟩
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,← ih]
    ext a
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨s,hs,r,hr,rfl⟩ := Set.mem_mul.mp hz
      obtain ⟨b,hb⟩ := Pairing.section_germ hn (power_equation ht n) (sections_pow hv n hs)
      obtain ⟨c,hc⟩ := Pairing.section_germ hn ht (hv hr)
      refine Set.mem_mul.mpr ⟨b,⟨s,hs,hb⟩,c,⟨r,hr,hc⟩,hi ?_⟩
      unfold ι
      rw [map_mul,hb,hc,he]
      ring
    · intro ha
      obtain ⟨b,⟨s,hs,hb⟩,c,⟨r,hr,hc⟩,rfl⟩ := Set.mem_mul.mp ha
      refine ⟨_,Set.mem_mul.mpr ⟨s,hs,r,hr,rfl⟩,?_⟩
      rw [map_mul,hb,hc]
      ring

private theorem change_frame (hn : IsNormal X.S) (ht : LocalEquation D y t)
    (hu : LocalEquation D y u) (hv : V ⊆ complete D 1) :
    Ideal.span (germs y V t) ≤ Ideal.span (germs y V u) := by
  obtain ⟨v,_,he⟩ := Session1.ratio_unit hn ht hu
  have hu0 : u ≠ 0 := by obtain ⟨_,_,h,_⟩ := hu; exact h
  apply Ideal.span_le.mpr
  rintro z ⟨s,hs,hz⟩
  obtain ⟨w,hw⟩ := Pairing.section_germ hn hu (hv hs)
  have heq : z = v*w := by
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    rw [hz,map_mul,he,hw,← mul_assoc,div_mul_cancel₀ _ hu0]
  rw [heq]
  exact Ideal.mul_mem_left _ v (Ideal.subset_span ⟨s,hs,hw⟩)

theorem block (hn : IsNormal X.S) (hc : Cartier (m • L)) (ht : LocalEquation (h • L) y t)
    (hv : V ⊆ complete L m)
    (hy : componentAt {z | ∀ s ∈ V, ¬ GeneratesAt L m s z} x y)
    (ho : ∀ s ∈ V, Vanishes L m s y a) :
    let I := Ideal.span (germs y (V^h) (t^m))
    (∃ c : ℕ, maximalIdeal (X.S.presheaf.stalk y)^c ≤ I) ∧
      I ≤ maximalIdeal _ ^ (max a 1*h) := by
  obtain ⟨e,he⟩ := Session1.frames_of_cartier hc y
  have hv' : V ⊆ complete (m • L) 1 := by rwa [nsmul_complete]
  have ht' : LocalEquation (h • m • L) y (t^m) := by
    rw [smul_comm]; exact power_equation ht m
  have hi : Ideal.span (germs y (V^h) (t^m)) = (Ideal.span (germs y V e))^h := by
    rw [← span_pow,← germs_pow hn he hv']
    exact le_antisymm (change_frame hn ht' (power_equation he h) (sections_pow hv' h))
      (change_frame hn (power_equation he h) ht' (sections_pow hv' h))
  obtain ⟨c,hc⟩ := primary hn he V hv hy
  dsimp only
  rw [hi]
  refine ⟨⟨c*h,by rw [pow_mul]; exact Ideal.pow_right_mono hc _⟩,?_⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono (powers hn he V hv hy ho) _

end BCHM.Bounded.Loss
end
end

/-! Evaluating the complete system and its subsystem of products in the
same local frame, normalized by one fixed pole-clearing section. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
open GrowthBound Module Submodule
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {y : X.S} {t : X.F}
    {n : ℕ} {V : Set X.F}
attribute [local instance] Variety.scalars

private theorem rank_ker {E : Type u} [AddCommGroup E] [Module k E] [Module.Finite k E]
    {R : Type u} [CommRing R] [Algebra k R]
    (V : E →ₗ[k] R) (I : Ideal R)
    {A : Type u} [AddCommGroup A] [Module k A] (f : A →ₗ[k] E) (hf : Function.Injective f)
    (h : ∀ x, V (f x) ∈ I) :
    finrank k A + rank V I ≤ finrank k E := by
  let p := (I.mkQ.restrictScalars k).comp V
  have hker : LinearMap.range f ≤ LinearMap.ker p := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x)
  have hle := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hf] at hle
  rw [add_comm]
  exact (Nat.add_le_add_left hle _).trans p.finrank_range_add_finrank_ker.le

theorem evaluation (hn : IsNormal X.S) (ht : LocalEquation H y t)
    (hv : V ⊆ complete H 1) (s : ℕ) (w : X.F) (hw : GeneratesAt ((s+1) • H) 1 w y)
    (N b : ℕ) [Module.Finite k (span k (complete ((N+b+s) • H) 1))] :
    letI := stalkScalar X y
    let S := germs y V t
    let n := N+b+s
    ∃ F : (span k (complete (n • H) 1)) →ₗ[k] (X.S.presheaf.stalk y),
      finrank k (span k (V^n)) + rank F (Ideal.span S ^ N) ≤
        finrank k (span k (complete (n • H) 1)) ∧
      ∀ i < N, ∀ r : X.S.presheaf.stalk y, w * algebraMap _ X.S.functionField r ∈
        complete ((s+1) • H) 1 → ∀ a ∈ S^i, ∀ c : X.S.presheaf.stalk y,
        (∃ z ∈ complete ((N-1-i+b) • H) 1,
          algebraMap _ X.S.functionField c = z * t^(N-1-i+b)) →
        c * (r*a) ∈ LinearMap.range F := by
  letI := stalkScalar X y
  let ι := stalkInclusion X y
  have hi : Function.Injective ι := FaithfulSMul.algebraMap_injective _ X.S.functionField
  obtain ⟨g,hg⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨u,hu,he⟩ := gen_unit hn (power_equation ht (s+1)) hw
  obtain ⟨l,hl⟩ := hu.exists_left_inv
  have hl' : ι l * (t^(s+1)*w) = 1 := by
    change ι u = _ at he
    rw [← he,← map_mul,hl,map_one]
  let n := N+b+s
  let S := germs y V t
  let A := span k (complete (n • H) 1)
  let B := span k (V^n)
  let M := ι l * t^n
  let F : A →ₗ[k] X.S.presheaf.stalk y :=
    g.comp ((LinearMap.mulLeft k M).comp A.subtype)
  have hF (z : A) (c : X.S.presheaf.stalk y) (hc : ι c = M*z.val) : F z = c := by
    change g (M*z.val) = c
    rw [← hc]
    exact DFunLike.congr_fun hg c
  refine ⟨F,?_,?_⟩
  · have h : B ≤ A := Submodule.span_mono (sections_pow hv n)
    refine rank_ker F _ (Submodule.inclusion h) (Submodule.inclusion_injective _) ?_
    intro z
    change g (M*z.val) ∈ _
    have hz := z.property
    generalize z.val = a at hz ⊢
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,ha⟩ := Pairing.section_germ hn (power_equation ht n) (sections_pow hv n hz)
      have ha' : a ∈ germs y (V^n) (t^n) := ⟨z,hz,ha⟩
      rw [germs_pow hn ht hv] at ha'
      have hle : a ∈ Ideal.span S ^ N :=
        Ideal.pow_le_pow_right (show N ≤ n by unfold n; omega)
          (by rw [← span_pow]; exact Ideal.subset_span ha')
      have heq : g (M*z) = l*a := by
        change ι a = _ at ha
        unfold M
        rw [mul_assoc,← ha,← map_mul]
        exact DFunLike.congr_fun hg _
      rw [heq]
      exact Ideal.mul_mem_left _ _ hle
    | zero => rw [mul_zero,map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add,map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm,map_smul]
      exact (Ideal.span S ^ N).restrictScalars k |>.smul_mem c hx
  · intro i hi r hr a ha c hc
    obtain ⟨z,hz,hc⟩ := hc
    have h' : a ∈ germs y (V^i) (t^i) := by rw [germs_pow hn ht hv]; exact ha
    obtain ⟨v,hv',ha'⟩ := h'
    let j := N-1-i+b
    have hn' : n = s+1+i+j := by unfold n j; omega
    have hvz : w*ι r*v*z ∈ complete (n • H) 1 := by
      rw [hn',add_smul,add_smul]
      exact multiply (multiply hr (sections_pow hv i hv')) hz
    refine ⟨⟨_,subset_span hvz⟩, hF _ _ ?_⟩
    change ι c = z*t^j at hc
    change ι a = _ at ha'
    change ι (c*(r*a)) = M*(w*ι r*v*z)
    rw [map_mul,map_mul,hc,ha']
    unfold M
    rw [hn',pow_add t (s+1+i) j,pow_add t (s+1) i]
    calc
      _ = (ι l * (t^(s+1)*w))*(z*t^j * (ι r * (t^i*v))) := by rw [hl',one_mul]
      _ = _ := by ring

end BCHM.Bounded.Loss
end
end

/-! Comparing the local primary-ideal filtration with the two asymptotic
degrees. A common Cartier block allows each layer to use the same frame
for the degree of the component. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Loss
open GrowthBound Module Submodule
variable {k : Type u} [Field k] {X : Variety k} {y : X.S}
    {d f a : ℕ}
attribute [local instance] Variety.scalars

theorem codimension (hd : topologicalKrullDim X.S = d)
    (hf : topologicalKrullDim (closure ({y} : Set X.S)) = f) :
    f ≤ d ∧ ringKrullDim (X.S.presheaf.stalk y) = (↑(d-f : ℕ) : WithBot ℕ∞) := by
  have := X.locallyFiniteType
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec y,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec y,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec y,hf,
    ringKrullDim_stalk_eq_coheight] at hd
  rw [ringKrullDim_stalk_eq_coheight]
  have he : (f : ℕ∞) + Order.coheight y = (d : ℕ∞) := WithBot.coe_injective hd
  have htop : Order.coheight y ≠ ⊤ := by
    intro h
    rw [h,add_top] at he
    exact ENat.coe_ne_top _ he.symm
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn,← Nat.cast_add,ENat.natCast_inj] at he
  rw [← hn,← he,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,rfl⟩

theorem local_cost {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hd : ringKrullDim R = d) (S : Set R) (c : ℕ) (hc : maximalIdeal R ^ c ≤ Ideal.span S)
    (ha : 0 < a) (hS : Ideal.span S ≤ maximalIdeal R ^ a) :
    ∃ F : ℕ → ℕ, ∃ C : ℝ, (a:ℝ)^d ≤ C ∧ Growth F d C ∧
      ∀ n, F n ≤ colength (Ideal.span S ^ (n+1)) := by
  obtain ⟨v,hv,hgr⟩ := Jets.samuel R hd
  refine ⟨_,_,?_,growth_scale hgr a ha,fun n => ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hv (show 0 ≤ (a:ℝ)^d by positivity)
  refine ENat.toNat_le_toNat (length_le ?_) (finite_power S c hc (n+1))
  refine (Ideal.pow_right_mono hS (n+1)).trans ?_
  rw [← pow_mul,Nat.mul_succ,Nat.mul_comm a]
  exact Ideal.pow_le_pow_right (Nat.add_le_add_left ha _)

private theorem rescale (h m a d f : ℕ) (v V D C : ℝ) (hh : 0 < h)
    (hfd : f ≤ d) (hv : 0 ≤ (h:ℝ)^f*v) (hc : ((max a 1*h:ℕ):ℝ)^(d-f) ≤ C)
    (hle : C*((m:ℝ)^f*((h:ℝ)^f*v)) ≤ ((m*h:ℕ):ℝ)^d*V - (h:ℝ)^d*D) :
    (m:ℝ)^f * v * (a:ℝ)^(d-f) ≤ (m:ℝ)^d*V-D := by
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^d by positivity)
  have h₁ : ((a*h:ℕ):ℝ)^(d-f) ≤ C := (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.mul_le_mul_right h (le_max_left a 1))) _).trans hc
  have h₂ := (mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (show 0 ≤ (m:ℝ)^f by positivity) hv)).trans hle
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow] at h₂
  conv_lhs => lhs; rw [show d = d-f+f by omega,pow_add]
  linarith only [h₂]

theorem multiplicity (L : Divisor X) (x y : X.S)
    (hp : IsHProjective X.toSpec) (hn : IsNormal X.S)
    (hd : topologicalKrullDim X.S = d) (hf : topologicalKrullDim (closure ({y} : Set X.S)) = f)
    (ha : AbsoluteAmple L) (t m a : ℕ) (hm : 0 < m) (hc : Cartier (m • L))
    (V D v : ℝ) (hv : Volume L d V) (hcdeg : DegreeAt L y f v)
    (hdeg : MovingDegree X (jets L x t m) d D)
    (hy : componentAt {z | ∀ s ∈ jets L x t m, ¬ GeneratesAt L m s z} x y)
    (ho : ∀ s ∈ jets L x t m, Vanishes L m s y a) :
    (m : ℝ)^f * v * (a : ℝ)^(d-f) ≤ (m : ℝ)^d * V - D := by
  obtain ⟨hfd,hδ⟩ := codimension hd hf
  letI := stalkScalar X y
  let R := X.S.presheaf.stalk y
  obtain ⟨h,t₀,hh,_,ht,hres⟩ := hcdeg
  let J := jets L x t m
  let B := m*h
  let H := B • L
  let Z := J^h
  let e := t₀^m
  let S := germs y Z e
  let I := Ideal.span S
  let W : ℕ → Set (R ⧸ maximalIdeal R) := fun j => restrictions L (j*m*h) y (t₀^(j*m))
  have hB : 0 < B := Nat.mul_pos hm hh
  have he : LocalEquation H y e := by rw [show H = m • h • L from mul_smul _ _ _]; exact power_equation (from_eqn ht) _
  have hH : H = h • m • L := by unfold H B; rw [Nat.mul_comm,mul_smul]
  have hH' : Cartier H := hH.symm ▸ Generation.cartier_nat hc h
  have hJ : J ⊆ complete L m := fun _ hz => hz.1
  have hZ : Z ⊆ complete H 1 := by
    rw [hH]
    exact sections_pow (V := J) (by rwa [nsmul_complete]) h
  obtain ⟨⟨c,hc'⟩,hS⟩ := block hn hc (from_eqn ht) hJ hy ho
  obtain ⟨F,C,hC,hg,hg'⟩ := local_cost hδ S c hc'
    (Nat.mul_pos (lt_of_lt_of_le one_pos (le_max_right a 1)) hh) hS
  have hA : Growth (fun n => finrank k (span k (complete (n • H) 1))) (d-f+f)
      ((B:ℝ)^d*V) := by
    rw [Nat.sub_add_cancel hfd]
    have hh (n : ℕ) : complete (n • H) 1 = complete L (n*B) := by
      unfold H
      rw [← mul_smul,nsmul_complete]
    convert growth_scale hv B hB using 1
    funext n
    rw [hh]
  have hD : Growth (fun n => finrank k (span k (Z^n))) (d-f+f) ((h:ℝ)^d*D) := by
    rw [Nat.sub_add_cancel hfd]
    unfold MovingDegree at hdeg
    convert growth_scale hdeg h hh using 1
    funext n
    unfold Z J
    rw [products_pow,← pow_mul,Nat.mul_comm h]
  have hW : Growth (fun j => finrank k (span k (W j))) f
      ((m:ℝ)^f*((h:ℝ)^f*v)) := growth_scale hres m hm
  obtain ⟨T,hT,hdir⟩ := directions S c hc'
  obtain ⟨s,w,hw,hwt⟩ := clear_ample hn hp ha B hB hH' T hT
  obtain ⟨_,_,_,hemb⟩ := embedding_of_ample hn hp ha
  have h₀ : colength (I^0) = 0 := by simp [colength]
  have hmono : Monotone (fun i => colength (I^i)) := fun i j h =>
    ENat.toNat_le_toNat (length_le (Ideal.pow_le_pow_right h)) (finite_power S c hc' j)
  refine rescale h m a d f v V D C hh hfd (growth_nonneg hres) hC ?_
  refine leading_loss h₀ hmono hg hg' hW hA hD s ?_
  intro N b
  have : Module.Finite k (span k (complete ((N+b+s) • H) 1)) :=
    finite_all hn hp hemb _
  obtain ⟨G,hg,hg'⟩ := evaluation hn he hZ s w hw N b
  apply le_trans _ hg
  apply Nat.add_le_add_left
  refine filtered G (fun i => W (N-1-i+b)) S c hc' T hdir N ?_
  intro i hi r hr u hu z hz
  obtain ⟨a,ha,w',hw',hz⟩ := hz
  refine ⟨w',hz,hg' i hi r (hwt r hr) u hu w' ⟨a,?_,?_⟩⟩
  · unfold H B
    rwa [← mul_smul,← Nat.mul_assoc,nsmul_complete]
  · unfold e
    rw [hw',← pow_mul,Nat.mul_comm m]

end BCHM.Bounded.Loss
end
end
