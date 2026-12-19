module

public import BCHM.Session1.BoundedMonomials
public import BCHM.Session3.ValValue
public import BCHM.Session3.ParameterForms
public import BCHM.Session3.ValOrder
import Mathlib.RingTheory.Filtration
import BCHM.Session3.Lattices

/-! The weighted monomial filtration on a regular local ring.
For multiplicativity it suffices to separate ties below the given degree.
A large multiple of the original weights plus separating weights achieves
this without changing any comparison of unequal weights in that range. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs.Filtered
open Bounded Bounded.Parameters
variable {R : Type u} [CommRing R] {r : ℕ}

lemma degree_le {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (a : Fin r → ℕ) :
    ∑ i, a i ≤ wt d a :=
  Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hd i)

lemma weight_le (d a : Fin r → ℕ) : wt d a ≤ (∑ i, d i) * ∑ i, a i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h => Nat.mul_le_mul_right _ (Finset.single_le_sum
    (f := d) (fun _ _ => Nat.zero_le _) h)

lemma anti (t : Fin r → R) (d : Fin r → ℕ) {m n : ℕ} (h : m ≤ n) :
    heavier t d n ≤ heavier t d m := by
  apply Ideal.span_mono
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,h.trans ha,rfl⟩

lemma zero (t : Fin r → R) (d : Fin r → ℕ) : heavier t d 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0,Nat.zero_le _,by simp [monomial]⟩)

lemma mul {t : Fin r → R} {d : Fin r → ℕ} {m n : ℕ} {x y : R}
    (h : x ∈ heavier t d m) (g : y ∈ heavier t d n) : x*y ∈ heavier t d (m+n) := by
  refine (show heavier t d m * heavier t d n ≤ heavier t d (m+n) from ?_)
    (Ideal.mul_mem_mul h g)
  rw [heavier,heavier,Ideal.span_mul_span]
  apply Ideal.span_mono
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  exact ⟨a+b,by rw [wt_add];exact Nat.add_le_add ha hb,monomial_mul _ _ _⟩

lemma separated [IsLocalRing R] [IsNoetherianRing R]
    (t : Fin r → R) (ht : Ideal.span (Set.range t) = maximalIdeal R)
    (d : Fin r → ℕ) {x : R} (hx : x ≠ 0) :
    BddAbove {n | x ∈ heavier t d n} := by
  by_contra h
  apply hx
  change x ∈ (⊥ : Ideal R)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top',← ht]
  refine (Submodule.mem_iInf _).mpr (fun n => ?_)
  obtain ⟨m,hm,h'⟩ := not_bddAbove_iff.mp h ((∑ i, d i)*n)
  refine (show heavier t d m ≤ Ideal.span (Set.range t)^n from ?_) hm
  apply Ideal.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  have hlt : n < ∑ i, a i :=
    lt_of_mul_lt_mul_left (h'.trans_le (ha.trans (weight_le d a))) (Nat.zero_le _)
  exact Ideal.pow_le_pow_right hlt.le (monomial_mem _ _)

def order (t : Fin r → R) (d : Fin r → ℕ) (x : R) : ℕ :=
  sSup {n | x ∈ heavier t d n}

variable [IsRegularLocalRing R] {t : Fin r → R}
  (ht : Ideal.span (Set.range t) = maximalIdeal R)
  (hdim : ringKrullDim R = r) {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)

include ht in
lemma order_iff (d : Fin r → ℕ) {x : R} (hx : x ≠ 0) {n : ℕ} :
    n ≤ order t d x ↔ x ∈ heavier t d n := by
  have hne : {n | x ∈ heavier t d n}.Nonempty := ⟨0,by simp [zero]⟩
  have hb := separated t ht d hx
  exact ⟨fun h => (anti t d h) (Nat.sSup_mem hne hb),fun h => le_csSup hb h⟩

include ht in
lemma order_add (d : Fin r → ℕ) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y ≠ 0) :
    min (order t d x) (order t d y) ≤ order t d (x+y) :=
  (order_iff ht d h).mpr (Ideal.add_mem _ ((order_iff ht d hx).mp (min_le_left _ _))
    ((order_iff ht d hy).mp (min_le_right _ _)))

include ht hd in
lemma one : heavier t d 1 = maximalIdeal R := by
  rw [← ht]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    have h : 1 ≤ ∑ i, a i := by
      by_contra! h
      have hz : ∑ i, a i = 0 := by omega
      have := ha.trans (weight_le d a)
      simp [hz] at this
    simpa using (Ideal.pow_le_pow_right h (monomial_mem t a) :
      monomial t a ∈ Ideal.span (Set.range t)^1)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.subset_span
    exact ⟨Pi.single i 1,by simpa [wt,Pi.single_apply,mul_ite] using (show 1 ≤ d i from hd i),
      by simp [monomial,Pi.single_apply]⟩

include ht hdim hd in
lemma parameter_order (i) : t i ≠ 0 ∧ order t d (t i) = d i := by
  let a : Fin r → ℕ := Pi.single i 1
  have ha : monomial t a = t i := by simp [monomial,a,Pi.single_apply]
  have he : wt d a = d i := by simp [wt,a,Pi.single_apply,mul_ite]
  have h := not_heavier t ht hdim d hd a
  rw [ha,he] at h
  have hi : t i ≠ 0 := fun h0 => h (by rw [h0]; exact Ideal.zero_mem _)
  refine ⟨hi,le_antisymm (le_of_not_gt (fun hn => h ((order_iff ht d hi).mp hn)))
    ((order_iff ht d hi).mpr (Ideal.subset_span ⟨a,he.ge,ha.symm⟩))⟩

include ht hd in
private lemma unique_initial {n : ℕ} (hsep : ∀ a b, wt d a = n → wt d b = n → a = b)
    {x : R} (hx : x ≠ 0) (h : order t d x = n) :
    ∃ (a : Fin r → ℕ) (u : R), wt d a = n ∧ IsUnit u ∧
      x - u * monomial t a ∈ heavier t d (n+1) := by
  have hx' := (order_iff ht d hx).mp h.ge
  have hn : x ∉ heavier t d (n+1) := fun he => (Nat.not_succ_le_self n)
    (((order_iff ht d hx).mpr he).trans h.le)
  have hex : ∃ a, wt d a = n := by
    by_contra! hh
    apply hn
    refine (show heavier t d n ≤ heavier t d (n+1) from Ideal.span_mono ?_) hx'
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,lt_of_le_of_ne ha (hh a).symm,rfl⟩
  obtain ⟨a,ha⟩ := hex
  have he : ∃ u, x - u * monomial t a ∈ heavier t d (n+1) := by
    clear hn h hx
    unfold heavier Ideal.span at hx'
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,rfl⟩ := hy
      rcases hb.eq_or_lt with h|h
      · obtain rfl := hsep a b ha h.symm
        exact ⟨1,by simp⟩
      · exact ⟨0,by rw [zero_mul,sub_zero]; exact Ideal.subset_span ⟨b,h,rfl⟩⟩
    | zero => exact ⟨0,by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨u,hu⟩ := hy
      obtain ⟨v,hv⟩ := hz
      exact ⟨u+v,by rw [add_mul,add_sub_add_comm];exact Ideal.add_mem _ hu hv⟩
    | smul r y _ hy =>
      obtain ⟨u,hu⟩ := hy
      exact ⟨r*u,by rw [smul_eq_mul,mul_assoc,← mul_sub];exact Ideal.mul_mem_left _ _ hu⟩
  obtain ⟨u,hu⟩ := he
  refine ⟨a,u,ha,?_,hu⟩
  by_contra hnu
  have hu' : u ∈ heavier t d 1 := by rw [one ht hd];exact hnu
  have hm : monomial t a ∈ heavier t d n := Ideal.subset_span ⟨a,ha.ge,rfl⟩
  have hm' := mul hu' hm
  rw [add_comm] at hm'
  exact hn (by simpa using (heavier t d (n+1)).add_mem hu hm')

include ht hdim hd in
private lemma unique_product {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x*y ≠ 0)
    (hsep : ∀ n ≤ order t d x + order t d y, ∀ a b, wt d a = n → wt d b = n → a = b) :
    order t d (x*y) ≤ order t d x + order t d y := by
  let m := order t d x
  let n := order t d y
  obtain ⟨a,u,ha,hu,ha'⟩ := unique_initial ht hd (hsep m (Nat.le_add_right _ _)) hx rfl
  obtain ⟨b,v,hb,hv,hb'⟩ := unique_initial ht hd (hsep n (Nat.le_add_left _ _)) hy rfl
  have hm : u * monomial t a ∈ heavier t d m :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a,ha.ge,rfl⟩)
  have hn := (order_iff ht d hy).mp le_rfl
  have h₁ : (x-u*monomial t a)*y ∈ heavier t d (m+n+1) := by
    rw [add_right_comm m n]
    exact mul ha' hn
  have h₂ : (u*monomial t a)*(y-v*monomial t b) ∈ heavier t d (m+n+1) := by
    rw [add_assoc]
    exact mul hm hb'
  by_contra! h
  have h₃ := (order_iff ht d hxy).mp h
  have h₄ : u*v*monomial t (a+b) ∈ heavier t d (m+n+1) := by
    rw [←monomial_mul,show u*v*(monomial t a * monomial t b) =
      x*y - ((x-u*monomial t a)*y+(u*monomial t a)*(y-v*monomial t b)) by ring]
    exact Ideal.sub_mem _ h₃ (Ideal.add_mem _ h₁ h₂)
  have h₅ := not_heavier t ht hdim d hd (a+b)
  rw [wt_add,ha,hb] at h₅
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (hu.mul hv)
  exact h₅ (by simpa [←mul_assoc,mul_comm w (u*v),hw] using
    (heavier t d (m+n+1)).mul_mem_left w h₄)

include ht hdim hd in
lemma order_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x*y ≠ 0) :
    order t d (x*y) = order t d x + order t d y := by
  refine le_antisymm ?_ ((order_iff ht d hxy).mpr
    (mul ((order_iff ht d hx).mp le_rfl) ((order_iff ht d hy).mp le_rfl)))
  let N := order t d x + order t d y
  obtain ⟨W⟩ := weightsExist r N
  let U := ∑ i, W.d i
  let M := U*N + 1
  let e := fun i => M*d i + W.d i
  have he (i) : 0 < e i := Nat.add_pos_right _ (W.pos i)
  have heq (a) : wt e a = M*wt d a + wt W.d a := by
    simp only [wt,e,Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib]
  have hlow (a) : M * wt d a ≤ wt e a := by rw [heq]; exact Nat.le_add_right _ _
  have hhigh (a) : wt e a ≤ M * wt d a + U * wt d a := by
    rw [heq]
    exact Nat.add_le_add_left ((weight_le _ _).trans (Nat.mul_le_mul_left _ (degree_le hd a))) _
  have low (z : R) (hz : z ≠ 0) : M * order t d z ≤ order t e z := by
    apply (order_iff ht e hz).mpr
    refine (show heavier t d (order t d z) ≤ heavier t e (M*order t d z) from
      Ideal.span_mono ?_) ((order_iff ht d hz).mp le_rfl)
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,(Nat.mul_le_mul_left _ ha).trans (hlow a),rfl⟩
  have high (z : R) (hz : z ≠ 0) : order t e z ≤ M*order t d z + U*order t d z := by
    by_contra! h
    apply Nat.not_succ_le_self (order t d z)
    apply (order_iff ht d hz).mpr
    refine (show heavier t e (order t e z) ≤ heavier t d (order t d z+1) from
      Ideal.span_mono ?_) ((order_iff ht e hz).mp le_rfl)
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨a,?_,rfl⟩
    by_contra! hlt
    exact (h.trans_le (ha.trans ((hhigh _).trans
      (Nat.add_le_add (Nat.mul_le_mul_left M (Nat.le_of_lt_succ hlt))
        (Nat.mul_le_mul_left U (Nat.le_of_lt_succ hlt)))))).false
  have hs : order t e x + order t e y < M * (N+1) := by
    have h := Nat.add_le_add (high x hx) (high y hy)
    rw [add_add_add_comm,←mul_add,←mul_add] at h
    rw [Nat.mul_succ]
    exact h.trans_lt (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
  have htie (n) (hn : n ≤ order t e x + order t e y) (a b) (ha : wt e a = n)
      (hb : wt e b = n) : a = b := by
    have hsmall (a) (ha : wt e a = n) : (∑ i, a i) ≤ N ∧ wt W.d a < M := by
      have hlt : wt d a < N+1 :=
        lt_of_mul_lt_mul_left ((hlow a).trans_lt ((ha.trans_le hn).trans_lt hs)) (Nat.zero_le M)
      have hle := (degree_le hd _).trans (Nat.le_of_lt_succ hlt)
      exact ⟨hle,Nat.lt_succ_of_le ((weight_le _ _).trans (Nat.mul_le_mul_left U hle))⟩
    obtain ⟨hla,hla'⟩ := hsmall a ha
    obtain ⟨_,hlb'⟩ := hsmall b hb
    apply W.separate a b hla
    have h := congrArg (· % M) (ha.trans hb.symm)
    rw [heq,heq,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hla',Nat.mod_eq_of_lt hlb'] at h
    exact h
  have hlt := ((low _ hxy).trans (unique_product ht hdim he hx hy hxy htie)).trans_lt hs
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left hlt (Nat.zero_le M))

end BCHM.Graphs.Filtered
end
end

/-! Every logarithmic differential at a weighted monomial valuation
belongs to the valuation-ring span of the coordinate logarithmic frame. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs.Filtered
open Bounded Bounded.Parameters
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}
attribute [local instance] Variety.scalars

abbrev logarithm (f : X.F) := f⁻¹ • D k X.F f

lemma log_mul {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0) :
    logarithm (f*g) = logarithm f + logarithm g := by
  unfold logarithm
  rw [Derivation.leibniz,smul_add,smul_smul,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hf,mul_one,mul_comm g⁻¹,mul_assoc,
    inv_mul_cancel₀ hg,mul_one,add_comm]

lemma log_subring_smul (hv : Weight X v) {L : Submodule hv.ring (KaehlerDifferential k X.F)}
    {ω : KaehlerDifferential k X.F} (h : ω ∈ L) (f : X.F) (hf : 0 ≤ v f) : f • ω ∈ L := by
  let a : hv.ring := ⟨f,hf⟩
  exact L.smul_mem a h

lemma log_monomial (hv : Weight X v) {L : Submodule hv.ring (KaehlerDifferential k X.F)}
    {r : ℕ} (z : Fin r → X.F) (hz : ∀ i, z i ≠ 0) (hl : ∀ i, logarithm (z i) ∈ L)
    (a : Fin r → ℕ) : logarithm (monomial z a) ∈ L := by
  have hp (i) (n : ℕ) : logarithm (z i ^ n) ∈ L := by
    induction n with
    | zero => simp [logarithm]
    | succ n ih =>
      rw [pow_succ, log_mul (pow_ne_zero _ (hz i)) (hz i)]
      exact L.add_mem ih (hl _)
  suffices ∀ S : Finset (Fin r), logarithm (∏ i ∈ S, z i ^ a i) ∈ L from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [logarithm]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, log_mul (pow_ne_zero _ (hz i))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hz _))]
    exact L.add_mem (hp _ _) ih

variable {x : X.S} {r n : ℕ} {t : Fin r → X.S.presheaf.stalk x} {d : Fin r → ℕ}

lemma log_of_weight (hv : Weight X v) (hc : Center X v x) (hx : Regular X)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hd : ∀ i, 0 < d i)
    (he : ∀ a : X.S.presheaf.stalk x, a ≠ 0 → v (germ X x a) = order t d a)
    (L : Submodule hv.ring (KaehlerDifferential k X.F))
    (hL : ∀ a, D k X.F (germ X x a) ∈ L)
    (hl : ∀ i, logarithm (germ X x (t i)) ∈ L)
    (f : X.F) : logarithm f ∈ L := by
  have := hx x
  let j := germ X x
  have ht0 (i) := (parameter_order ht hdim hd i).1
  have hz (i) : j (t i) ≠ 0 := Scheme.algebraMap_functionField_ne_zero (ht0 i)
  have ht' (i) : v (j (t i)) = d i := by rw [he _ (ht0 _),(parameter_order ht hdim hd i).2]
  have hg (m : ℕ) (a : X.S.presheaf.stalk x) (ha : a ∈ heavier t d m)
      (u : X.F) (hu : 0 ≤ v u + m) : u • D k X.F (j a) ∈ L := by
    unfold heavier Ideal.span at ha
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨b,hb,rfl⟩ := h
      have ha : j (monomial t b) = monomial (j ∘ t) b := by simp [monomial]
      have hn : j (monomial t b) ≠ 0 := by
        rw [ha]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)
      have hval : v (j (monomial t b)) = (wt d b : ℝ) := by
        rw [ha,monomial]
        simp only [Function.comp_apply]
        rw [hv.prod _ (fun i => j (t i) ^ b i) (fun i _ => pow_ne_zero _ (hz i))]
        simp [wt,hv.pow _ (hz _),ht',mul_comm]
      have ha' : logarithm (j (monomial t b)) ∈ L := by
        rw [ha]
        exact log_monomial hv (j ∘ t) hz hl b
      by_cases hu0 : u = 0
      · simp [hu0]
      have nn : 0 ≤ v (u*j (monomial t b)) := by
        rw [hv.2.2.1 _ _ hu0 hn,hval]
        exact hu.trans (add_le_add_right (Nat.cast_le.mpr hb) _)
      have := log_subring_smul hv ha' _ nn
      rwa [logarithm,smul_smul,mul_assoc,mul_inv_cancel₀ hn,mul_one] at this
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,map_add,smul_add]
      exact L.add_mem ha hb
    | smul c a ha ih =>
      rw [smul_eq_mul,map_mul,Derivation.leibniz,smul_add,smul_comm u]
      apply L.add_mem (log_subring_smul hv ih _ (hc.nonneg hv c))
      rw [smul_smul]
      apply log_subring_smul hv (hL c)
      by_cases h0 : u * j a = 0
      · rw [h0,hv.1]
      rw [hv.2.2.1 _ _ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      have hn : a ≠ 0 := fun h => right_ne_zero_of_mul h0 (by rw [h,map_zero])
      rw [he a hn]
      exact hu.trans (add_le_add_right (Nat.cast_le.mpr ((order_iff ht d hn).mpr ha)) _)
  have hga (a : X.S.presheaf.stalk x) (ha : a ≠ 0) : logarithm (j a) ∈ L := by
    apply hg (order t d a) a ((order_iff ht d ha).mp le_rfl)
    rw [hv.inverse,he a ha,neg_add_cancel]
  by_cases hf : f = 0
  · simp [hf,logarithm]
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (X.S.presheaf.stalk x) f
  have hb' := nonZeroDivisors.ne_zero hb
  have hb0 := Scheme.algebraMap_functionField_ne_zero hb'
  have he' := (div_eq_iff hb0).mp he
  have ha : a ≠ 0 := fun ha => mul_ne_zero hf hb0 (he'.symm.trans (by simp [ha]))
  have hh := hga a ha
  rw [show j a = f*j b from he',log_mul hf hb0] at hh
  simpa [j,germ] using L.sub_mem hh (hga b hb')

end BCHM.Graphs.Filtered
end
end

/-! A logarithmic determinant over the valuation ring bounds the value
of every discrepancy test for the monomial filtration. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs.Filtered
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}
  {x : X.S} {n r : ℕ} {t : Fin r → X.S.presheaf.stalk x} {d : Fin r → ℕ}
attribute [local instance] Variety.scalars

private lemma determinant (hv : Weight X v) (z : Fin n → KaehlerDifferential k X.F)
    (y : Fin n → KaehlerDifferential k X.F)
    (hy : ∀ i, y i ∈ Submodule.span hv.ring (Set.range z)) :
    ∃ c : X.F, 0 ≤ v c ∧ exteriorPower.ιMulti X.F n y = c • exteriorPower.ιMulti X.F n z := by
  have hg (q : Fin n → Fin n) : ∃ c : hv.ring, (1 : X.F) • exteriorPower.ιMulti X.F n (z ∘ q) =
      algebraMap hv.ring X.F c • exteriorPower.ιMulti X.F n z := by
    by_cases h : Function.Injective q
    · let e := Equiv.ofBijective q (Finite.injective_iff_bijective.mp h)
      refine ⟨((Equiv.Perm.sign e).val : hv.ring), ?_⟩
      change (1 : X.F) • exteriorPower.ιMulti X.F n (z ∘ e) = _
      rw [one_smul, AlternatingMap.map_perm, Units.smul_def, map_intCast, Int.cast_smul_eq_zsmul]
    · have h' : ¬ Function.Injective (z ∘ q) := fun hi => h (fun _ _ he => hi (congrArg z he))
      exact ⟨0, by rw [AlternatingMap.map_eq_zero_of_not_injective _ _ h']; simp⟩
  obtain ⟨c,hc⟩ := integral_determinants z 1 _ hg _ hy
  exact ⟨c,c.property,(one_smul _ _).symm.trans hc⟩

private lemma regular_span (hv : Weight X v) (hc : Center X v x)
    (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤)
    (L : Submodule hv.ring (KaehlerDifferential k X.F))
    (hL : ∀ i, D k X.F (germ X x (s i)) ∈ L)
    (a : X.S.presheaf.stalk x) : D k X.F (germ X x a) ∈ L := by
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.F :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  change D k X.F (algebraMap R X.F a) ∈ L
  rw [← KaehlerDifferential.map_D k k R X.F]
  have hm : D k R a ∈ Submodule.span R (Set.range fun i => D k R (s i)) := by
    rw [hs]; trivial
  generalize D k R a = y at hm ⊢
  induction hm using Submodule.span_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    rw [KaehlerDifferential.map_D]
    exact hL i
  | zero => rw [map_zero]; exact L.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact L.add_mem h₁ h₂
  | smul c _ _ h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul X.F]
    exact log_subring_smul hv h _ (hc.nonneg hv c)

private lemma determinant_inequality (hv : Weight X v)
    (s b : Fin n → X.F) (hb : ∀ i, b i ≠ 0)
    (hω : exteriorPower.ιMulti X.F n (fun i => D k X.F (s i)) ≠ 0)
    (hL : ∀ f, logarithm f ∈ Submodule.span hv.ring
      (Set.range fun i => (b i)⁻¹ • D k X.F (s i)))
    (g : Fin n → X.F) (a : X.F) (ha : a ≠ 0)
    (h : exteriorPower.ιMulti X.F n (fun i => D k X.F (g i)) =
       a • exteriorPower.ιMulti X.F n (fun i => D k X.F (s i))) :
    (∑ i, v (g i)) ≤ v a + ∑ i, v (b i) := by
  let u := fun i => if g i = 0 then 1 else g i
  have hu (i) : u i ≠ 0 := by by_cases h : g i = 0 <;> simp [u,h]
  have hu' (i) : v (u i) = v (g i) := by
    unfold u
    split
    · next h => rw [h,hv.1,hv.one]
    · rfl
  have hu'' (i) : (u i)⁻¹ • D k X.F (g i) = logarithm (g i) := by
    by_cases h : g i = 0 <;> simp [u,h,logarithm]
  obtain ⟨c,hc,he⟩ := determinant hv (fun i => (b i)⁻¹ • D k X.F (s i)) (fun i => (u i)⁻¹ • D k X.F (g i))
    (fun i => (hu'' i).symm ▸ hL _)
  rw [AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ, h,smul_smul,smul_smul] at he
  have he' := smul_left_injective X.F hω he
  have hu0 : ∏ i, (u i)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => inv_ne_zero (hu _)
  have hb0 : ∏ i, (b i)⁻¹ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => inv_ne_zero (hb _)
  have hc0 := left_ne_zero_of_mul (he' ▸ mul_ne_zero hu0 ha : c * (∏ i, (b i)⁻¹) ≠ 0)
  have hz := congrArg v he'
  rw [hv.2.2.1 _ _ hu0 ha,hv.2.2.1 _ _ hc0 hb0,
    hv.prod _ _ (fun i _ => inv_ne_zero (hu i)),
    hv.prod _ _ (fun i _ => inv_ne_zero (hb i))] at hz
  simp only [hv.inverse,hu',Finset.sum_neg_distrib] at hz
  linarith

set_option maxHeartbeats 550000 in
lemma weighted_determinant (hv : Weight X v) (hc : Center X v x) (hx : Regular X)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hd : ∀ i, 0 < d i)
    (he : ∀ a : X.S.presheaf.stalk x, a ≠ 0 → v (germ X x a) = order t d a)
    (s : Fin n → X.S.presheaf.stalk x) (j : Fin r ↪ Fin n) (hj : ∀ i, s (j i) = t i)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤)
    (hω : exteriorPower.ιMulti X.F n (fun i => D k X.F (germ X x (s i))) ≠ 0)
    (g : Fin n → X.F) (a : X.F) (ha : a ≠ 0)
    (h : exteriorPower.ιMulti X.F n (fun i => D k X.F (g i)) =
       a • exteriorPower.ιMulti X.F n (fun i => D k X.F (germ X x (s i)))) :
    (∑ i, v (g i)) ≤ v a + ∑ i, (d i : ℝ) := by
  have := hx x
  let S := Finset.univ.image j
  let b := fun i => if i ∈ S then germ X x (s i) else 1
  have hj' (i) : j i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he' (i) : b (j i) = germ X x (t i) := by simp [b,hj',hj]
  have hb (i) : b i ≠ 0 := by
    by_cases h : i ∈ S
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
      rw [he']
      exact Scheme.algebraMap_functionField_ne_zero (parameter_order ht hdim hd l).1
    · simp [b,h]
  have hsum : (∑ i, v (b i)) = ∑ i, (d i : ℝ) := by
    rw [← Finset.sum_subset (f := fun i => v (b i)) (Finset.subset_univ S) (fun i _ hi => by simp [b,hi,hv.one])]
    unfold S
    rw [Finset.sum_image j.injective.injOn]
    exact Finset.sum_congr rfl fun i _ => by
      rw [he',he _ (parameter_order ht hdim hd i).1,(parameter_order ht hdim hd i).2]
  rw [← hsum]
  refine determinant_inequality hv (fun i => germ X x (s i)) b hb hω ?_ g a ha h
  let z := fun i => (b i)⁻¹ • D k X.F (germ X x (s i))
  let L := Submodule.span hv.ring (Set.range z)
  have hz (i) : z i ∈ L := Submodule.subset_span (Set.mem_range_self i)
  apply log_of_weight hv hc hx hdim ht hd he L
  · apply regular_span hv hc s hs L
    intro i
    have hbi : 0 ≤ v (b i) := by
      unfold b
      split
      · exact hc.nonneg hv _
      · exact hv.one.ge
    have := log_subring_smul hv (hz i) _ hbi
    rwa [show z i = (b i)⁻¹ • D k X.F (germ X x (s i)) from rfl,smul_smul,
      mul_inv_cancel₀ (hb i),one_smul] at this
  · intro i
    have h := hz (j i)
    unfold z at h
    rw [he',hj] at h
    exact h

end BCHM.Graphs.Filtered
end
end

/-! The discrepancy of the monomial filtration is attained by the test
on the original regular model itself. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs.Filtered
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}
  {x : X.S} {n r : ℕ} {t : Fin r → X.S.presheaf.stalk x} {d : Fin r → ℕ}
attribute [local instance] Variety.scalars

lemma weight_value {D : Divisor X} {f : X.F} (hc : Center X v x)
    (h : LocalEquation D x f) : Value v D (v f) := by
  obtain ⟨V,hv,hf,he⟩ := h
  exact ⟨x,V,1,fun _ => 1,fun _ => f,hc,hv,fun _ => hf,by simpa using he,by simp⟩

variable [PerfectField k]

private lemma generator_ne (hn : topologicalKrullDim X.S = n)
    (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤) :
    exteriorPower.ιMulti X.F n (fun i => D k X.F (germ X x (s i))) ≠ 0 := by
  let := X.stalkScalars x
  have : IsScalarTower k (X.S.presheaf.stalk x) X.F :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  exact generator_nonzero s hs (X.topLine n hn)

lemma on_higher {T : Variety k} (hx : Regular X) (hT : Regular T)
    (a : Modification T X) (hn : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    {K : Divisor X} (hk : ∀ P, ∃ m : ℤ, K P = (m : ℝ) ∧ IsLeast (frameOrders P ω) (-m))
    {L : Divisor T} (hL : IsCanonical L) (hp : PushesTo a L K)
    {y : T.S} {m : ℕ} (u : Fin m → T.S.presheaf.stalk y)
    (hdim : ringKrullDim (T.S.presheaf.stalk y) = m)
    (ht : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal _) :
    ∃ (s : Fin n → T.S.presheaf.stalk y) (j : Fin m ↪ Fin n) (c : X.F),
      c ≠ 0 ∧ (∀ i, s (j i) = u i) ∧ LocalEquation L y (a.pull c)⁻¹ ∧
      exteriorPower.ιMulti X.F n (fun i => D k X.F (a.pull.symm (germ T y (s i)))) =
        c • ω := by
  obtain ⟨hn',ν,hν,hform,hcompat⟩ := a.liftFrame hx.normal hT.normal hn ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hT.normal hn' ν hν
  have hcan : IsCanonical A := ⟨n,hn',ν,hν,hA⟩
  have hpush : PushesTo a A K := by
    intro P E he
    obtain ⟨m,hm,hs⟩ := hA E
    obtain ⟨r,hr,ht⟩ := hk P
    rw [hcompat E P he] at hs
    rw [hm,hr,neg_inj.mp (hs.unique ht)]
  have heq : L = A :=
    (canonicalLift a hx.normal hT.normal K ⟨n,hn,ω,hω,hk⟩).unique ⟨hL,hp⟩ ⟨hcan,hpush⟩
  obtain ⟨s,j,hj,hs⟩ := T.parameters y hn' u hdim ht
  let g := fun i => a.pull.symm (germ T y (s i))
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
    (exteriorPower.ιMulti X.F n fun i => D k X.F (g i))
  have h' := hform g c hc.symm
  simp only [g,RingEquiv.apply_symm_apply] at h'
  have h0 : c ≠ 0 := fun he => generator_ne hn' s hs (by rw [h',he,map_zero,zero_smul])
  exact ⟨s,j,c,h0,hj,heq.symm ▸ canonicalParameterEquation hT.normal y s hs ν hν hA
    ((map_ne_zero a.pull).mpr h0) h',hc.symm⟩

set_option maxHeartbeats 650000 in
lemma discrepancy_order (hv : Weight X v) (hc : Center X v x) (hx : Regular X)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hd : ∀ i, 0 < d i)
    (he : ∀ a : X.S.presheaf.stalk x, a ≠ 0 → v (germ X x a) = order t d a) :
    Discrepancy X v (∑ i, (d i : ℝ)) := by
  have := hx x
  obtain ⟨_,hn⟩ := X.differentialDimension
  let n := Module.finrank X.F (KaehlerDifferential k X.F)
  obtain ⟨s,j,hj,hs⟩ := X.parameters x hn t hdim ht
  let ω := exteriorPower.ιMulti X.F n (fun i => D k X.F (germ X x (s i)))
  have hω : ω ≠ 0 := generator_ne hn s hs
  obtain ⟨K,hK⟩ := canonicalFromFrame hx.normal hn ω hω
  have hcan : IsCanonical K := ⟨n,hn,ω,hω,hK⟩
  have hpair : SubPair K 0 := ⟨hx.normal,hcan,hx.realCartier _⟩
  have h1 := canonicalParameterEquation hx.normal x s hs ω hω hK
    (one_ne_zero : (1 : X.F) ≠ 0) (one_smul _ _).symm
  have hvK : Value v (K+0) 0 := by
    rw [inv_one] at h1
    simpa only [add_zero,hv.one] using weight_value hc h1
  refine ⟨K,hpair,⟨hv,x,hc⟩,?_,?_⟩
  · rintro z ⟨T,hT,a,L,G,hL,hp,hG,y,m,u,b,hy,hd',ht',hb,rfl⟩
    obtain ⟨q,l,c,hc0,hl,hL',hform⟩ := on_higher hx hT a hn ω hω hK hL hp u hd' ht'
    have hw := hv.pull a
    have hG' := hvK.pull hv hx.normal a hG
    have hL'' : Value (v ∘ a.pull.symm) L (-(v c)) := by
      simpa only [Function.comp_apply,map_inv₀,RingEquiv.symm_apply_apply,hv.inverse]
        using weight_value hy hL'
    have heqb := hb.unique hw hT.normal (hL''.sub hw hG')
    rw [sub_zero] at heqb
    let g i := a.pull.symm (germ T y (q i))
    have hh := weighted_determinant hv hc hx hdim ht hd he s j hj hs hω g c hc0 hform
    have hsum : (∑ i, v (a.pull.symm (germ T y (u i)))) ≤ ∑ i, v (g i) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i => v (g i)) (Finset.subset_univ (Finset.univ.image l))
        (fun i _ _ => hy.nonneg hw (q i))
      rw [Finset.sum_image l.injective.injOn] at hsub
      simpa only [g,hl] using hsub
    linarith only [hh,hsum,heqb]
  · intro z hz
    apply hz
    have hp : PushesTo (.identity X) K K := by
      intro P Q he
      exact congrArg K (Subtype.ext he)
    have hpull : PullsTo (.identity X) (K+0) (K+0) := by
      intro P
      obtain ⟨V,r,c,f,hv,hf,hD⟩ := hpair.2.2.localData P.val
      exact ⟨V,r,c,f,hv,hf,hD,hD P hv⟩
    rw [add_zero] at hpull hvK
    refine ⟨X,hx,.identity X,K,K,hcan,hp,by simpa only [add_zero] using hpull,
      x,r,t,0,hc,hdim,ht,?_,?_⟩
    · exact (sub_zero (0 : ℝ)) ▸ hvK.sub hv hvK
    · rw [zero_add]
      exact Finset.sum_congr rfl fun i _ => by
        change (d i : ℝ) = v (germ X x (t i))
        rw [he _ (parameter_order ht hdim hd i).1,(parameter_order ht hdim hd i).2]

lemma integral_weight_int (hx : Regular X)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hd : ∀ i, 0 < d i) :
    ∃ w : X.F → ℝ, (∀ f : X.F, ∃ z : ℤ, w f = 1 * (z : ℝ)) ∧ Center X w x ∧
      (∀ i, w (germ X x (t i)) = d i) ∧ Discrepancy X w (∑ i, (d i : ℝ)) := by
  have := hx x
  let u := fun a => (order t d a : ℝ)
  have hmul (a b) (ha : a ≠ 0) (hb : b ≠ 0) : u (a*b) = u a + u b := by
    unfold u
    exact_mod_cast order_mul ht hdim hd ha hb (mul_ne_zero ha hb)
  have hadd (a b) (ha : a ≠ 0) (hb : b ≠ 0) (h : a+b ≠ 0) :
      min (u a) (u b) ≤ u (a+b) := by
    unfold u
    exact_mod_cast order_add ht d ha hb h
  have hcent (a) (ha : a ≠ 0) : 0 ≤ u a ∧ (0 < u a ↔ ¬ IsUnit a) := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    rw [show u a = (order t d a : ℝ) from rfl,Nat.cast_pos,
      show 0 < order t d a ↔ 1 ≤ order t d a from Iff.rfl,order_iff ht d ha,one ht hd]
    rfl
  obtain ⟨w,hw,hc,he⟩ := localWeight_fraction x u hmul hadd hcent
  refine ⟨w,?_,hc,?_,discrepancy_order hw hc hx hdim ht hd he⟩
  · intro f
    by_cases hf : f = 0
    · exact ⟨0,by simp [hf,hw.1]⟩
    obtain ⟨a,b,ha,hb,hf'⟩ := germ_fraction x f hf
    refine ⟨(order t d a : ℤ)-order t d b,?_⟩
    have h := congrArg w hf'
    rw [hw.2.2.1 _ _ hf (Scheme.algebraMap_functionField_ne_zero hb),he _ hb,he _ ha] at h
    simp only [one_mul,Int.cast_sub,Int.cast_natCast]
    exact eq_sub_of_add_eq h
  · intro i
    rw [he _ (parameter_order ht hdim hd i).1]
    exact congrArg (Nat.cast : ℕ → ℝ) (parameter_order ht hdim hd i).2

lemma integral_weight (hx : Regular X)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = r)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (hd : ∀ i, 0 < d i) :
    ∃ w, Discrete w ∧ Center X w x ∧
      (∀ i, w (germ X x (t i)) = d i) ∧ Discrepancy X w (∑ i, (d i : ℝ)) := by
  obtain ⟨w,hw,hc⟩ := integral_weight_int hx hdim ht hd
  exact ⟨w,⟨1,one_pos,hw⟩,hc⟩

end BCHM.Graphs.Filtered
end
end
