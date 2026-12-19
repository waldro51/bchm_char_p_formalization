module

public import BCHM.Valuations
import BCHM.Session1.Restriction

/-!
Rational values at a saturated simple normal crossings centre form a
discrete group. In differential coordinates adapted to the boundary,
multiply by the complementary monomial before taking the top Frobenius
coefficient. Equality of discrepancy with the boundary value forces a
term of each expansion to have exactly the value of the original germ.
Iteration bounds denominators by those of the finitely many coordinates.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
namespace Saturation
open Comparison
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {n p : ℕ}
  {v : X.F → ℝ} {d : ℝ}
attribute [local instance] Variety.scalars

structure Coordinates (T : Operator X n p) (x : X.S) where
  z : Fin n → X.S.presheaf.stalk x
  a : X.F
  form : T.K.ω = a • wedge X (germ X _ ∘ z)
  equation : LocalEquation T.K.K x a

namespace Coordinates
variable {T : Operator X n p}

lemma ne (P : Coordinates T x) : P.a ≠ 0 := fun h =>
  T.K.nz (by rw [P.form,h,zero_smul])

def op (P : Coordinates T x) (f : X.F) : X.F := T.T (P.a^(p-1)*f)

lemma op_regular [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : Regular X)
    (P : Coordinates T x) (f : X.S.presheaf.stalk x) :
    P.op (germ X x f) ∈ Set.range (germ X x) := by
  obtain ⟨z,hz⟩ := Expansion.local_power_coordinates hp hx x T.K.dim
  obtain ⟨Q,_⟩ := TopProjection.of_coordinates hp hx T x z hz
  obtain ⟨u,_,hu⟩ := Session1.ratio_unit hx.normal P.equation Q.equation
  have h := Q.op_regular hp (u^(p-1)*f)
  change germ X x u = P.a / Q.a at hu
  rw [TopProjection.op,map_mul (germ X x),map_pow (germ X x),hu,← mul_assoc,← mul_pow,
    mul_div_cancel₀ _ Q.ne] at h
  exact h

lemma upper [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : Regular X)
    (P : Coordinates T x) (hd : Discrepancy X v d) (hc : Center X v x)
    (ht : ∃ f, v f ≠ 0) (f : X.F) (h : P.op f ≠ 0) :
    v f - ((p:ℝ)-1) * d ≤ (p:ℝ) * v (P.op f) := by
  have hf : f ≠ 0 := fun he => h (by simp [op,he])
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.pos)
  obtain ⟨V,hxV,hg⟩ := P.equation
  by_contra! hlt
  let ε := (v f - ((p:ℝ)-1)*d - (p:ℝ)*v (P.op f)) / (2*p)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨w,y,b,hw,hy,hxy,hd',hb,hclose⟩ :=
    monomialApproximation hp hx v x d hd hc ht {f,P.op f} ε hε
  have h1 := (abs_lt.mp (hclose f (by simp))).1
  have h2 := (abs_lt.mp (hclose (P.op f) (by simp))).2
  obtain ⟨W,hW,a,E,r,hr,he⟩ := hw
  have hcen := center_modified_prime a hW E hr he
  have hV : a.f E.val ∈ V := (hd'.choose_spec.2.1.1.center_unique hcen hy).symm ▸
    (specializes_iff_mem_closure.mpr hxy).mem_open V.isOpen hxV
  have h' := trace_projection_on_prime hp hx a hW E T.K T.T T.extracts hg hV r hr w he b hd'
    (P.a^(p-1)) f (pow_ne_zero _ P.ne) hf h
  rw [div_self (pow_ne_zero _ P.ne),hd'.choose_spec.2.1.1.one,add_zero] at h'
  change w f - _ ≤ (p:ℝ) * w (P.op f) at h'
  have heq : ε * (2*p) = v f - ((p:ℝ)-1)*d - (p:ℝ)*v (P.op f) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [heq,h1,mul_lt_mul_of_pos_left h2 hp',h',
    mul_le_mul_of_nonneg_left hb.le hp1]

def mon (P : Coordinates T x) (i : Fin n → Fin p) : X.F :=
  ∏ j, germ X _ (P.z j) ^ (i j).val

lemma extract (P : Coordinates T x) (j : Fin p) (hj : j.val+1 = p)
    (i : Fin n → Fin p) (c : X.F) :
    P.op (c^p * P.mon i) = if i = fun _ => j then c else 0 := by
  apply mul_left_cancel₀ P.ne
  let b := fun l : Fin n → Fin p => if l = i then P.a*c else 0
  have h : P.a * P.op (c^p * P.mon i) = b (fun _ => j) := by
    apply T.extracts.2 _ _ P.form _ b j hj
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (show 0 < p by omega),
      Finset.sum_eq_single i]
    · simp [b,mon,mul_pow,mul_assoc]
    · intro l _ hl
      simp [b,hl,zero_pow (show p ≠ 0 by omega)]
    · simp
  rw [h]
  simp [b,eq_comm,mul_ite]

lemma coefficient (P : Coordinates T x) (j : Fin p) (hj : j.val+1 = p)
    (i : Fin n → Fin p) (b : (Fin n → Fin p) → X.F) :
    P.op (P.mon (fun l => (i l).rev) * (∑ t, b t ^ p * P.mon t)) = b i := by
  unfold op
  rw [Finset.mul_sum,Finset.mul_sum,map_sum]
  have hstep (t : Fin n → Fin p) :
      P.op (P.mon (fun l => (i l).rev) * (b t ^ p * P.mon t)) =
        if t = i then b t else 0 := by
    let a (l : Fin n) := (i l).rev.val + (t l).val
    let r (l : Fin n) : Fin p := ⟨a l % p, Nat.mod_lt _ (by omega)⟩
    let c := ∏ l, germ X _ (P.z l) ^ (a l / p)
    have he : P.mon (fun l => (i l).rev) * P.mon t = c^p * P.mon r := by
      simp only [mon,c,← Finset.prod_pow,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← pow_mul,← pow_add,← pow_add]
      exact congrArg (germ X _ (P.z l) ^ ·) (show a l = a l / p * p + a l % p by
        rw [mul_comm,add_comm,Nat.mod_add_div])
    rw [mul_left_comm,he,← mul_assoc,← mul_pow,P.extract j hj]
    by_cases h : t = i
    · subst t
      have ha (l : Fin n) : a l = j.val := by simp only [a,Fin.val_rev];omega
      have hr : r = fun _ => j := funext fun l =>
        Fin.ext ((congrArg (· % p) (ha l)).trans (Nat.mod_eq_of_lt j.isLt))
      have h1 : c = 1 := Finset.prod_eq_one fun l _ => by rw [ha,Nat.div_eq_of_lt j.isLt,pow_zero]
      simp [hr,h1]
    have hne : r ≠ fun _ => j := by
      intro h'
      apply h
      funext l
      have hm : a l % p = j.val := congrArg Fin.val (congrFun h' l)
      have hb : a l + 1 < p+p := by simp only [a,Fin.val_rev]; omega
      have ha : a l = j.val := by
        by_cases hl : a l < p
        · rwa [Nat.mod_eq_of_lt hl] at hm
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : a l - p < p)] at hm
        omega
      simp only [a,Fin.val_rev] at ha
      exact Fin.ext (by omega)
    simp [h,hne]
  exact (Finset.sum_congr rfl fun t _ => hstep t).trans (by simp)

lemma valuation (P : Coordinates T x) (hw : Weight X v)
    (hz : ∀ j, germ X _ (P.z j) ≠ 0) (i : Fin n → Fin p) :
    v (P.mon i) = ∑ l, (i l).val * v (germ X _ (P.z l)) := by
  rw [mon,hw.prod _ _ (fun j _ => pow_ne_zero _ (hz j))]
  exact Finset.sum_congr rfl fun l _ => hw.pow _ (hz l) _

lemma descend [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : Regular X)
    (P : Coordinates T x) (hd : Discrepancy X v d) (hc : Center X v x)
    (ht : ∃ f, v f ≠ 0)
    (hz : ∀ j, germ X _ (P.z j) ≠ 0)
    (hb : ∀ f, ∃ b : (Fin n → Fin p) → X.F, f = ∑ i, b i ^ p * P.mon i)
    (hle : d ≤ ∑ l, v (germ X _ (P.z l))) (f : X.S.presheaf.stalk x) (hf : f ≠ 0) :
    ∃ (g : X.S.presheaf.stalk x) (i : Fin n → Fin p),
      g ≠ 0 ∧ v (germ X _ f) =
        (p:ℝ) * v (germ X _ g) + ∑ l, (i l).val * v (germ X _ (P.z l)) := by
  let j : Fin p := ⟨p-1,by have := hp.pos;omega⟩
  have hj : j.val+1 = p := Nat.sub_add_cancel hp.pos
  have hw := hd.choose_spec.2.1.1
  obtain ⟨b,he⟩ := hb (germ X _ f)
  have hf' := Scheme.algebraMap_functionField_ne_zero hf
  obtain ⟨i,_,hi,hu⟩ := hw.term_of_sum _ _ (he ▸ hf' :
    ∑ i, b i ^ p * P.mon i ≠ 0)
  have hi' : b i ≠ 0 := by
    intro h;apply hi;rw [h,zero_pow hp.ne_zero,zero_mul]
  have hm (t) : P.mon t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hz l)
  rw [← he,hw.2.2.1 _ _ (pow_ne_zero _ hi') (hm i),hw.pow _ hi',P.valuation hw hz] at hu
  let r := fun l => (i l).rev
  let u := (∏ l, P.z l ^ (r l).val) * f
  have hu' : germ X _ u = P.mon r * germ X _ f := by simp [u,mon]
  have hh : P.op (germ X _ u) = b i := by rw [hu',he,P.coefficient j hj i b]
  obtain ⟨g,hg⟩ := P.op_regular hp hx u
  have hg' := hg.trans hh
  refine ⟨g,i,fun h => hi' (hg'.symm.trans (by rw [h,map_zero])),?_⟩
  rw [hg']
  have hl := P.upper hp hx hd hc ht _ (hh.trans_ne hi')
  rw [hh,hu',hw.2.2.1 _ _ (hm r) hf',P.valuation hw hz] at hl
  have hsum : (∑ l, ((r l).val : ℝ) * v (germ X _ (P.z l))) +
      (∑ l, ((i l).val : ℝ) * v (germ X _ (P.z l))) =
      ((p:ℝ)-1) * ∑ l, v (germ X _ (P.z l)) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h : (r l).val + (i l).val = p - 1 := by simp only [r,Fin.val_rev];omega
    rw [← add_mul,← Nat.cast_add,h,Nat.cast_sub hp.pos,Nat.cast_one]
  have hp' : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.pos)
  exact le_antisymm (by linarith only [hl,hsum,mul_le_mul_of_nonneg_left hle hp']) hu

end Coordinates

lemma denominator {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, ∃ r : ℚ, a i = r) :
    ∃ (D : ℝ) (b : Fin n → ℤ), 0 < D ∧ ∀ i, D * a i = b i := by
  choose r hr using ha
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) r
  have hn : ∀ i, ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * r i := by
    intro i
    obtain ⟨z,hz⟩ := hd i
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose b hb using hn
  have hd0 : d.val ≠ 0 := nonZeroDivisors.ne_zero d.property
  refine ⟨(d.val : ℝ)^2,fun i => d.val * b i,sq_pos_of_ne_zero (by exact_mod_cast hd0),?_⟩
  intro i
  have he : (b i : ℝ) = (d.val : ℝ) * r i := by exact_mod_cast hb i
  rw [hr,Int.cast_mul,he,sq,mul_assoc]

lemma lower (hw : Weight X v) (hc : Center X v x) (s : Fin n → X.S.presheaf.stalk x)
    (hs : IsLocalRing.maximalIdeal _ = Ideal.span (Set.range s))
    (D : ℝ) (hD : 0 < D) (b : Fin n → ℤ)
    (hb : ∀ i, D * v (germ X _ (s i)) = b i)
    (f : X.S.presheaf.stalk x) (hf : f ≠ 0) (hu : ¬ IsUnit f) :
    1 ≤ D * v (germ X _ f) := by
  have hf' : f ∈ Submodule.span (X.S.presheaf.stalk x) (Set.range s) :=
    hs.le (show f ∈ IsLocalRing.maximalIdeal _ from hu)
  obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf'
  simp only [smul_eq_mul] at hc'
  have h : germ X _ f = ∑ i, germ X _ (c i) * germ X _ (s i) := by
    rw [← hc',map_sum];simp
  obtain ⟨i,_,hi,hle⟩ := hw.term_of_sum _ _ (h ▸ Scheme.algebraMap_functionField_ne_zero hf :
    ∑ i, germ X _ (c i) * germ X _ (s i) ≠ 0)
  rw [← h,hw.2.2.1 _ _ (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at hle
  have hne : s i ≠ 0 := fun h => hi (by rw [h,map_zero,mul_zero])
  have hnu : ¬ IsUnit (s i) := hs.ge (Ideal.subset_span (Set.mem_range_self _))
  have hp : 0 < b i := by
    have hd : (0 : ℝ) < b i := by rw [← hb];exact mul_pos hD ((hc (s i) hne).2.mpr hnu)
    exact_mod_cast hd
  have hh : (1 : ℝ) ≤ b i := by exact_mod_cast (show 1 ≤ b i by omega)
  rw [← hb] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (hc.nonneg hw _)).trans hle)
    hD.le)

lemma discrete_of_descent (hw : Weight X v) (hc : Center X v x)
    (s : Fin n → X.S.presheaf.stalk x)
    (hv : ∀ i, ∃ q : ℚ, v (germ X _ (s i)) = q)
    {r : ℕ} (t : Fin r → X.S.presheaf.stalk x) (ht : Ideal.span (Set.range t) =
      IsLocalRing.maximalIdeal _) (j : Fin r → Fin n) (hj : ∀ i, s (j i) = t i)
    (hp : p.Prime)
    (hdesc : ∀ f : X.S.presheaf.stalk x, f ≠ 0 →
      ∃ (g : X.S.presheaf.stalk x) (i : Fin n → Fin p),
        g ≠ 0 ∧ v (germ X _ f) =
          (p:ℝ) * v (germ X _ g) + ∑ l, (i l).val * v (germ X _ (s l))) :
    Discrete v := by
  obtain ⟨D,b,hD,hb⟩ := denominator _ hv
  have hlow := lower hw hc t ht.symm D hD (b ∘ j) (fun i => by
    rw [Function.comp_apply,← hb,hj])
  have hstep (m : ℕ) (f : X.S.presheaf.stalk x) (hf : f ≠ 0)
      (hm : D * v (germ X _ f) < (m:ℝ)+1) :
      ∃ z : ℤ, D * v (germ X _ f) = z := by
    induction m generalizing f with
    | zero =>
      have hu : IsUnit f := by
        by_contra h
        exact (hlow f hf h).not_gt (by simpa using hm)
      have hv0 : v (germ X _ f) = 0 :=
        le_antisymm (le_of_not_gt fun hp => (hc _ hf).2.mp hp hu) (hc.nonneg hw _)
      exact ⟨0,by simp [hv0]⟩
    | succ m ih =>
      obtain ⟨g,i,hg,he⟩ := hdesc f hf
      have hsum : 0 ≤ ∑ l, (i l).val * v (germ X _ (s l)) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (hc.nonneg hw _)
      have hle : 2 * (D * v (germ X _ g)) ≤ D * v (germ X _ f) := by
        rw [he,← mul_assoc,mul_comm 2,mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le) (hc.nonneg hw g)).trans
            (le_add_of_nonneg_right hsum)) hD.le
      rw [Nat.cast_succ] at hm
      obtain ⟨z,hz⟩ := ih g hg (by linarith [Nat.cast_nonneg (α := ℝ) m])
      refine ⟨p*z + ∑ l, (i l).val*b l,?_⟩
      rw [he,mul_add,mul_left_comm D (p:ℝ),hz,Finset.mul_sum]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [mul_left_comm D,hb]
  have hint (a : X.S.presheaf.stalk x) (ha : a ≠ 0) :
      ∃ z : ℤ, D * v (germ X _ a) = z := by
    obtain ⟨m,hm⟩ := exists_nat_gt (D * v (germ X _ a))
    exact hstep m a ha (by linarith)
  refine ⟨D⁻¹,inv_pos.mpr hD,fun f => ?_⟩
  by_cases hf : f = 0
  · exact ⟨0,by simp [hf,hw.1]⟩
  obtain ⟨a,c,ha,hc',he⟩ := germ_fraction x f hf
  obtain ⟨u,hu⟩ := hint a ha
  obtain ⟨w,hw'⟩ := hint c hc'
  have he' := congrArg v he
  rw [hw.2.2.1 _ _ hf (Scheme.algebraMap_functionField_ne_zero hc')] at he'
  refine ⟨u-w,?_⟩
  rw [Int.cast_sub,← hu,← hw',← mul_sub,inv_mul_cancel_left₀ hD.ne']
  exact eq_sub_of_add_eq he'

end Saturation

open Saturation
variable {k : Type u} [Field k] {X : Variety k} {p : ℕ}
attribute [local instance] Variety.scalars

theorem discrete_snc_eq [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hX : Regular X) (v : X.F → ℝ) (hv : ∀ f, ∃ q : ℚ, v f = q)
    (d : ℝ) (hd : Discrepancy X v d) (D : Divisor X) (x : X.S)
    (hs : SNCAt D x) (hc : Center X v x)
    (hD : ∀ P, x ∈ P.locus → D P ≤ 1) (h : Value v D d) : Discrete v := by
  by_cases ht : ∃ f, v f ≠ 0
  · have hw := hd.choose_spec.2.1.1
    obtain ⟨C⟩ := CrossingChart.of_snc hs
    have hle : d ≤ ∑ i, v (germ X _ (C.t i)) :=
      (h.unique hw hX.normal (C.value D (fun _ he => he) hc)).le.trans (C.upper_at hD hw hc)
    obtain ⟨_,hn⟩ := X.differentialDimension
    let := X.stalkScalars x
    obtain ⟨s,j,hj,hspan⟩ := X.parameters x hn C.t C.dim C.span
    have hle' : d ≤ ∑ i, v (germ X _ (s i)) := by
      refine hle.trans ?_
      calc
        _ = ∑ l ∈ Finset.univ.image j, v (germ X _ (s l)) := by
          rw [Finset.sum_image j.injective.injOn]
          simp [hj]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => hc.nonneg hw _)
    obtain ⟨hi,hh,_⟩ := Expansion.derivative_basis X x hn s hspan
    have hz (i) : germ X _ (s i) ≠ 0 := by
      intro e
      exact hi.ne_zero i (by rw [e,map_zero])
    have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
    obtain ⟨T⟩ := Operator.exists_of_regular hp hX hn
    have hB : BB.PowerCoordinates (germ X _ ∘ s) p := by
      intro f
      obtain ⟨b,hb,_⟩ := Expansion.powers hp _ hi hh f
      exact ⟨b,hb.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)⟩
    obtain ⟨a,ha⟩ := hB.frame k (CharP.cast_eq_zero X.F p) T.K.ω
    have ha' : a ≠ 0 := fun h => T.K.nz (by rw [ha,h,zero_smul])
    have he : LocalEquation T.K.K x a := by
      have ht : Comparison.wedge X (germ X _ ∘ s) = a⁻¹ • T.K.ω := by
        rw [ha,inv_smul_smul₀ ha']
        rfl
      simpa only [inv_inv] using canonicalParameterEquation hX.normal x s hspan T.K.ω T.K.nz
        T.K.coeff (inv_ne_zero ha') ht
    let P : Saturation.Coordinates T x := ⟨s,a,ha,he⟩
    exact discrete_of_descent hw hc s (fun i => hv _) C.t C.span j hj hp
      (P.descend hp hX hd hc ht hz hB hle')
  · push Not at ht
    exact ⟨1,one_pos,fun f => ⟨0,by simp [ht]⟩⟩

end BCHM.Graphs
end
