module

public import BCHM.Session3.ValMonomial
public import BCHM.Session3.ValPrime
public import BCHM.Session1.BBTraceOperator
public import BCHM.Session3.ValGeometry
import Mathlib.RingTheory.Nakayama
import BCHM.Session1.Restriction

/-! Realizing discrepancy tests by the Frobenius trace. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n p : ℕ}
  [CharP k p] {v : X.F → ℝ} {d : ℝ}
attribute [local instance] Variety.scalars

lemma trace_top (hp : p.Prime) (K : Frame X n) (T : X.F →+ X.F) (ht : BB.Extracts K p T)
    (g : Fin n → X.F) (c : X.F) (hc : c ≠ 0) (he : wedge X g = c • K.ω) :
    T ((c⁻¹ * ∏ i, g i)^(p-1)) = 1 := by
  have he' : K.ω = c⁻¹ • wedge X g := by rw [he,inv_smul_smul₀ hc]
  let j : Fin p := ⟨p-1,by have := hp.pos; omega⟩
  let b : (Fin n → Fin p) → X.F := fun i => if i = fun _ => j then c⁻¹ else 0
  have hb : c⁻¹ * (c⁻¹ * ∏ i, g i)^(p-1) = ∑ i, b i ^ p * ∏ l, g l ^ (i l).val := by
    rw [Finset.sum_eq_single (fun _ => j)]
    · rw [mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hp.pos,Finset.prod_pow]
      simp [b,j]
    · intro i _ hi
      simp [b,hi,zero_pow hp.ne_zero]
    · simp
  have h := ht.2 g _ he' _ b j (Nat.sub_add_cancel hp.pos) hb
  exact mul_left_cancel₀ (inv_ne_zero hc) (h.trans (by simp [b]))

lemma Test.saturate (hp : p.Prime) (hx : Regular X) (hv : Weight X v)
    (K : Frame X n) (T : X.F →+ X.F) (ht : BB.Extracts K p T)
    {b : ℝ} (hb : Value v K.K b) (H : Test K.K 0 v d) :
    ∃ f, T f = 1 ∧ ((p:ℝ)-1) * (d+b) ≤ v f := by
  obtain ⟨Y,hY,a,L,G,hL,hp',hG,y,m,u,β,hy,hd',ht',hβ,rfl⟩ := H
  obtain ⟨q,l,c,hc0,hl,hL',hform⟩ := Filtered.on_higher hx hY a K.dim K.ω K.nz
    K.coeff hL hp' u hd' ht'
  have hw := hv.pull a
  have hG' := hb.pull hv hx.normal a (show PullsTo a K.K G by simpa using hG)
  have hL'' : Value (v ∘ a.pull.symm) L (-(v c)) := by
    simpa only [Function.comp_apply,map_inv₀,RingEquiv.symm_apply_apply,hv.inverse]
      using Filtered.weight_value hy hL'
  have heqb := hβ.unique hw hY.normal (hL''.sub hw hG')
  let g i := a.pull.symm (germ Y y (q i))
  have h := trace_top hp K T ht g c hc0 hform
  have hn : c⁻¹ * ∏ i, g i ≠ 0 := by
    intro h'
    rw [h',zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt),map_zero] at h
    exact zero_ne_one h
  have hn' := right_ne_zero_of_mul hn
  refine ⟨_,h,?_⟩
  rw [hv.pow _ hn,hv.2.2.1 _ _ (inv_ne_zero hc0) hn',hv.inverse,
    hv.prod _ _ (Finset.prod_ne_zero_iff.mp hn'),Nat.cast_sub hp.pos,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  have hsum : (∑ i, v (a.pull.symm (germ Y y (u i)))) ≤ ∑ i, v (g i) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => v (g i)) (Finset.subset_univ (Finset.univ.image l))
      (fun i _ _ => hy.nonneg hw (q i))
    rw [Finset.sum_image l.injective.injOn] at hsub
    simpa only [g,hl] using hsub
  linarith only [heqb,hsum]

lemma discrepancy_of_trace (hp : p.Prime) (hx : Regular X) (hv : Centered X v)
    (K : Frame X n) (T : X.F →+ X.F) (ht : BB.Extracts K p T)
    {b : ℝ} (hb : Value v K.K b)
    (h : ∀ f, T f = 1 → v f ≤ ((p:ℝ)-1)*(d+b)) :
    ∃ e ≤ d, Discrepancy X v e := by
  have hK : SubPair K.K 0 :=
    ⟨hx.normal,⟨n,K.dim,K.ω,K.nz,K.coeff⟩,hx.realCartier _⟩
  let S := {r | Test K.K 0 v r}
  have hne : S.Nonempty := centered_test_exists hp hK hv
  have hu : d ∈ upperBounds S := by
    intro r hr
    obtain ⟨f,hf,hf'⟩ := Test.saturate hp hx hv.1 K T ht hb hr
    exact le_of_add_le_add_right (le_of_mul_le_mul_left (hf'.trans (h f hf))
      (sub_pos.mpr (by exact_mod_cast hp.one_lt)))
  exact ⟨sSup S,csSup_le hne hu,K.K,hK,hv,isLUB_csSup hne ⟨d,hu⟩⟩

end BCHM.Graphs
end
end

/-! Local p-coordinates lift across a regular parameter. This applies to
arbitrary lifts of coordinates on a smooth hypersurface. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs.Expansion
variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] {X : Variety k}
variable {n p : ℕ} [Fact p.Prime] [CharP R p]

abbrev mon (w : Fin n → R) (i : Fin n → Fin p) : R :=
  ∏ j, w j ^ (i j).val

abbrev powersImage (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Subring R := (frobenius R p).range

lemma power_span (w : Fin n → R) :
    BB.PowerCoordinates w p ↔
      Submodule.span (powersImage R p) (Set.range (mon (p := p) w)) = ⊤ := by
  constructor
  · intro hw
    apply top_unique
    intro a _
    obtain ⟨b,rfl⟩ := hw a
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (⟨b i ^ p,b i,rfl⟩ : powersImage R p)
        (Submodule.subset_span (Set.mem_range_self i))
  · intro he a
    obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (show a ∈ Submodule.span (powersImage R p) (Set.range (mon (p := p) w)) by rw [he];trivial)
    choose b hb using fun i => (f i).property
    refine ⟨b,hf.symm.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    change (f i).val * mon w i = b i^p * _
    rw [← hb,frobenius_def]

lemma powers_local [IsLocalRing R] : IsLocalRing (powersImage R p) := by
  have hunit (x : powersImage R p) (hx : IsUnit (x : R)) : IsUnit x := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy,frobenius_def] at hx
    have hy' : IsUnit y := (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp hx
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hy'
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,z,rfl⟩,Subtype.ext (by
      change x.val * frobenius R p z = 1
      rw [← hy,← map_mul,hz,map_one])⟩
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (a : R)).imp (hunit a) (hunit (1-a))

lemma power_lift [IsLocalRing R] [Module.Finite (powersImage R p) R]
    (r : R →+* S) (hr : Function.Surjective r) (t : R)
    (ht : t ∈ maximalIdeal R) (hk : RingHom.ker r = Ideal.span {t})
    (y : Fin n → R) (hy : BB.PowerCoordinates (r ∘ y) p) :
    BB.PowerCoordinates (Fin.cons t y) p := by
  let P := powersImage R p
  have : IsLocalRing P := powers_local
  let w : Fin (n+1) → R := Fin.cons t y
  let M := Submodule.span P (Set.range (mon (p := p) w))
  have hp := (Fact.out : p.Prime).pos
  have hmon (j : ℕ) (hj : j < p) (i : Fin n → Fin p) :
      t^j * mon y i ∈ M := by
    let a : Fin (n+1) → Fin p := Fin.cons ⟨j,hj⟩ i
    have he : mon w a = t^j * mon y i := by simp [mon,w,a,Fin.prod_univ_succ]
    exact Submodule.subset_span ⟨a,he⟩
  have hstep (a : R) : ∃ (u b : R), (∀ j < p, t^j * u ∈ M) ∧ a = u + t*b := by
    obtain ⟨f,hf⟩ := hy (r a)
    choose c hc using fun i => hr (f i)
    let u := ∑ i, c i ^ p * mon y i
    have h : a-u ∈ RingHom.ker r := by
      rw [RingHom.mem_ker,map_sub,sub_eq_zero,hf]
      simp [u,mon,hc]
    rw [hk,Ideal.mem_span_singleton] at h
    obtain ⟨b,hb⟩ := h
    refine ⟨u,b,?_,by rw [← hb];abel⟩
    intro j hj
    unfold u
    rw [Finset.mul_sum]
    exact M.sum_mem fun i _ => by
      rw [mul_left_comm]
      exact M.smul_mem (⟨c i ^ p,c i,rfl⟩ : P) (hmon j hj i)
  have hiter (m : ℕ) (hm : m ≤ p) (a : R) : ∃ b, a - t^m*b ∈ M := by
    induction m with
    | zero => exact ⟨a,by simp⟩
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      obtain ⟨c,u,hc,hu⟩ := hstep b
      refine ⟨u,?_⟩
      rw [hu] at hb
      convert M.add_mem hb (hc m hm) using 1
      ring
  have hle : (⊤ : Submodule P R) ≤ M ⊔ maximalIdeal P • (⊤ : Submodule P R) := by
    intro a _
    obtain ⟨b,hb⟩ := hiter p le_rfl a
    refine Submodule.mem_sup.mpr ⟨_,hb,t^p*b,?_,sub_add_cancel _ _⟩
    let τ : P := ⟨t^p,t,rfl⟩
    have hτ : τ ∈ maximalIdeal P := by
      rw [mem_maximalIdeal,mem_nonunits_iff]
      intro hu
      have hu' : IsUnit (t^p) := hu.map P.subtype
      exact (mem_nonunits_iff.mp ht) ((isUnit_pow_iff hp.ne').mp hu')
    exact Submodule.smul_mem_smul hτ (show b ∈ (⊤ : Submodule P R) from trivial)
  apply (power_span _).mpr
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (ringJacobson_eq_maximalIdeal P).symm.le hle)

variable [IsAlgClosed k] [CharP k p]
attribute [local instance] Variety.scalars

omit [Fact p.Prime] in
lemma local_power_coordinates (hp : p.Prime) (hx : Regular X) (x : X.S)
    (hd : topologicalKrullDim X.S = n) :
    ∃ z : Fin n → X.S.presheaf.stalk x, BB.PowerCoordinates z p := by
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (Z := closure {x}) ⟨x,subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  obtain ⟨w,hw⟩ := BB.coordinatesAtClosed hp hd y (hx y) hc 1 one_pos
  rw [pow_one] at hw
  obtain ⟨z,hz,_⟩ := BB.localizedCoordinates hp.pos hw (specializes_iff_mem_closure.mpr hy)
  exact ⟨z,hz⟩

lemma finite_powers (hp : p.Prime) (hx : Regular X) (x : X.S)
    [CharP (X.S.presheaf.stalk x) p] :
    Module.Finite (powersImage (X.S.presheaf.stalk x) p) (X.S.presheaf.stalk x) := by
  obtain ⟨_,hn⟩ := X.differentialDimension
  obtain ⟨z,hz⟩ := local_power_coordinates hp hx x hn
  rw [power_span] at hz
  exact ⟨hz ▸ Submodule.fg_span (Set.finite_range _)⟩

end BCHM.Graphs.Expansion
end
end

/-! The defect of the top Frobenius coefficient at a regular centre. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] {X : Variety k} {n p q : ℕ} {x : X.S}
  {v : X.F → ℝ} {d : ℝ}
attribute [local instance] Variety.scalars

/-- As in the calculation of the regular frame in BBTraceOperator,
power coordinates generate the canonical lattice at each prime through x. -/
private theorem equation_of_powers (hx : IsNormal X.S) (K : Frame X n) {x : X.S}
    (w : Fin n → X.S.presheaf.stalk x) (hq : 0 < q) (hchar : (q : X.F) = 0)
    (hw : BB.PowerCoordinates w q) (a : X.F) (ha : K.ω = a • wedge X
      (fun i => algebraMap _ X.S.functionField (w i))) : LocalEquation K.K x a := by
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  apply BB.equationOfOrder K.K x a ha0
  intro P hp
  obtain ⟨v,hv,he⟩ := BB.localizedCoordinates hq hw hp
  rw [← he] at ha
  let R := X.S.presheaf.stalk P.val
  let ι := algebraMap R X.S.functionField
  let z := fun i => ι (v i)
  have hω : wedge X z = a⁻¹ • K.ω := by rw [ha,inv_smul_smul₀ ha0]
  obtain ⟨m,hm,hmin⟩ := K.coeff P
  have hge := hmin.2 (show ord P a⁻¹ ∈ _ from
    ⟨z,a⁻¹,fun i => ⟨v i,rfl⟩,inv_ne_zero ha0,hω,rfl⟩)
  obtain ⟨y,b,hy,hb,hb',he'⟩ := hmin.1
  choose t ht using fun i => hy i
  obtain ⟨d,hd⟩ := hv.wedge (F := X.F) k hchar t
  have h : b = ι d * a⁻¹ := by
    apply smul_left_injective X.F K.nz
    change b • K.ω = (ι d * a⁻¹) • K.ω
    rw [← hb',mul_smul,← hω,← funext ht]
    exact hd
  have hd0 : d ≠ 0 := by intro hd'; apply hb; rw [h,hd',map_zero,zero_mul]
  have hnonneg : 0 ≤ ord P (ι d) := Scheme.ord_algebraMap_nonneg hd0
  rw [h,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hd0) (inv_ne_zero ha0),
    Scheme.ord_inv] at he'
  rw [ord,Scheme.ord_inv] at hge
  unfold ord ι R at hnonneg
  rw [hm,ord]
  exact congrArg Int.cast (show m = Scheme.ord a P.val by omega)



structure Operator (X : Variety k) (n p : ℕ) where
  K : Frame X n
  T : X.F →+ X.F
  extracts : BB.Extracts K p T

lemma Operator.exists_of_regular [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hx : Regular X) (hd : topologicalKrullDim X.S = n) : Nonempty (Operator X n p) := by
  obtain ⟨D,m,hd',ω,hω,hK⟩ := canonicalExists X hx.normal
  have : m = n := by exact_mod_cast hd'.symm.trans hd
  subst m
  let K : Frame X n := ⟨hd,ω,hω,D,hK⟩
  obtain ⟨T,hT,_⟩ := trace_exists hp hx K
  exact ⟨K,T,hT⟩

structure TopProjection (T : Operator X n p) (x : X.S) where
  z : Fin n → X.S.presheaf.stalk x
  hz : BB.PowerCoordinates z p
  a : X.F
  form : T.K.ω = a • wedge X (germ X _ ∘ z)
  equation : LocalEquation T.K.K x a

namespace TopProjection
variable {T : Operator X n p}

lemma of_coordinates [CharP k p] (hp : p.Prime) (hx : Regular X)
    (T : Operator X n p) (x : X.S)
    (z : Fin n → X.S.presheaf.stalk x) (hz : BB.PowerCoordinates z p) :
    ∃ P : TopProjection T x, P.z = z := by
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have hc : (p : X.F) = 0 := CharP.cast_eq_zero X.F p
  obtain ⟨a,ha⟩ := (BB.genericCoordinates hp.pos hz).frame k hc T.K.ω
  exact ⟨⟨z,hz,a,ha,equation_of_powers hx.normal T.K z hp.pos hc hz a ha⟩,rfl⟩

lemma ne (P : TopProjection T x) : P.a ≠ 0 := fun h =>
  T.K.nz (P.form.trans (by rw [h,zero_smul]))

def op (P : TopProjection T x) (f : X.F) : X.F := T.T (P.a^(p-1)*f)

lemma op_zero (P : TopProjection T x) : P.op 0 = 0 := by simp [op]

lemma op_apply (P : TopProjection T x) (j : Fin p) (hj : j.val+1 = p)
    (f : X.F) (c : (Fin n → Fin p) → X.F)
    (h : f = ∑ i, c i ^ p * ∏ l, germ X x (P.z l) ^ (i l).val) :
    P.op f = c (fun _ => j) := by
  apply mul_left_cancel₀ P.ne
  apply T.extracts.2 _ _ P.form _ (fun i => P.a*c i) j hj
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (show 0 < p by omega),h,Finset.mul_sum]
  simp only [Function.comp_apply,mul_pow,mul_assoc]

lemma op_regular (hp : p.Prime) (P : TopProjection T x)
    (f : X.S.presheaf.stalk x) : P.op (germ X x f) ∈ Set.range (germ X x) :=
  (T.extracts.onStalk T.K hp.pos x P.z P.hz P.a P.form).1 f

lemma upper [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : Regular X)
    (P : TopProjection T x) (hv : Divisorial X v) (hc : Center X v x)
    (hd : Discrepancy X v d) (f : X.F) (h : P.op f ≠ 0) :
    v f - ((p:ℝ)-1) * d ≤ (p:ℝ) * v (P.op f) := by
  have hf : f ≠ 0 := fun he => h (he ▸ P.op_zero)
  have hw := hd.choose_spec.2.1.1
  obtain ⟨W,hW,a,E,r,hr,he⟩ := hv
  have hcen := center_modified_prime a hW E hr he
  obtain ⟨V,hxV,hg⟩ := P.equation
  have hV : a.f E.val ∈ V := (hw.center_unique hcen hc).symm ▸ hxV
  have h' := trace_projection_on_prime hp hx a hW E T.K T.T T.extracts hg hV r hr v he d hd
    (P.a^(p-1)) f (pow_ne_zero _ P.ne) hf h
  rw [div_self (pow_ne_zero _ P.ne),hw.one,add_zero] at h'
  exact h'

/-- Clear one denominator, uniformly for every system of local power
coordinates at x. Their canonical equations have unit ratio. -/
lemma clear (hp : p.Prime) (hx : Regular X) (P : TopProjection T x)
    (hv : Weight X v) (hc : Center X v x) (f : X.F) (hf : T.T f = 1) :
    ∃ g : X.S.presheaf.stalk x, g ≠ 0 ∧
      ∀ Q : TopProjection T x, ∃ u : X.S.presheaf.stalk x, u ≠ 0 ∧
        Q.op (germ X x u) = germ X x g ∧
        v (germ X x u) - (p : ℝ) * v (germ X x g) = v f - ((p:ℝ)-1) * v P.a := by
  have hf' : f ≠ 0 := fun e => zero_ne_one (by rw [e,map_zero] at hf;exact hf)
  obtain ⟨s,g,hs,hg,he⟩ := germ_fraction x _ (div_ne_zero hf' (pow_ne_zero (p-1) P.ne))
  have hg' := Scheme.algebraMap_functionField_ne_zero hg
  refine ⟨g,hg,fun Q => ?_⟩
  obtain ⟨r,hr,hr'⟩ := Session1.ratio_unit hx.normal P.equation Q.equation
  let u := s * g^(p-1) * r^(p-1)
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ hg)) (pow_ne_zero _ hr.ne_zero)
  have heq : Q.a^(p-1) * germ X x u = germ X x g ^ p * f := by
    unfold u
    rw [map_mul,map_mul,map_pow,map_pow,hr',← he,div_pow]
    conv_rhs => rw [show germ X x g ^ p = germ X x g^(p-1) * germ X x g by
      rw [← pow_succ,Nat.sub_add_cancel hp.pos]]
    field_simp [P.ne,Q.ne]
  refine ⟨u,hu,by rw [op,heq,T.extracts.1,hf,mul_one],?_⟩
  have he' := congrArg v heq
  have hva : v Q.a = v P.a := (Filtered.weight_value hc Q.equation).unique hv hx.normal
    (Filtered.weight_value hc P.equation)
  rw [hv.2.2.1 _ _ (pow_ne_zero _ Q.ne) (Scheme.algebraMap_functionField_ne_zero hu),
    hv.2.2.1 _ _ (pow_ne_zero _ hg') hf',hv.pow _ Q.ne,hv.pow _ hg',hva,
    Nat.cast_sub hp.pos,Nat.cast_one] at he'
  linarith

variable [IsAlgClosed k] [CharP k p]

lemma saturate (hp : p.Prime) (hx : Regular X) (P : TopProjection T x)
    (hv : Weight X v) (hc : Center X v x) (h : Test T.K.K 0 v d) :
    ∃ f : X.S.presheaf.stalk x, f ≠ 0 ∧ P.op (germ X x f) ≠ 0 ∧
      ((p:ℝ)-1)*d ≤ v (germ X x f) - (p:ℝ) * v (P.op (germ X x f)) := by
  obtain ⟨f,hf,hf'⟩ := Test.saturate hp hx hv T.K T.T T.extracts
    (Filtered.weight_value hc P.equation) h
  obtain ⟨g,hg,h⟩ := P.clear hp hx hv hc f hf
  obtain ⟨u,hu,he,he'⟩ := h P
  refine ⟨u,hu,he.trans_ne (Scheme.algebraMap_functionField_ne_zero hg),?_⟩
  rw [he,he']
  linarith

lemma discrepancy (hp : p.Prime) (hx : Regular X) (P : TopProjection T x)
    (hv : Weight X v) (hc : Center X v x)
    (h : ∀ g : X.S.presheaf.stalk x, g ≠ 0 → ∃ Q : TopProjection T x,
      ∀ f : X.S.presheaf.stalk x, f ≠ 0 → Q.op (germ X x f) = germ X x g →
        v (germ X x f) - (p : ℝ) * v (germ X x g) ≤ ((p : ℝ)-1)*d) :
    ∃ e ≤ d, Discrepancy X v e := by
  refine discrepancy_of_trace hp hx ⟨hv,x,hc⟩ T.K T.T T.extracts
    (Filtered.weight_value hc P.equation) ?_
  intro f hf
  obtain ⟨g,hg,hh⟩ := P.clear hp hx hv hc f hf
  obtain ⟨Q,hQ⟩ := h g hg
  obtain ⟨u,hu,he,he'⟩ := hh Q
  have := hQ u hu he
  rw [he'] at this
  linarith

end TopProjection
end BCHM.Graphs
end
end
