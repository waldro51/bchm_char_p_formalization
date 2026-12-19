module

public import BCHM.BoundedSteps
public import BCHM.Session1.BBGround
public import BCHM.Session1.BoundedApproximation
public import BCHM.Session1.BoundedGraphChange
public import BCHM.Session1.BoundedInvariant
public import BCHM.Session1.BoundedIsolated
public import BCHM.Session1.BoundedJets
public import BCHM.Session1.BoundedMoving
public import BCHM.Session1.BoundedSeparation
public import BCHM.Session1.IntersectionData
public import BCHM.Types.Bounded
import BCHM.Session1.BBTraceOperator
import BCHM.Session1.BoundedAmple
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedOperator
import BCHM.Session1.BoundedPowers
import BCHM.Session1.FrameRelations
import BCHM.Session2.TraceCoordinates
import BCHM.Session3.Frames
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality

/-! # The full volume from an ample Cartier multiple -/
@[expose] public noncomputable section
open scoped Classical Topology
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
universe u
namespace BCHM.Bounded.Assembly
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X} {d : ℕ}
attribute [local instance] Variety.scalars

set_option maxHeartbeats 600000 in
lemma full_growth {h : ℕ} (hh : 0 < h) (A : ℕ → ℕ)
    (hin : ∀ᶠ i : ℕ in atTop, ∀ j, A j ≤ A (j+i)) {v : ℝ}
    (hv : Growth (fun n => A (n*h)) d v) : Growth A d (v/h^d) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 hin
  let f := fun m : ℕ => m/h-a
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((a+b)*h)] with m hm
    have := (Nat.le_div_iff_mul_le hh).mpr hm
    unfold f
    omega
  have hwin : ∀ᶠ m in atTop, f m*h+a ≤ m ∧ m+a ≤ (f m+(2*a+1))*h := by
    filter_upwards [eventually_ge_atTop (a*h)] with m hm
    have ha' := (Nat.le_div_iff_mul_le hh).mpr hm
    have hl := Nat.div_mul_le_self m h
    have hr : m < (m/h+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
    have h' : m/h = f m + a := (Nat.sub_add_cancel ha').symm
    rw [h',add_mul] at hl
    rw [h',add_mul,add_mul] at hr
    rw [add_mul,add_mul,two_mul,add_mul]
    have := Nat.le_mul_of_pos_right a hh
    omega
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)/f m) atTop (𝓝 (h:ℝ)) := by
    have hu := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.comp hf)).const_mul ((↑(2*a+1:ℕ) : ℝ)*h)
    have h' := (tendsto_const_nhds (x := (h:ℝ))).add hu
    rw [mul_zero,add_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
    · filter_upwards [hwin,hf.eventually (eventually_gt_atTop 0)] with m hm hp
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact_mod_cast (Nat.le_add_right _ _).trans hm.1
    filter_upwards [hwin,hf.eventually (eventually_gt_atTop 0)] with m hm hp
    change (m:ℝ)/f m ≤ h + ↑(2*a+1:ℕ)*h*(↑(f m):ℝ)⁻¹
    rw [div_le_iff₀ (by positivity),add_mul,mul_assoc _ _ (↑(f m):ℝ),inv_mul_cancel₀
      (by positivity),mul_one,mul_comm (h:ℝ),← add_mul]
    exact_mod_cast (Nat.le_add_right _ _).trans hm.2
  have ho (b : ℕ) : Tendsto (fun m => (d.factorial:ℝ) * A ((f m+b)*h) / (m:ℝ)^d)
      atTop (𝓝 (v/h^d)) := by
    have hn : (h:ℝ)^d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hh.ne')
    have h' := ((Jets.offset hv b).comp hf).div (hlim.pow d) hn
    apply h'.congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with m hm
    simp only [Pi.div_apply,Function.comp_apply,div_pow]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ho 0) (ho (2*a+1)) ?_ ?_
  · filter_upwards [hwin] with m hm
    simp only [add_zero]
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
      (Nat.cast_nonneg _)) (by positivity)
    simpa only [Nat.add_sub_of_le (by omega : f m*h ≤ m)]
      using ha (m-f m*h) (by omega) (f m*h)
  filter_upwards [hwin] with m hm
  apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    (Nat.cast_nonneg _)) (by positivity)
  simpa only [Nat.add_sub_of_le (by omega : m ≤ (f m+(2*a+1))*h)]
    using ha ((f m+(2*a+1))*h-m) (by omega) m

lemma ample_volume (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (ha : AbsoluteAmple D) (hq : QCartier D) :
    ∃ v, Volume D d v := by
  obtain ⟨h,hh,hc⟩ := hq
  obtain ⟨U,π,hu,hπ,ha'⟩ := Moving.ample_nsmul ha h hh
  obtain ⟨I,_,_,hg⟩ := Session1.intersection_data hx hp hu hπ hd
  let A := fun n => Module.finrank k (Submodule.span k (complete D n))
  have hvol : Growth (fun n => A (n*h)) d (I (fun _ => h • D)) := by
    apply (hg _ ⟨hc,ha'⟩).congr'
    filter_upwards with m
    have he : complete D (m*h) = complete (h • D) m := by
      rw [← nsmul_complete,← nsmul_complete (h • D),mul_smul]
    unfold A
    rw [he]
    rfl
  refine ⟨_,full_growth hh A ?_ hvol⟩
  obtain ⟨_,_,_,he⟩ := Loss.embedding_of_ample hx hp ha
  filter_upwards [ampleDominates hx ha 0] with m hm
  obtain ⟨z,hz,h'⟩ := hm
  have hz' : z ∈ complete D m := (unroundedSectionTest _ _ _ _ hz).mpr (fun Q _ => h' Q)
  intro n
  let V := Submodule.span k (complete D n)
  let W := Submodule.span k (complete D (n+m))
  have : Module.Finite k W := by
    unfold W
    rw [← nsmul_complete]
    exact finite_all hx hp he _
  let f := GrowthBound.shift k z hz
  have hle : V.map f.toLinearMap ≤ W := by
    unfold V W
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,rfl⟩
    change z*x ∈ _
    rw [mul_comm]
    exact Separation.cmul hx hz'
  have h := Submodule.finrank_mono hle
  rw [f.finrank_map_eq] at h
  exact h

end BCHM.Bounded.Assembly
end

/-! # Rank descent over an imperfect parameter field

A normalized family of Frobenius powers admits a basis whose transition
coefficients lie in the equalizer. Decomposing these coefficients using
a p-basis of the equalizer recovers a bound before Frobenius.
-/
@[expose] public noncomputable section
open scoped Classical
open Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant
variable {k F E : Type u} [Field k] [Field F] [Field E]
    {p b e : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem iterated_expansion [CharP F p] (hp : p.Prime) {t : Fin b → F}
    (ht : PowerBasis t p) (e : ℕ) :
    ∃ w : (Fin b → Fin (p^e)) → F, ∀ z : F, ∃ c : (Fin b → Fin (p^e)) → F,
      z = ∑ i, c i ^ (p^e) * w i := by
  haveI : Fact p.Prime := ⟨hp⟩
  let w := fun i : Fin b → Fin (p^e) => monomial t (fun j => (i j).val)
  refine ⟨w,Powers.span hp t ht e (fun z => ∃ c : (Fin b → Fin (p^e)) → F,
    z = ∑ i, c i ^ (p^e) * w i) ⟨0,by simp [zero_pow (pow_pos hp.pos e).ne']⟩ ?_ ?_⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨d,rfl⟩
    exact ⟨a+d,by simp [add_pow_char_pow,add_mul,Finset.sum_add_distrib]⟩
  intro y a ha
  let i := fun j => (⟨a j,ha j⟩ : Fin (p^e))
  refine ⟨fun x => if x = i then y else 0,?_⟩
  simp [ite_pow,ite_mul,zero_pow (pow_pos hp.pos e).ne',w,i]

theorem frobenius_lift [Algebra k F] [CharP k p] [CharP F p] (hp : p.Prime)
    (x : ι → F) (hi : LinearIndependent k x) (a : σ → F) (c : ι → σ → k)
    (hx : ∀ i, x i ^ (p^e) = ∑ j, algebraMap k F (c i j)^(p^e) * a j) :
    Fintype.card ι ≤ Fintype.card σ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : LinearIndependent k c := by
    apply Fintype.linearIndependent_iff.mpr
    intro r hr i
    apply Fintype.linearIndependent_iff.mp hi r _ i
    have h (j) : ∑ i, r i * c i j = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hr j
    apply (pow_eq_zero_iff (pow_pos hp.pos e).ne').mp
    rw [sum_pow_char_pow]
    simp_rw [Algebra.smul_def,mul_pow,hx,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,← mul_pow,← map_mul,← sum_pow_char_pow,← map_sum,h,
      map_zero,zero_pow (pow_pos hp.pos e).ne',zero_mul,Finset.sum_const_zero]
  simpa only [Module.finrank_pi] using hc.fintype_card_le_finrank

theorem independent_rank [Algebra k F] [Algebra F E] [CharP F p]
    (hp : p.Prime) (L : IntermediateField k F) [CharP L p] (t : Fin b → L) (ht : PowerBasis t p)
    (α : F →+* E) (hn : Normalized α (p^e)) (ha : Augments α)
    (hL : ∀ c, α c = algebraMap F E c → c ∈ L)
    (x : ι → F) (hi : LinearIndependent L x)
    (V : Submodule F E) [Module.Finite F V] (hV : ∀ i, α (x i)^(p^e) ∈ V) :
    Fintype.card ι ≤ (p^e)^b * finrank F V := by
  let q := p^e
  let w := fun i => α (x i)^q
  obtain ⟨κ,a,hin,hsp,ha'⟩ := exists_linearIndependent' F w
  letI := Fintype.ofInjective a hin
  have hex (i) : w i ∈ span F (Set.range (w ∘ a)) := by
    rw [hsp]
    exact subset_span (Set.mem_range_self _)
  choose d hd using fun i => (mem_span_range_iff_exists_fun F).mp (hex i)
  have hm (i j) : d i j ∈ L := hL _ (hn (x ∘ a) (d i) (x i) ha' (hd i) j)
  have he (i) : ∑ j, d i j * (x (a j))^q = x i ^ q := by
    apply ha _ _ _
    simpa only [map_pow,w,Function.comp_apply] using hd i
  obtain ⟨u,hu⟩ := iterated_expansion hp ht e
  choose r hr using fun i j => hu (⟨d i j,hm i j⟩ : L)
  let f := fun z : κ × (Fin b → Fin q) => (u z.2).val * x (a z.1)^q
  have hs : Fintype.card ι ≤ Fintype.card (κ × (Fin b → Fin q)) := by
    refine frobenius_lift (e := e) hp x hi f (fun i z => r i z.1 z.2) ?_
    intro i
    rw [Fintype.sum_prod_type,← he i]
    apply Finset.sum_congr rfl
    intro j _
    have h : d i j = ∑ z, algebraMap L F (r i j z) ^ q * (u z).val := by
      have hh := congrArg (algebraMap L F) (hr i j)
      simp only [map_sum,map_mul,map_pow] at hh
      exact hh
    rw [h,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
  have hle : Fintype.card κ ≤ finrank F V := by
    rw [← finrank_span_eq_card ha',hsp]
    exact Submodule.finrank_mono (span_le.mpr (Set.range_subset_iff.mpr hV))
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hs
  rw [mul_comm] at hs
  exact hs.trans (Nat.mul_le_mul_left _ hle)



theorem parameter_rank [Algebra k F] [Algebra F E] [CharP F p]
    (hp : p.Prime) (L : IntermediateField k F) [CharP L p] (t : Fin b → L) (ht : PowerBasis t p)
    (α : F →+* E) (hn : Normalized α (p^e)) (ha : Augments α)
    (hL : ∀ c, α c = algebraMap F E c → c ∈ L)
    (S : Set F) (V : Submodule F E) [Module.Finite F V] (hV : ∀ z ∈ S, α z ^(p^e) ∈ V) :
    Module.Finite L (span L S) ∧ finrank L (span L S) ≤ (p^e)^b * finrank F V := by
  obtain ⟨B,hB,he,hi⟩ := exists_linearIndependent L S
  let y := fun a : B => a.val
  have hy : LinearIndependent L y := hi
  let C := (p^e)^b * finrank F V
  have h (J : Finset B) : J.card ≤ C := by
    let u : Fin J.card → B := fun j => ((Finset.equivFin J).symm j).val
    have hu : Function.Injective u :=
      Subtype.val_injective.comp (Finset.equivFin J).symm.injective
    have h := independent_rank hp L t ht α hn ha hL (y ∘ u)
      (hy.comp u hu) V (fun j => hV _ (hB (u j).property))
    simpa only [Fintype.card_fin] using h
  letI := fintypeOfFinsetCardLe C h
  have hB' : Set.range y = B := Subtype.range_coe
  rw [← he,← hB']
  refine ⟨Module.Finite.span_of_finite _ (Set.finite_range _),?_⟩
  rw [finrank_span_eq_card hy]
  let u := (Fintype.equivFin B).symm
  simpa only [Fintype.card_fin] using independent_rank hp L t ht α hn ha hL (y ∘ u)
    (hy.comp u u.injective) V (fun j => hV _ (hB (u j).property))

end BCHM.Bounded.Assembly
end

/-! # A growth bound on all restricted anticanonical sections -/
@[expose] public noncomputable section
open scoped Classical Pointwise
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant GrowthBound Separation GraphChange Hasse
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X}
    {p b d f r e : ℕ} {a : X.F} {C : Diagonal K r} {w : ℝ}
attribute [local instance] Variety.scalars

def GradedBound {F E : Type u} [Field F] [Field E] [Algebra F E]
    (U : ℕ → Submodule F E) (f D : ℕ) : Prop :=
  ∃ (l : ℕ) (v : ℝ) (g : ℕ → ℕ), 0 < l ∧ v ≤ D ∧ Growth g f ((l:ℝ)^f*v) ∧
    ∀ j, Module.Finite F (U (j*l)) ∧ finrank F (U (j*l)) ≤ g j

def restricted_system (L : IntermediateField k X.F)
    (hr : FirstDegree K r) (ha : a ∈ complete (-K) r) (ha' : a ≠ 0) :
    Series L X.F where
  V i := span L (scaled (-K) r a i)
  one := subset_span (one_scaled ha 0)
  mul := by
    intro i j x hx y hy
    have h : span L (scaled (-K) r a i) * span L (scaled (-K) r a j) ≤
        span L (scaled (-K) r a (i+j)) := by
      rw [Submodule.span_mul_span]
      apply span_mono
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact scaled_mul hx hy
    exact h (Submodule.mul_mem_mul hx hy)
  mono := by
    intro i j hij
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact span_mono fun x hx => by simpa using scaled_mul hx (one_scaled ha n)
  top := by
    let M := IntermediateField.adjoin L (span L (scaled (-K) r a 1) : Set X.F)
    apply top_unique
    intro x hx0
    clear hx0
    have hx : x ∈ IntermediateField.adjoin k (scaled (-K) r a 1) := by
      rw [ratios_scaled hr.1.2 ha']
      trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (subset_span hy)
    | algebraMap c => exact M.algebraMap_mem (algebraMap k L c)
    | add _ _ _ _ h g => exact M.add_mem h g
    | mul _ _ _ _ h g => exact M.mul_mem h g
    | inv _ _ h => exact M.inv_mem h

lemma grow_const {g : ℕ → ℕ} (h : Growth g f w) (M : ℕ) :
    Growth (fun j => M * g j) f ((M:ℝ)*w) := by
  apply ((show Tendsto _ atTop _ from h).const_mul (M : ℝ)).congr
  intro j
  push_cast
  ring

variable [IsAlgClosed k] {y : C.Y.S} {τ : X.F →+* C.Y.F}
local instance : Algebra k (C.Y.S.presheaf.stalk y) := Hasse.scalars C y
local instance : Algebra X.F (C.Y.S.presheaf.stalk y) := stalkScalar C.Y y
local instance : Algebra X.F (C.Y.S.residueField y) := residueScalar C.Y y

theorem parameter_growth [CharP k p] [CharP X.F p] (hp : p.Prime) (P : Above C y τ)
    (hτ : MapsField C τ) (hr : FirstDegree K r) (ha : a ∈ complete (-K) r) (ha' : a ≠ 0)
    (hpr : IsHProjective X.toSpec) (hA : AbsoluteAmple C.L)
    (hw : DegreeAt C.L y f w) (hD : 2^f * w ≤ ((p^e:ℕ):ℝ))
    (hn : Normalized (projection P) (p^e)) (haug : Augments (projection P))
    (hb : b ≤ d) (hf : f ≤ d) (s : Fin b → parameters P) (hs : PowerBasis s p) :
    GradedBound (restricted_system (parameters P) hr ha ha').V f (Invariant.bound p d e) := by
  let L := parameters P
  have : CharP L p := CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨l,t,hl,_,ht,hg⟩ := hw
  have hp' := Moving.projective C hpr
  obtain ⟨_,_,_,he⟩ := Loss.embedding_of_ample C.normal hp' hA
  have h := grow_const (Loss.growth_scale hg q hq) (q^b)
  refine ⟨l,((q^b:ℕ):ℝ) * ((q:ℝ)^f*w),
    fun j => q^b * finrank X.F (span X.F (restrictions C.L (j*q*l) y (t^(j*q)))),hl,?_,?_,?_⟩
  · have hw0 : 0 ≤ w := nonneg_of_mul_nonneg_right (Loss.growth_nonneg hg) (by positivity)
    have hw1 : w ≤ (q:ℝ) := (le_mul_of_one_le_left hw0 (one_le_pow₀ (by norm_num))).trans hD
    unfold Invariant.bound
    rw [← mul_assoc]
    exact_mod_cast (mul_le_mul (mul_le_mul (Nat.cast_le.mpr (Nat.pow_le_pow_right hq hb))
      (pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ q) hf) (by positivity) (by positivity))
      hw1 hw0 (by positivity))
  · rw [show (l:ℝ)^f * ((↑(q^b:ℕ):ℝ) * ((q:ℝ)^f*w)) =
        (↑(q^b:ℕ):ℝ) * ((q:ℝ)^f*((l:ℝ)^f*w)) by ring]
    exact h

  intro j
  have ht' := Loss.power_equation (Loss.from_eqn ht) (j*q)
  rw [← mul_smul] at ht'
  obtain ⟨hfin,hbound⟩ := compare_rank P hτ hr ha ha' _ ht' (by
    rw [← nsmul_complete];exact finite_all C.normal hp' he _)
  let S := systemSeries P hr ha ha'
  have hh (z) (hz : z ∈ scaled (-K) r a (j*l)) : projection P z^q ∈ S.V (j*q*l) := by
    have hz' : projection P z ∈ S.V (j*l) := subset_span ⟨_,hz,rfl⟩
    have hpow (i : ℕ) : projection P z^i ∈ S.V (i*(j*l)) := by
      induction i with
      | zero => rw [zero_mul,pow_zero];exact S.one
      | succ i ih => rw [pow_succ,Nat.succ_mul];exact S.mul _ _ _ ih _ hz'
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hpow q
  obtain ⟨hV,hV'⟩ := parameter_rank hp L s hs _ hn haug (fun _ h => h) _ _ hh
  exact ⟨hV,hV'.trans (Nat.mul_le_mul_left _ hbound)⟩

end BCHM.Bounded.Assembly
end

/-! # Bounded homogeneous coordinates from a series of bounded growth -/
@[expose] public noncomputable section
open scoped Classical Pointwise Topology
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant
open GrowthBound (size)
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
    {f D : ℕ}

lemma projection_degree_of_basis (S : Series F E)
    {v : Fin f → E} (hv : ∀ i, v i ∈ S.V 1) (hi : AlgebraicIndependent F v)
    {h : ℕ} {A : ℕ → ℕ} {w : ℝ}
    (hh : 0 < h) (hg : Growth A f ((h:ℝ)^f * w))
    (hb : ∀ m, Module.Finite F (S.V (m*h)) ∧ finrank F (S.V (m*h)) ≤ A m)
    (hD : 2^f * w ≤ D) :
    Module.Finite (IntermediateField.adjoin F (Set.range v)) E ∧
      finrank (IntermediateField.adjoin F (Set.range v)) E ≤ D := by
  let L := IntermediateField.adjoin F (Set.range v)
  have h : Module.rank L E < ((D+1:ℕ) : Cardinal) := by
    by_contra! hn
    obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_rank hn
    obtain ⟨N,hN⟩ := S.growth_lower hv hi u hu
    have hl : ((D:ℝ)+1)*h^f ≤ (2:ℝ)^f*((h:ℝ)^f*w) := by
      have hg' := Loss.growth_scale hg 2 (by decide)
      rw [Nat.cast_ofNat] at hg'
      apply ge_of_tendsto (show Tendsto _ atTop _ from hg')
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with m hm hm'
      have h' := hN (m*h) (m*2*h) (by
        have := hm'.trans (Nat.le_mul_of_pos_right m hh)
        rw [mul_right_comm,mul_two]
        omega) (hb _).1
      have h'' : ((D:ℝ)+1) * Fintype.card (Sym (Fin (f+1)) (m*h)) ≤ A (m*2) := by
        exact_mod_cast h'.trans (hb _).2
      rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm (h:ℝ),← Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (size f (m*h)) (by positivity : 0 ≤ (D:ℝ)+1)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h'' (by positivity))
    have h' : ((D:ℝ)+1) ≤ 2^f*w := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (h:ℝ)^f)
      rwa [mul_right_comm,mul_assoc]
    linarith
  have := Module.finite_of_rank_lt_nat h
  exact ⟨this,Nat.lt_succ_iff.mp (by rw [← finrank_eq_rank] at h; exact_mod_cast h)⟩

lemma complete_coordinates (S : Series F E) (D : ℕ)
    (U : Finset E) (hU : ∀ x ∈ U, x ∈ S.V 1)
    (hL : Module.Finite (IntermediateField.adjoin F (U : Set E)) E)
    (hD : finrank (IntermediateField.adjoin F (U : Set E)) E ≤ D) :
    ∃ V : Finset E, V.card ≤ U.card + D ∧ (∀ x ∈ V, x ∈ S.V 1) ∧
      IntermediateField.adjoin F (V : Set E) = ⊤ := by
  induction D generalizing U with
  | zero =>
    have h : 0 < finrank (IntermediateField.adjoin F (U : Set E)) E := Module.finrank_pos
    omega
  | succ D ih =>
    let L := IntermediateField.adjoin F (U : Set E)
    by_cases h : L = ⊤
    · exact ⟨U,by omega,hU,h⟩
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ S.V 1, x ∉ L := by
      by_contra! hn
      exact h (top_unique (S.top ▸ IntermediateField.adjoin_le_iff.mpr hn))
    let V := insert x U
    let M := IntermediateField.adjoin F (V : Set E)
    have hl : L < M := by
      refine lt_of_le_of_ne (IntermediateField.adjoin.mono _ _ _ (Finset.subset_insert _ _)) ?_
      intro e
      exact hx' (e.symm ▸ (show x ∈ M from IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self _ _)))
    have hd : finrank M E ≤ D := Nat.le_of_lt_succ
      ((IntermediateField.finrank_lt_of_gt hl).trans_le hD)
    have hm : Module.Finite M E := by
      letI := (IntermediateField.inclusion hl.le).toAlgebra
      haveI : IsScalarTower L M E := .of_algebraMap_eq' rfl
      exact FiniteDimensional.right L M E
    have hv (y) (hy : y ∈ V) : y ∈ S.V 1 := by
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact hx
      exact hU _ h
    obtain ⟨W,hW,hw,he⟩ := ih V hv hm hd
    have : V.card ≤ U.card+1 := Finset.card_insert_le _ _
    exact ⟨W,by omega,hw,he⟩

theorem coordinates_of_bound (S : Series F E) (hd : Algebra.trdeg F E = f)
    (hb : GradedBound S.V f D) :
    ∃ (n : ℕ) (s : Fin n → E), 0 < n ∧ n ≤ f + 2^f*D + 1 ∧
      (∀ i, s i ≠ 0) ∧ (∀ i, s i ∈ S.V 1) ∧
      IntermediateField.adjoin F (ratios (Set.range s)) = ⊤ := by
  obtain ⟨h,w,A,hh,hw,hg,ha⟩ := hb
  obtain ⟨v,hv,hi⟩ := S.basis hd
  obtain ⟨hL,hD⟩ := projection_degree_of_basis S hv hi hh hg ha
    (D := 2^f*D) (by push_cast; exact mul_le_mul_of_nonneg_left hw (by positivity))
  let U := Finset.univ.image v
  have hU : (U : Set E) = Set.range v := by simp [U]
  have hu : U.card ≤ f := by simpa using Finset.card_image_le (f := v) (s := Finset.univ)
  have hu' (x) (hx : x ∈ U) : x ∈ S.V 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv _
  rw [← hU] at hL hD
  obtain ⟨W,hW,hw,he⟩ := complete_coordinates S _ U hu' hL hD
  let Z := insert 1 (W.erase 0)
  let e : Fin Z.card ≃ Z := (Finset.equivFin Z).symm
  let s : Fin Z.card → E := fun i => (e i).val
  have hs : Set.range s = (Z : Set E) := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr (fun i => (e i).property)) ?_
    intro x hx
    exact ⟨e.symm ⟨x,hx⟩,by simp [s]⟩
  refine ⟨Z.card,s,Finset.card_pos.mpr ⟨1,Finset.mem_insert_self _ _⟩,?_,?_,?_,?_⟩
  · have hZ : Z.card ≤ (W.erase 0).card + 1 := Finset.card_insert_le _ _
    have : (W.erase 0).card ≤ W.card := Finset.card_erase_le
    omega
  · intro i
    have hi : s i ∈ Z := (e i).property
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h];exact one_ne_zero
    exact (Finset.mem_erase.mp h).1
  · intro i
    have hi : s i ∈ Z := (e i).property
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h];exact S.mono (Nat.zero_le 1) S.one
    exact hw _ (Finset.mem_erase.mp h).2
  rw [hs]
  apply top_unique
  rw [← he]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  by_cases h : x = 0
  · rw [h];exact zero_mem _
  exact IntermediateField.subset_adjoin _ _ ⟨x,Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨h,hx⟩),1,Finset.mem_insert_self _ _,one_ne_zero,(div_one _).symm⟩

end BCHM.Bounded.Assembly
end

/-! # Algebra of the anticanonical series over a parameter field -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Submodule
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Assembly
variable {k L : Type u} [Field k] [Field L] {X : Variety k} {W : Variety L}
    {K : Divisor X} {r d : ℕ} {ε : ℝ}
attribute [local instance] Variety.scalars
variable (K) (τ : X.F ≃+* W.F)

theorem restricted_linear (i) (x) (hx : x ∈ RestrictedSeries K τ i)
    (y) (hy : y ∈ RestrictedSeries K τ i) :
    x+y ∈ RestrictedSeries K τ i ∧ ∀ a : L, a • x ∈ RestrictedSeries K τ i :=
  ⟨(span L _).add_mem hx hy, fun a => (span L _).smul_mem a hx⟩

theorem restricted_member (i) (x) (hx : x ∈ complete (-K) i) :
    τ x ∈ RestrictedSeries K τ i :=
  subset_span (Set.mem_image_of_mem τ hx)

theorem restricted_multiplicative : Multiplicative (RestrictedSeries K τ) := by
  refine ⟨by simpa using restricted_member K τ 0 1 (Or.inr (by simp [ord])),?_⟩
  intro i j x hx y hy
  have hm : span L (τ '' complete (-K) i) * span L (τ '' complete (-K) j) ≤
      span L (τ '' complete (-K) (i+j)) := by
    rw [Submodule.span_mul_span]
    apply span_mono
    rintro z hz
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
    exact ⟨a*b,Separation.cmul ha hb,map_mul τ _ _⟩
  exact hm (Submodule.mul_mem_mul hx hy)

theorem restricted_birational (hτ : ∀ c : k, ∃ u : L, τ (algebraMap k X.F c) = algebraMap L W.F u)
    (hr : FirstDegree K r) :
    BirationalSeries W (RestrictedSeries K τ r) := by
  let F := IntermediateField.adjoin L (ratios (RestrictedSeries K τ r))
  apply top_unique
  intro z hz0
  clear hz0
  obtain ⟨a,rfl⟩ := τ.surjective z
  have ha : a ∈ IntermediateField.adjoin k (ratios (complete (-K) r)) := by
    rw [show IntermediateField.adjoin k (ratios (complete (-K) r)) = ⊤ from hr.1.2]
    trivial
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,hs,t,ht,hn,rfl⟩ := hx
    exact IntermediateField.subset_adjoin _ _ ⟨τ s,restricted_member K τ _ _ hs,τ t,
      restricted_member K τ _ _ ht,(map_ne_zero_iff _ τ.injective).mpr hn,map_div₀ τ _ _⟩
  | algebraMap c =>
    obtain ⟨u,hu⟩ := hτ c
    rw [hu]
    exact F.algebraMap_mem u
  | add _ _ _ _ h g => rw [map_add];exact F.add_mem h g
  | mul _ _ _ _ h g => rw [map_mul];exact F.mul_mem h g
  | inv _ _ h => rw [map_inv₀];exact F.inv_mem h

theorem restricted_eventual (h : Fano K d ε) :
    ∀ᶠ j : ℕ in atTop, ∃ z ∈ RestrictedSeries K τ j, z ≠ 0 := by
  filter_upwards [ampleDominates h.1 h.2.2.2.2.2.1 0] with j hj
  obtain ⟨s,hs,hj⟩ := hj
  exact ⟨τ s,restricted_member K τ _ _ ((unroundedSectionTest _ _ _ _ hs).mpr (fun Q _ => hj Q)),
    (map_ne_zero_iff _ τ.injective).mpr hs⟩

theorem restricted_nonzero (hd : 0 < d) (h : Fano K d ε) (hr : FirstDegree K r) :
    ∃ z ∈ RestrictedSeries K τ r, z ≠ 0 := by
  by_contra! hn
  have he : ratios (complete (-K) r) = ∅ := by
    ext z
    refine ⟨?_,fun h => h.elim⟩
    rintro ⟨s,hs,t,ht,ht',_⟩
    exact ((map_ne_zero_iff _ τ.injective).mpr ht' (hn _ (restricted_member K τ _ _ ht))).elim
  have hh := hr.1.2
  rw [BirationalSeries,he,IntermediateField.adjoin_empty] at hh
  have : Algebra.IsAlgebraic k X.F := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField k X.F)
      by rw [hh]; trivial)
    rw [← hc]
    exact isAlgebraic_algebraMap _
  have hz := h.2.2.1
  rw [X.genericDimension.2,trdeg_eq_zero_iff.mpr this] at hz
  simp at hz
  have hd0 : 0 = d := by simpa [eq_comm] using hz
  exact hd.ne hd0

end BCHM.Bounded.Assembly
end

/-! # Selecting a component common to three jet slopes

Work with a finite sequence of thresholds. Each failure to find a common
component strictly increases the dimension of a component through the
diagonal, so at most d thresholds need to be prepared.
-/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Bounded.Assembly
open Separation
variable {k : Type u} [Field k] {X : Variety k} {L : Divisor X}
  {d f g : ℕ} {x y z : X.S} {U V : Set X.S}

lemma stable_mono (L : Divisor X) (x : X.S) : Monotone (stableBase L x) := by
  intro i j hij y hy m hm hc s hs
  refine hy m hm hc s ⟨hs.1,?_⟩
  obtain ⟨t,ht,w,hw,he⟩ := hs.2
  exact ⟨t,ht,w,Ideal.pow_le_pow_right (Nat.mul_le_mul_left m hij) hw,he⟩

lemma dimension_upper (hd : topologicalKrullDim X.S = d) (hy : maximalThrough U x y f)
    (hxz : x ∈ closure ({z} : Set X.S)) (hz : closure ({z} : Set X.S) ⊆ U)
    (hg : topologicalKrullDim (closure ({z} : Set X.S)) = g) : g ≤ f := by
  let P := fun i : ℕ => ∃ w, closure ({z} : Set X.S) ⊆ closure ({w} : Set X.S) ∧
    closure ({w} : Set X.S) ⊆ U ∧ topologicalKrullDim (closure ({w} : Set X.S)) = i
  let b := Nat.findGreatest P d
  have h : P g := ⟨z,Set.Subset.rfl,hz,hg⟩
  have hg' := (Loss.codimension hd hg).1
  obtain ⟨w,hw,hw',hb⟩ := Nat.findGreatest_spec hg' h
  refine (Nat.le_findGreatest hg' h).trans ?_
  suffices hc : componentAt U x w by
    have hle := hy.2.2 w hc
    rw [hb] at hle
    exact_mod_cast hle
  refine ⟨hw hxz,hw',?_⟩
  intro t ht ht'
  by_contra hn
  have hlt : w < t := lt_of_le_not_ge
    (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr (ht (subset_closure rfl))))
    (fun h => hn ((Scheme.le_iff_specializes.mp h).antisymm
      (specializes_iff_mem_closure.mpr (ht (subset_closure rfl)))).eq)
  obtain ⟨i,hi⟩ := cldim hd t
  exact (strict hd hb hi hlt).not_ge (Nat.le_findGreatest (Loss.codimension hd hi).1
    (show P i from ⟨t,hw.trans ht,ht',hi⟩))

lemma intermediate (hd : topologicalKrullDim X.S = d)
    (hy : maximalThrough U x y f) (hz : maximalThrough V x z f)
    (W : Set X.S) (h : U ⊆ W) (h' : W ⊆ V) : maximalThrough W x y f := by
  refine ⟨⟨hy.1.1,hy.1.2.1.trans h,?_⟩,hy.2.1,fun t ht => ?_⟩
  · intro t ht ht'
    by_contra hn
    have hlt : y < t := lt_of_le_not_ge
      (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr (ht (subset_closure rfl))))
      (fun hh => hn ((Scheme.le_iff_specializes.mp hh).antisymm
        (specializes_iff_mem_closure.mpr (ht (subset_closure rfl)))).eq)
    obtain ⟨i,hi⟩ := cldim hd t
    exact (strict hd hy.2.1 hi hlt).not_ge
      (dimension_upper hd hz (ht hy.1.1) (ht'.trans h') hi)
  obtain ⟨i,hi⟩ := cldim hd t
  rw [hi]
  exact_mod_cast dimension_upper hd hz ht.1 (ht.2.1.trans h') hi

theorem threshold (d : ℕ) (jump : ℕ → ℕ) (hn : ∀ i, 2*i < jump i) :
    ∃ N : ℕ, ∀ (k : Type u) [Field k] (X : Variety k) (L : Divisor X) (x : X.S),
    topologicalKrullDim X.S = d →
    (∀ j, 2*d+1 < j → j ≤ N → ∃ (y : X.S) (f : ℕ), 0 < f ∧ f < d ∧
      maximalThrough (stableBase L x j) x y f) →
    ∃ B : ℕ, 2*d+1 < B ∧ jump B ≤ N ∧ ∃ (y : X.S) (f : ℕ), 0 < f ∧ f < d ∧
      ∀ j ∈ ({B,2*B,jump B} : Set ℕ), maximalThrough (stableBase L x j) x y f := by
  let b := fun n => jump^[n] (2*d+2)
  have he (i) : b (i+1) = jump (b i) := Function.iterate_succ_apply' _ _ _
  have hm : StrictMono b := strictMono_nat_of_lt_succ fun i => by rw [he]; have := hn (b i); omega
  have hb (i) : 2*d+1 < b i := (show 2*d+1 < b 0 from by simp [b]).trans_le (hm.monotone (Nat.zero_le i))
  refine ⟨b d,?_⟩
  intro k _ X L x hd hx
  choose y f hf hf' h using fun i : Fin (d+1) => hx (b i.val) (hb _) (hm.monotone (by omega))
  have hm' (i j : Fin (d+1)) (hij : i ≤ j) : f i ≤ f j := by
    refine dimension_upper hd (h j) (h i).1.1 ((h i).1.2.1.trans ?_) (h i).2.1
    exact stable_mono L x (hm.monotone hij)
  obtain ⟨i,hi⟩ : ∃ i : Fin d, f i.castSucc = f i.succ := by
    by_contra! hh
    have hg (j : ℕ) (hj : j ≤ d) : j < f ⟨j,by omega⟩ := by
      induction j with
      | zero => exact hf _
      | succ j ih =>
        let i : Fin d := ⟨j,hj⟩
        have h₁ : j < f i.castSucc := ih (by omega)
        have h₂ := lt_of_le_of_ne (hm' i.castSucc i.succ (Fin.castSucc_le_succ i)) (hh i)
        exact lt_of_le_of_lt h₁ h₂
    exact (hg d le_rfl).not_ge (hf' _).le
  have h₀ := h i.castSucc
  have h₁ := h i.succ
  rw [← hi] at h₁
  refine ⟨b i.val,hb _,?_,y i.castSucc,f i.castSucc,hf _,hf' _,?_⟩
  · rw [← he]; exact hm.monotone i.isLt
  intro j hj
  apply intermediate hd h₀ h₁
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    exact stable_mono L x (by rw [Fin.val_castSucc]; have := hn (b i.val); omega)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
  exact stable_mono L x (by rw [Fin.val_succ,he]; have := hn (b i.val); omega)

end BCHM.Bounded.Assembly
end

/-! # Construction of the diagonal system for a Fano variety -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u
namespace BCHM.Bounded.Assembly
open GraphChange GrowthBound
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K : Divisor X}
  {ε : ℝ} {d r : ℕ}
attribute [local instance] Variety.scalars

theorem diagonal (h : Fano K d ε) (hr : FirstDegree K r) :
    ∃ (C : Diagonal K r) (v : ℝ), Volume C.L d v := by
  obtain ⟨Y,G⟩ := BB.Line.extendGround h.1 h.2.1 X.F
  obtain ⟨G⟩ := G
  let σ := G.square.lift (X.S.fromSpecStalk (genericPoint X.S)) (𝟙 _)
    (by rw [generic_map,Category.id_comp])
  let D := r • (-K)
  let H := G.pull D
  obtain ⟨n,hn,hc⟩ := h.2.2.2.2.1
  have hc' : Cartier (n • D) := by
    unfold D
    rw [smul_comm,smul_neg]
    exact Generation.cartier_nat (Session1.cartier_neg hc) _
  have hH : Cartier (n • H) := by
    unfold H
    rw [← map_nsmul]
    exact G.pull_cartier hc'
  have hη := Session1.generic_image G.generic
  have hG (t : X.F) : ∃ z : X.S.presheaf.stalk (G.f (genericPoint Y.S)),
      algebraMap _ X.S.functionField z = t ∧ G.f.stalkMap (genericPoint Y.S) z = G.i t := by
    obtain ⟨z,hz⟩ : ∃ z : X.S.presheaf.stalk (G.f (genericPoint Y.S)),
        algebraMap _ X.S.functionField z = t := by
      rw [hη]
      refine ⟨t,?_⟩
      change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t = t
      rw [X.S.presheaf.stalkSpecializes_refl]
      rfl
    refine ⟨z,hz,?_⟩
    have he := Session1.compatible_stalk G.generic (genericPoint Y.S) z
    change Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S))
      (G.f.stalkMap (genericPoint Y.S) z) = _ at he
    rw [Y.S.presheaf.stalkSpecializes_refl,hz] at he
    exact he
  let x := σ (closedPoint X.F)
  have hQ (Q : Prime Y) : ∃ (t : X.F) (s : Y.F),
      LocalEquation (n • D) (G.f Q.val) t ∧
      (∃ z : X.S.presheaf.stalk (G.f (genericPoint Y.S)), algebraMap _ X.S.functionField z = t ∧
        G.f.stalkMap (genericPoint Y.S) z = s) ∧ s ≠ 0 ∧ (n • H) Q = (ord Q s : ℝ) := by
    obtain ⟨t,ht⟩ := Session1.frames_of_cartier hc' (G.f Q.val)
    obtain ⟨U,hU,ht',he⟩ := G.pull_frames _ Q.val t ht
    exact ⟨t,G.i t,ht,hG t,ht',by unfold H; rw [← map_nsmul]; exact he Q hU⟩
  let C : Diagonal K r := ⟨Y,G.f,G.square,σ,G.square.lift_snd _ _ _,G.square.lift_fst _ _ _,
    x,⟨_,rfl⟩,H,⟨n,hn,hH,hc',hQ⟩,G.normal⟩
  refine ⟨C,ample_volume C.normal G.projective ((Moving.dimension C).trans h.2.2.1)
    (Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1) ⟨n,hn,hH⟩⟩

end BCHM.Bounded.Assembly
end

/-! # Absolute case as the generic component of the diagonal system -/
@[expose] public noncomputable section
open scoped Classical Topology
open AlgebraicGeometry CategoryTheory Filter Stacks.HProjective TopologicalSpace Submodule Module
universe u
namespace BCHM.Bounded.Assembly
open GrowthBound
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {x y : X.S}
  {d h n : ℕ} {v w : ℝ} {s : Fin n → X.F}

theorem restriction_bound (hv : Volume H d v) (hw : DegreeAt H y d w)
    (hfin : ∀ m, Module.Finite k (span k (complete H m))) : w ≤ v := by
  letI := stalkScalar X y
  letI := residueScalar X y
  obtain ⟨l,t,hl,_,_,hg⟩ := hw
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<l^d)
  apply le_of_tendsto_of_tendsto' hg (Loss.growth_scale hv l hl)
  intro m
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  let i := stalkInclusion X y
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective _ X.S.functionField
  obtain ⟨g,hg⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let V := span k (complete H (m*l))
  let f := (stalkResidue X y).toLinearMap.comp (g.comp (LinearMap.mulRight k (t^m)))
  have hle : span k (restrictions H (m*l) y (t^m)) ≤ V.map f := by
    apply span_le.mpr
    rintro _ ⟨s,hs,z,hz,rfl⟩
    refine ⟨s,subset_span hs,?_⟩
    change X.S.residue y (g (s*t^m)) = _
    rw [← hz]
    exact congrArg _ (DFunLike.congr_fun hg z)
  have := hfin (m*l)
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le f V)

theorem high_slopes (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (x : X.S) (hv : Volume H d v) (hh : 0 < h) (he : Embedding (h • H) s) :
    ∃ B : ℕ, ∀ j : ℕ, B ≤ j → ∀ m : ℕ, 0 < m → ∀ z ∈ jets H x j m, z = 0 := by
  obtain ⟨i,hi⟩ := he.2.2.1 x
  have hl : Volume (h • H) d ((h:ℝ)^d*v) := by
    have hg := Loss.growth_scale hv h hh
    have h' (m : ℕ) : complete (h • H) m = complete H (m*h) := by
      rw [← nsmul_complete,← nsmul_complete H,mul_smul m h H]
    unfold Volume
    convert hg using 1
    funext m
    rw [h']
  obtain ⟨B,hB⟩ := exists_nat_gt ((h:ℝ)^d*v)
  refine ⟨B,fun j hj m hm z hz => ?_⟩
  by_contra hn
  have hh' := GraphChange.jet_power hz h
  have ht : z^h ∈ complete (m • (h • H)) 1 := by
    rw [← mul_smul,mul_comm,nsmul_complete]
    exact hh'.1
  obtain ⟨r,hr,ho⟩ := Jets.order_volume hx hp _ hl hd hd' he x i hi m _ ht (pow_ne_zero _ hn)
  have heq : LocalEquation ((h*m) • H) x ((s i)⁻¹ ^ m) := by
    rw [mul_comm,mul_smul]
    apply Loss.power_equation
    obtain ⟨hn,U,hU,h⟩ := hi
    refine ⟨U,hU,inv_ne_zero hn,fun P hP => ?_⟩
    have ht := h P hP
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    rw [Nat.cast_one,one_mul,ord] at ht
    linarith
  have hvan := Loss.vanishing hx heq hh'.2 r (by rw [hr,inv_pow,div_eq_mul_inv,mul_comm])
  have hbound := ho _ hvan
  have h₁ : (m:ℝ) * ((h:ℝ)^d*v) < (m:ℝ) * j :=
    mul_lt_mul_of_pos_left (hB.trans_le (Nat.cast_le.mpr hj)) (by positivity)
  have h₂ : (m:ℝ) * j ≤ ((h*m*j:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left m hh)
  exact (h₁.trans_le h₂).not_ge hbound

theorem full_component (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (x : X.S) (hv : Volume H d v) (ha : AbsoluteAmple H) (hc : QCartier H) :
    ∃ (B : ℕ) (w : ℝ), w ≤ v ∧ DegreeAt H (genericPoint X.S) d w ∧
      ∀ j : ℕ, B ≤ j → maximalThrough (stableBase H x j) x (genericPoint X.S) d ∧
        ∀ m : ℕ, 0 < m → ∀ z ∈ jets H x j m, z = 0 := by
  obtain ⟨a,ha',hc⟩ := hc
  obtain ⟨b,hb,n,s,hs,_⟩ := ((eventually_gt_atTop 0).and
    (Moving.ample_embedding hx hp (Moving.ample_nsmul ha a ha') hc)).exists
  rw [← mul_smul] at hs
  have hdim : topologicalKrullDim (closure ({genericPoint X.S} : Set X.S)) = d := by
    rw [(genericPoint_spec X.S).def,(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,hd]
  obtain ⟨w,hw⟩ := Moving.degreeAt hx hdim (Nat.mul_pos hb ha') hs
  obtain ⟨B,hB⟩ := high_slopes hx hp hd hd' x hv (Nat.mul_pos hb ha') hs
  refine ⟨B,w,restriction_bound hv hw (fun m => ?_),hw,fun j hj =>
    ⟨⟨⟨specializes_iff_mem_closure.mp (genericPoint_specializes _),?_,?_⟩,hdim,
      fun z _ => (topologicalKrullDim_subspace_le _ _).trans hd.le⟩,hB j hj⟩⟩
  · rw [← nsmul_complete]
    exact finite_all hx hp hs _
  · exact fun y _ m hm _ z hz hg => hg.1 (hB j hj m hm z hz)
  intro z hz _
  exact ((genericPoint_specializes z).antisymm
    (specializes_iff_mem_closure.mpr (hz (subset_closure rfl)))).eq

end BCHM.Bounded.Assembly
end

/-! # Coordinates over the parameter field -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry TopologicalSpace KaehlerDifferential
universe u
namespace BCHM.Bounded.Assembly
variable {k : Type u} [Field k] [IsAlgClosed k] {p d : ℕ} [CharP k p]
  {X : Variety k}
attribute [local instance] Variety.scalars

theorem parameterCoordinates (hp : p.Prime) (L : IntermediateField k X.F)
    (hL : L.FG) (hd : topologicalKrullDim X.S = d) :
    ∃ b ≤ d, ∃ t : Fin b → L, pRankBound L p b ∧
      ∀ z : L, ∃! c : (Fin b → Fin p) → L,
        z = ∑ i, c i ^ p * ∏ j, t j ^ (i j).val := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective _
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr hL
  have : Algebra.FormallySmooth k L := Algebra.formallySmooth_of_perfectField _ _
  have h0 : Module.finrank L (Algebra.H1Cotangent k L) = 0 :=
    Module.finrank_zero_of_subsingleton
  obtain ⟨hΩ, _, h⟩ := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k L
  rw [h0, Nat.cast_zero, sub_zero] at h
  let b := Module.finrank L Ω[L⁄k]
  have hb : b ≤ d := by
    obtain ⟨hf,hf'⟩ := X.genericDimension
    have hd' : Cardinal.toNat (Algebra.trdeg k X.F) = d := by
      exact_mod_cast hf'.symm.trans hd
    unfold b
    rw [← Int.ofNat_inj.mp h,← hd']
    exact Cardinal.toNat_le_toNat (trdeg_le_of_injective L.val L.val.injective)
      (trdeg_lt_aleph0 _ _)
  have ht : Module.finrank L (⋀[L]^b Ω[L⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq,Nat.choose_self]
  obtain ⟨t,ht⟩ := exists_nonzero_wedge (fun x : L => x)
    (span_range_derivation k L) ht
  have hi : LinearIndependent L (fun i => D k L (t i)) := by
    by_contra hh
    exact ht ((exteriorPower.ιMulti L b).map_linearDependent _ hh)
  have hpB : PBasis k t p := by
    apply (pBasis_iff_basis_differentials (k := k) t p).mpr
    exact ⟨hi,(hi.span_eq_top_of_card_eq_finrank' (Fintype.card_fin b)).ge⟩
  have hf : Function.Bijective (Comparison.Frobenius.evaluate t p) :=
    Comparison.Frobenius.coordinatesOfBasis t hpB
  refine ⟨b,hb,t,?_,fun z => ?_⟩
  · let e := Fintype.equivFinOfCardEq (α := Fin b → Fin p)
      (show Fintype.card (Fin b → Fin p) = p^b by simp)
    refine ⟨fun i => ∏ j, t j ^ (e.symm i j).val,fun z => ?_⟩
    obtain ⟨c,hc⟩ := hf.2 z
    refine ⟨c ∘ e.symm,hc.symm.trans ?_⟩
    exact (e.symm.sum_comp fun i => c i ^ p * ∏ j, t j ^ (i j).val).symm
  · obtain ⟨c,hc⟩ := hf.2 z
    exact ⟨c,hc.symm,fun c' hc' => hf.1 (hc'.symm.trans hc.symm)⟩

end BCHM.Bounded.Assembly
end

/-! # Descent with simultaneous bounds on graph multiplicity and section ranks -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective Module
universe u
namespace BCHM.Bounded.Assembly
open Invariant GraphChange GrowthBound Hasse
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K : Divisor X}
  {p d r B t f : ℕ} {C : Diagonal K r} {ε : ℝ}
attribute [local instance] Variety.scalars

structure Witness (K : Divisor X) (r d p f D : ℕ) (η : ℝ) where
  base : IntermediateField k X.F
  field : parameterField base
  dimension : Algebra.trdeg base X.F = f
  a : X.F
  member : a ∈ complete (-K) r
  nz : a ≠ 0
  series : GradedBound (fun j => Submodule.span base (Separation.scaled (-K) r a j)) f D
  rank : ℕ
  bound : rank ≤ d
  parameters : Fin rank → base
  power : PowerBasis parameters p
  finite : pRankBound base p rank
  ring : Type u
  [comm : CommRing ring]
  graph : GraphRing X base ring
  cost : ℝ
  pos : 0 < cost
  error : (rank:ℝ) / cost < η
  data : GraphData (graph.w parameters) graph.ρ (graph.sections K) r cost

attribute [local instance] Witness.comm

set_option maxHeartbeats 2200000 in
theorem witness [CharP k p] (hp : p.Prime) (hd : 0 < d)
    (h : Fano K d ε) (hr : FirstDegree K r) (y : C.Y.S)
    (hy : maximalThrough (stableBase C.L C.x B) C.x y f)
    (hy' : maximalThrough (stableBase C.L C.x t) C.x y f)
    (ho : ∀ m : ℕ, 0 < m → Cartier (m • C.L) →
      ∀ s ∈ jets C.L C.x t m, s ≠ 0 → Vanishes C.L m s y (m*B))
    {e : ℕ} (he : 0 < e) {w : ℝ} (hw : DegreeAt C.L y f w)
    (hD : 2^f * w ≤ ((p^e:ℕ):ℝ)) (hf : f ≤ d)
    (c η : ℝ) (hc : 0 < c) (hη : (d:ℝ)/(c/(2*(bound p d e:ℝ))) < η)
    (hvan : ∀ m : ℕ, 0 < m → Cartier (m • C.L) →
      ∀ s ∈ jets C.L C.x t m, s ≠ 0 → Vanishes C.L m s y (⌊(m:ℝ)*c⌋₊+1)) :
    Nonempty (Witness K r d p f (bound p d e) η) := by
  have hd' := h.2.2.1
  have hx := Moving.generic_x C
  have hgen : C.π y = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hy.1.1).map C.π.continuous |>.antisymm
      (by rw [hx]; exact genericPoint_specializes _)).eq.trans hx
  letI := Hasse.scalars C C.x
  letI := Hasse.scalars C y
  letI := residueScalar C.Y y
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective _
  obtain ⟨A,hα,hβ⟩ := ambientAt C y hgen
  let τ := (algebraMap (C.Y.S.presheaf.stalk y) C.Y.S.functionField).comp A.α.toRingHom
  let P : Above C y τ := ⟨A,fun _ => rfl,hβ,hgen⟩
  have hτ : MapsField C τ := fields C y A.α.toRingHom hα
  obtain ⟨Q⟩ := above C C.x hx hτ
  obtain ⟨_,a,_,_,_,ha,ha',_⟩ := system h.2.2.2.1 hd' hd hr
  have hA := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  obtain ⟨v,hi,hfin,hbound⟩ := projected_rank P hτ hr ha ha' hy.2.1 h.2.1 hA hw hD
  let E := C.Y.S.residueField y
  let Ω := AlgebraicClosure E
  let jΩ := algebraMap E Ω
  letI : Algebra X.F Ω := (jΩ.comp (projection P)).toAlgebra
  obtain ⟨hcomp,haug⟩ := component_composes P hp hd' Q hτ hy.1 hy'.1 ho jΩ (fun _ => rfl)
  have hn : Normalized (projection P) (p^e) := normalized hp (projection P) jΩ
    (fun _ => rfl) hcomp (nilpotent_of_projection hi hbound)
  have : Algebra.EssFiniteType k X.F :=
    IntermediateField.fg_top_iff.mp (finiteRationalGenerators X)
  have hL := parameter_closed (parameters P) (projection P) (fun _ => Iff.rfl) haug
  obtain ⟨G⟩ := graph C (parameters P) h.2.1
  have him := image P hp G hα hn haug
  obtain ⟨z,hz⟩ := (show y ∈ Set.range G.i by rw [him]; exact subset_closure rfl)
  have := X.locallyFiniteType
  obtain ⟨x,_,hreg,hclosed⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨t',ht⟩ := BB.coordinatesAtClosed hp hd' x hreg hclosed e he
  have hlen := multiplicity P hp _ (BB.genericCoordinates (X := X) (pow_pos hp.pos e) ht)
    G (fun _ h => h) hα hn haug z hz him
  let L := parameters P
  have hfield : parameterField L := ⟨parameter_fg _,hL⟩
  obtain ⟨b,hb,s,hb',hs⟩ := parameterCoordinates hp L hfield.1 hd'
  have hg := parameter_growth hp P hτ hr ha ha' h.2.1 hA hw hD hn haug hb hf s hs
  have hdim : Algebra.trdeg L X.F = f := by
    let j : X.F ≃ₐ[L] G.S.F := AlgEquiv.ofCommutes G.e G.scalar
    have hz := (G.dimension him).trans hy.2.1
    rw [G.S.genericDimension.2] at hz
    have he : Cardinal.toNat (Algebra.trdeg L G.S.F) = f := by exact_mod_cast hz
    have : Algebra.EssFiniteType L G.S.F := G.S.genericDimension.1
    rw [j.trdeg_eq,← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 _ _)]
  obtain ⟨A,hA',⟨R⟩⟩ := localGraph X L
  let D := bound p d e
  have hpos : 0 < D := by unfold D bound;have := hp.pos;positivity

  have hm : Module.length (G.T.presheaf.stalk z) (G.T.presheaf.stalk z) ≤ D :=
    hlen.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (pow_pos hp.pos e)))
  obtain ⟨g,hg'⟩ := extendParameterGraph C hfield R y G.S G.π G.e G.T G.a G.i z D
    G.overK G.generic G.scalar G.pull G.comp G.closed him hz hm
  obtain ⟨hd'⟩ := buildGraphData hp h hr C y t hy'.1 hfield R g D hpos hg' c hc hvan s hs
  have hc' : 0 < c/(2*(D:ℝ)) := by positivity
  exact ⟨⟨L,hfield,hdim,a,ha,ha',hg,b,hb,s,hs,hb',A,R,c/(2*(D:ℝ)),hc',
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hc'.le).trans_lt hη,hd'⟩⟩

end BCHM.Bounded.Assembly
end
