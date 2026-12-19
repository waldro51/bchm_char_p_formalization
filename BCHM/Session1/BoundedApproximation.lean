module

public import BCHM.Session1.BoundedMoving
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.FieldTheory.FinTrdeg
public import BCHM.Session1.BoundedPivot
public import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
public import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedPairing
import BCHM.Session1.JetLength
import BCHM.Session3.Frames
import BCHM.Session1.BoundedGeneration

/-! The cost of excluding the first jets. -/
@[expose] public section
noncomputable section
open IsLocalRing Module Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.Pivot
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {d b : ℕ}

theorem simplex (A : Finset (Exponents d)) (h : ∀ a ∈ A, ∑ i, a i < b) :
    (d.factorial:ℝ)*A.card ≤ (b+(d:ℝ))^d := by
  let v (a : A) : Exponents (d+1) := Fin.cons (b-∑ i, a.val i) a.val
  have hs (a : A) : ∑ i, v a i = b := by
    simp [v,Fin.sum_univ_succ,Nat.sub_add_cancel (h _ a.property).le]
  let s (a : A) : Sym (Fin (d+1)) b :=
    ⟨∑ i, Multiset.replicate (v a i) i,by simp [Multiset.card_sum,hs]⟩
  have hc (i : Fin (d+1)) (a : A) : (s a).val.count i = v a i := by
    let f : Multiset (Fin (d+1)) →+ ℕ :=
      { toFun := Multiset.count i
        map_zero' := by simp
        map_add' := by simp }
    change f (∑ j, Multiset.replicate (v a j) j) = _
    rw [map_sum]
    simp [f,Multiset.count_replicate]
  have hin : Function.Injective s := by
    intro a b he
    apply Subtype.ext
    ext i
    have he' := (hc i.succ a).symm.trans ((congrArg (fun c => Multiset.count i.succ
      (c : Sym (Fin (d+1)) _).val) he).trans (hc i.succ b))
    simpa [v] using he'
  have hcard := Fintype.card_le_of_injective s hin
  rw [Fintype.card_coe,Sym.card_sym_eq_choose,Fintype.card_fin,
    show d+1+b-1 = b+d by omega,Nat.choose_symm_add] at hcard
  have hb := Nat.choose_le_pow_div (α := ℝ) d (b+d)
  rw [Nat.cast_add] at hb
  exact (le_div_iff₀' (by positivity : (0:ℝ) < d.factorial)).mp
    ((Nat.cast_le.mpr hcard).trans hb)

theorem cost (C : Chart k R d) (W : Submodule k R) [Module.Finite k W] (b : ℕ) :
    (d.factorial:ℝ)*finrank k W ≤ (b+(d:ℝ))^d +
      (d.factorial:ℝ) * finrank k (W ⊓ level k R b : Submodule k R) := by
  obtain ⟨A,hA,hc⟩ := truncated C W b
  rw [← hc,Nat.cast_add,mul_add]
  exact add_le_add_left (simplex A (fun a ha => ((hA _).mp ha).2)) _

private theorem normalized_step {h : ℕ → ℕ} {m r : ℕ} {D : ℝ} (hd : 0 < d)
    (hg : Growth h d D)
    (hlo : ∀ n : ℕ, n^d*m ≤ h n + n^d * (d*r^(d-1))) :
    (d.factorial:ℝ)*m ≤ D + (d.factorial:ℝ)*(d*r^(d-1) : ℕ) := by
  have ht := (show Tendsto _ atTop _ from hg).add_const ((d.factorial:ℝ)*(d*r^(d-1) : ℕ))
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₁ : (n:ℝ)^d * m ≤ h n + (n:ℝ)^d * (d*r^(d-1) : ℕ) := by exact_mod_cast hlo n
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d.factorial)]

theorem asymptotic (C : Chart k R d) (hd : 0 < d)
    (W : Submodule k R) [Module.Finite k W] (b r : ℕ)
    (h : W ⊓ level k R r = ⊥) (D : ℝ)
    (hg : Growth (fun n => finrank k ((W ⊓ level k R b : Submodule k R)^n : Submodule k R)) d D) :
    (d.factorial:ℝ)*finrank k W ≤ (b+(d:ℝ))^d + D + (d.factorial:ℝ)*(d*r^(d-1) : ℕ) := by
  let V := W ⊓ level k R b
  have : Module.Finite k V := Module.Finite.of_injective
    (Submodule.inclusion (show V ≤ W from inf_le_left)) (Submodule.inclusion_injective _)
  have he : V ⊓ level k R r = ⊥ := bot_unique
    ((inf_le_inf_right _ (show V ≤ W from inf_le_left)).trans h.le)
  rw [add_assoc]
  exact (cost C W b).trans (add_le_add_right (normalized_step hd hg (lower C V r he)) _)

end BCHM.Bounded.Pivot
end
end

/-! The stalk space of sections in a fixed frame has the same product
dimensions and identifies jets with a step of the adic filtration. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective IsLocalRing Module Submodule
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Moving
open Loss GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {x : X.S}
    {H L : Divisor X} {t : X.F} {n d m h : ℕ} {V : Set X.F}
attribute [local instance] Variety.scalars

theorem germs_map (hn : IsNormal X.S) (ht : LocalEquation H x t)
    (hV : V ⊆ complete H 1) :
    letI := stalkScalar X x
    (span k (germs x V t)).map (stalkInclusion X x).toLinearMap =
      (span k V).map (LinearMap.mul k X.F t) := by
  letI := stalkScalar X x
  rw [map_span,map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨b,⟨s,hs,hb⟩,rfl⟩
    exact ⟨s,hs,hb.symm⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨b,hb⟩ := Pairing.section_germ hn ht (hV hs)
    exact ⟨b,⟨s,hs,hb⟩,hb⟩

theorem germs_finrank (hn : IsNormal X.S) (ht : LocalEquation H x t)
    (hV : V ⊆ complete H 1) :
    letI := stalkScalar X x
    finrank k (span k (germs x V t)) = finrank k (span k V) := by
  letI := stalkScalar X x
  have hi : Function.Injective (stalkInclusion X x).toLinearMap :=
    FaithfulSMul.algebraMap_injective _ _
  have ht' : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  have he := congrArg (fun W : Submodule k X.F => finrank k W) (germs_map hn ht hV)
  rw [← (Submodule.equivMapOfInjective _ hi _).finrank_eq,← (Submodule.equivMapOfInjective _
    (show Function.Injective (LinearMap.mul k X.F t) from fun _ _ h => mul_left_cancel₀ ht' h)
    _).finrank_eq] at he
  exact he

theorem germ_products (hn : IsNormal X.S) (ht : LocalEquation H x t)
    (hV : V ⊆ complete H 1) (n : ℕ) :
    letI := stalkScalar X x
    finrank k ((span k (germs x V t))^n : Submodule k (X.S.presheaf.stalk x)) =
      finrank k (span k (products V n)) := by
  letI := stalkScalar X x
  rw [Submodule.span_pow,← germs_pow hn ht hV,products_pow]
  exact germs_finrank hn (power_equation ht n) (sections_pow hV n)

theorem germs_complete (hn : IsNormal X.S) (ht : LocalEquation H x t) :
    letI := stalkScalar X x
    (span k (germs x (complete H 1) t) : Set (X.S.presheaf.stalk x)) =
      germs x (complete H 1) t := by
  letI := stalkScalar X x
  let α := stalkInclusion X x
  have hi : Function.Injective α := FaithfulSMul.algebraMap_injective _ _
  apply Set.Subset.antisymm _ subset_span
  intro z hz
  have hm := Submodule.mem_map_of_mem hz (f := α.toLinearMap)
  rw [germs_map hn ht Set.Subset.rfl] at hm
  obtain ⟨s,hs,h⟩ := hm
  exact ⟨s,Session1.section_span_mem hn _ _ hs,h.symm⟩

theorem germs_finite (hn : IsNormal X.S) (ht : LocalEquation H x t)
    (h : Module.Finite k (span k (complete H 1))) :
    letI := stalkScalar X x
    Module.Finite k (span k (germs x (complete H 1) t)) := by
  letI := stalkScalar X x
  let α := stalkInclusion X x
  let W := span k (germs x (complete H 1) t)
  have hi : Function.Injective α.toLinearMap := FaithfulSMul.algebraMap_injective _ _
  have : Module.Finite k (W.map α.toLinearMap) := by
    unfold W α
    rw [germs_map hn ht Set.Subset.rfl]
    infer_instance
  exact Module.Finite.of_injective (α.toLinearMap.submoduleMap W)
    (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))

theorem jets_space (hn : IsNormal X.S) (ht : LocalEquation (m • L) x t) (j : ℕ) :
    letI := stalkScalar X x
    span k (germs x (jets L x j m) t) =
    span k (germs x (complete (m • L) 1) t) ⊓ Pivot.level k (X.S.presheaf.stalk x) (m*j) := by
  letI := stalkScalar X x
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro a ⟨s,⟨hs,hv⟩,ha⟩
    rw [← nsmul_complete] at hs
    exact ⟨subset_span ⟨s,hs,ha⟩,vanishing hn ht hv a ha⟩
  · rintro a ⟨ha,hv⟩
    change a ∈ (span k (germs x (complete (m • L) 1) t) : Set _) at ha
    rw [germs_complete hn ht] at ha
    obtain ⟨s,hs,ha⟩ := ha
    rw [nsmul_complete] at hs
    obtain ⟨U,hU,ht,h⟩ := ht
    exact subset_span ⟨s,⟨hs,t,⟨ht,U,hU,h⟩,a,hv,ha⟩,ha⟩

end BCHM.Bounded.Moving
end
end

/-! Lower bound for the moving degree of a single jet space. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing Module Submodule
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Moving
open Loss GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {x : X.S}
    {L : Divisor X} {n d h : ℕ} {s : Fin n → X.F}
attribute [local instance] Variety.scalars

theorem exist_degree (hd : topologicalKrullDim X.S = d)
    (U : Set X.F) (hU : Module.Finite k (span k U)) : ∃ D, MovingDegree X U d D := by
  have htr : Algebra.trdeg k X.F ≤ d := by
    obtain ⟨hft,h⟩ := X.genericDimension
    have he : Cardinal.toNat (Algebra.trdeg k X.F) = d := by exact_mod_cast h.symm.trans hd
    rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)]
  obtain ⟨D,hD⟩ := subspace (span k U) (Module.Finite.iff_fg.mp hU) htr
  refine ⟨D,?_⟩
  unfold MovingDegree
  convert hD using 1
  funext i
  rw [products_pow,Submodule.span_pow]

theorem high_order (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (he : Embedding L s) (i : Fin n) (hi : GeneratesAt L 1 (s i) x)
    (v : ℝ) (hv : Volume L d v) (m c : ℕ) (hm : 0 < m) (hc : v < c) :
    letI := stalkScalar X x
    span k (germs x (complete (m • L) 1) ((s i)⁻¹^m)) ⊓
      Pivot.level k (X.S.presheaf.stalk x) (m*c) = ⊥ := by
  letI := stalkScalar X x
  have ht : LocalEquation L x (s i)⁻¹ := by
    obtain ⟨hs,U,hU,h⟩ := hi
    refine ⟨U,hU,inv_ne_zero hs,fun P hP => ?_⟩
    have h' := h P hP
    rw [Nat.cast_one,one_mul] at h'
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h'
  apply bot_unique
  rintro z ⟨hz,hz'⟩
  change z ∈ (span k (germs x (complete (m • L) 1) ((s i)⁻¹^m)) : Set _) at hz
  rw [germs_complete hx (power_equation ht m)] at hz
  obtain ⟨a,ha,hz⟩ := hz
  have hin : Function.Injective (algebraMap (X.S.presheaf.stalk x) X.S.functionField) :=
    FaithfulSMul.algebraMap_injective _ _
  by_cases ha' : a = 0
  · rw [Submodule.mem_bot]; exact hin (by rw [hz,ha',mul_zero,map_zero])
  obtain ⟨w,hw,hb⟩ := Jets.order_volume hx hp v hv hd hd' he x i hi m a ha ha'
  have eq : w = z := hin (by rw [hw,hz,inv_pow,mul_comm,div_eq_mul_inv])
  have h := hb (m*c) (eq.symm ▸ hz')
  rw [Nat.cast_mul] at h
  exact (not_lt_of_ge h (mul_lt_mul_of_pos_left hc (Nat.cast_pos.mpr hm))).elim

theorem lower_degree (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (hc : IsClosed ({x} : Set X.S)) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hr : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x))
    (he : Embedding (h • L) s) (v : ℝ) (hv : Volume (h • L) d v)
    (j m c : ℕ) (hm : 0 < m) (hv' : v < c) :
    ∃ D, MovingDegree X (jets L x j (m*h)) d D ∧
      (d.factorial:ℝ)*finrank k (span k (complete L (m*h))) ≤
        (↑(m*h*j) + (d:ℝ))^d + D + (d.factorial:ℝ)*(d*(m*c)^(d-1) : ℕ) := by
  let R := X.S.presheaf.stalk x
  letI := stalkScalar X x
  have hdim := (codimension hd (y := x) (f := 0)
    (by rw [hc.closure_eq]; exact topologicalKrullDim_eq_zero_of_subsingleton)).2
  rw [Nat.sub_zero] at hdim
  have hb : Function.Bijective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap k R)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hr
  obtain ⟨C⟩ := Pivot.chart hdim hb
  obtain ⟨i,hi⟩ := he.2.2.1 x
  let t := (s i)⁻¹ ^ m
  have ht : LocalEquation ((m*h) • L) x t := by
    rw [mul_smul]
    obtain ⟨hs,U,hU,h⟩ := hi
    apply power_equation (t := (s i)⁻¹)
    refine ⟨U,hU,inv_ne_zero hs,fun P hP => ?_⟩
    have h' := h P hP
    rw [Nat.cast_one,one_mul] at h'
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right h'
  let W := span k (germs x (complete ((m*h) • L) 1) t)
  let U := jets L x j (m*h)
  have hU : U ⊆ complete ((m*h) • L) 1 := by rw [nsmul_complete]; exact fun _ h => h.1
  have hf := finite_all hx hp he ((m*h) • L)
  have : Module.Finite k W := germs_finite hx ht hf
  have hW : W ⊓ Pivot.level k R (m*c) = ⊥ := by
    unfold W
    rw [mul_smul]
    exact high_order hx hp hd hd' he i hi v hv m c hm hv'
  have hfin : Module.Finite k (span k U) := Module.Finite.of_injective
    (Submodule.inclusion (span_mono hU)) (Submodule.inclusion_injective _)
  obtain ⟨D,hD⟩ := exist_degree hd U hfin
  have hg : Growth (fun a => finrank k ((W ⊓ Pivot.level k R (m*h*j) : Submodule k R)^a :
      Submodule k R)) d D := by
    have heq : W ⊓ Pivot.level k R (m*h*j) = span k (germs x U t) := (jets_space hx ht j).symm
    unfold MovingDegree at hD
    convert hD using 1
    funext l
    rw [heq,germ_products hx ht hU]
  have hcost := Pivot.asymptotic C hd' W (m*h*j) (m*c) hW D hg
  unfold W at hcost
  rw [germs_finrank hx ht Set.Subset.rfl,nsmul_complete] at hcost
  exact ⟨D,hD,hcost⟩

end BCHM.Bounded.Moving
end
end

/-! Passage from the finite dimensional count to the moving degree. -/
@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Bounded.Moving

theorem approximation {d h : ℕ} (hd : 0 < d) (hh : 0 < h)
    (V : ℕ → ℕ) (v : ℝ) (hv : Growth V d ((h:ℝ)^d*v)) (j c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℝ,
      (d.factorial:ℝ)*V m ≤ (↑(m*h*j) + (d:ℝ))^d + D +
        (d.factorial:ℝ)*(d*(m*c)^(d-1) : ℕ) →
      (↑(m*h) : ℝ)^d * (v-(j:ℝ)^d-1) ≤ D := by
  have hinv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun m : ℕ => (↑(m*h*j) + (d:ℝ))^d / (m:ℝ)^d)
      atTop (𝓝 (((h:ℝ)*j)^d)) := by
    have hl := ((tendsto_const_nhds (x := (h:ℝ)*j)).add (hinv.const_mul (d:ℝ))).pow d
    rw [mul_zero,add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← div_pow,Nat.cast_mul,Nat.cast_mul]
    congr 1
    field_simp
  have h₂ : Tendsto (fun m : ℕ => (d.factorial:ℝ)*(d*(m*c)^(d-1) : ℕ)/(m:ℝ)^d)
      atTop (𝓝 0) := by
    have hl := hinv.const_mul ((d.factorial:ℝ)*d*(c:ℝ)^(d-1))
    rw [mul_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,mul_pow,
      show (m:ℝ)^d = (m:ℝ)^(d-1)*m by rw [← pow_succ,Nat.sub_add_cancel hd]]
    field_simp
  have hl := ((show Tendsto _ atTop _ from hv).sub h₁).sub h₂
  have hs : (h:ℝ)^d * (v-(j:ℝ)^d-1) < (h:ℝ)^d*v-((h:ℝ)*j)^d-0 := by
    rw [mul_pow]; linarith only [show 0 < (h:ℝ)^d by positivity]
  filter_upwards [hl.eventually (lt_mem_nhds hs),eventually_gt_atTop 0] with m hm hm'
  change (h:ℝ)^d * (v-(j:ℝ)^d-1) < (d.factorial:ℝ)*V m/(m:ℝ)^d -
    (↑(m*h*j) + (d:ℝ))^d / (m:ℝ)^d -
    (d.factorial:ℝ)*(d*(m*c)^(d-1) : ℕ)/(m:ℝ)^d at hm
  rw [← sub_div,← sub_div,lt_div_iff₀ (by positivity)] at hm
  intro D hD
  rw [Nat.cast_mul,mul_pow]
  linarith only [hm,hD]

end BCHM.Bounded.Moving
end
end
