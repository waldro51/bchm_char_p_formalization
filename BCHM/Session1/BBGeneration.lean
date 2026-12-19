module

public import BCHM.Session1.BBSections
public import BCHM.Session1.BBValuation
public import BCHM.Session1.BBReduction
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Sum

/-! Persistence of generation in a family of linear systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.BB
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {F : Type u} [Field F] [Algebra k F]
    {h N : ℕ}

section
open Submodule MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem constantSpan {σ : Type} {V : Submodule k F} (hV : V.FG) :
    (span (MvPolynomial σ k) ((C : F →+* MvPolynomial σ F) '' V)).FG := by
  obtain ⟨s,hs⟩ := hV
  let A := MvPolynomial σ k
  let c : F →+* MvPolynomial σ F := C
  have he : span A (c '' V) = span A (c '' s) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_mono (by rw [← hs]; exact subset_span)))
    rintro _ ⟨x,hx,rfl⟩
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem a ha => exact subset_span ⟨a,ha,rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul t a _ ha =>
      rw [show c (t • a) = (C t : A) • c a from by
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        change _ = MvPolynomial.map (algebraMap k F) (C t) * _
        rw [MvPolynomial.map_C]]
      exact smul_mem _ _ ha
  change (span A (c '' V)).FG
  rw [he]
  exact fg_span (s.finite_toSet.image _)

set_option maxHeartbeats 800000 in
private theorem persists (u : Fin h → F) (z : Fin N × Fin h → k) (V W : Submodule k F)
    (hW : ∀ i, u i ∈ W)
    (hgen : V * W ≤ V * span k (Set.range fun i => ∑ j, z (i,j) • u j)) (hfg : (V*W).FG) :
    ∃ g : MvPolynomial (Fin N × Fin h) k, eval z g ≠ 0 ∧
      ∀ y : Fin N × Fin h → k, eval y g ≠ 0 →
        V * W ≤ V * span k (Set.range fun i => ∑ j, y (i,j) • u j) := by
  let A := MvPolynomial (Fin N × Fin h) k
  let B := MvPolynomial (Fin N × Fin h) F
  let c : F →+* B := C
  let T := span A (c '' (V * W : Submodule k F))
  let x (y : Fin N × Fin h → k) (i : Fin N) := ∑ j, y (i,j) • u j
  let L (b : F) (i : Fin N) : B := ∑ j, (MvPolynomial.X (i,j) : A) • c (b*u j)
  let S := span A {f : B | ∃ b ∈ V, ∃ i, f = L b i}
  let I := RingHom.ker (eval z)
  have hmem (b : F) (hb : b ∈ V) (i : Fin N) : c (b * x z i) ∈ S ⊔ I • T := by
    refine mem_sup.mpr ⟨L b i,subset_span ⟨b,hb,i,rfl⟩,_,?_,add_sub_cancel _ _⟩
    unfold x L
    rw [Finset.mul_sum,map_sum,← Finset.sum_sub_distrib]
    apply sum_mem
    intro j _
    let d : A := C (z (i,j)) - MvPolynomial.X (i,j)
    have hd : d ∈ I := by simp [d,I,A,RingHom.mem_ker]
    have hb' : c (b * u j) ∈ T := subset_span ⟨_,mul_mem_mul hb (hW j),rfl⟩
    have he : c (b * (z (i,j) • u j)) = (C (z (i,j)) : A) • c (b*u j) := by
      rw [mul_smul_comm,Algebra.smul_def,Algebra.smul_def,map_mul]
      change _ = MvPolynomial.map (algebraMap k F) (C _) * _
      rw [MvPolynomial.map_C]
    rw [he,← sub_smul]
    exact smul_mem_smul hd hb'
  have hT : T ≤ S ⊔ I • T := by
    apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    have ha' : a ∈ V * span k (Set.range (x z)) := hgen ha
    clear ha
    have hVeq : V = span k (V : Set F) := (Submodule.span_eq V).symm
    rw [hVeq,span_mul_span] at ha'
    induction ha' using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,hb,_,⟨i,rfl⟩,rfl⟩ := ha
      exact hmem _ hb _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul t a _ ha =>
      rw [show c (t • a) = (C t : A) • c a from by
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        change _ = MvPolynomial.map (algebraMap k F) (C t) * _
        rw [MvPolynomial.map_C]]
      exact smul_mem _ _ ha
  obtain ⟨g,hg,hg'⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (show T.FG from constantSpan hfg) le_rfl hT
  have hg₁ := RingHom.mem_ker.mp hg
  rw [map_sub,map_one,sub_eq_zero] at hg₁
  refine ⟨g,hg₁.trans_ne one_ne_zero, fun y hy a ha => ?_⟩
  let ε := eval (algebraMap k F ∘ y)
  have he (d : A) (v : B) : ε (d • v) = eval y d • ε v := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    change ε (MvPolynomial.map (algebraMap k F) d) * _ = _
    rw [map_eval]
  let D := V * span k (Set.range (x y))
  have hall (b : B) (hb : b ∈ S) : ε b ∈ D := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨d,hd,i,rfl⟩ := hb
      have he' : ε (L d i) = d * x y i := by
        simp only [L,map_sum,he,eval_X,x,Finset.mul_sum,mul_smul_comm]
        simp only [ε,c,B,eval_C]
      rw [he']
      exact mul_mem_mul hd (subset_span (Set.mem_range_self _))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul d a _ ha => rw [he]; exact D.smul_mem _ ha
  have h' := hall _ (hg' (smul_mem_pointwise_smul _ g T (subset_span ⟨a,ha,rfl⟩)))
  rw [he,show ε (c a) = a from eval_C _] at h'
  have hh := D.smul_mem (eval y g)⁻¹ h'
  rw [inv_smul_smul₀ hy] at hh
  exact hh

end


open Submodule IsLocalRing
private theorem unitRatio {D : Divisor X} {y : X.S} {b c : X.F} (hb : GeneratesAt D 1 b y)
    (u : X.S.presheaf.stalk y) (hu : IsUnit u)
    (he : algebraMap _ X.S.functionField u = c/b) : GeneratesAt D 1 c y := by
  obtain ⟨hb,U,hU,h⟩ := hb
  have hc : c ≠ 0 := fun h => Scheme.algebraMap_functionField_ne_zero hu.ne_zero
    (by rw [he,h,zero_div])
  obtain ⟨V,hV,s,hs⟩ := X.S.presheaf.exists_germ_eq u
  have : Nonempty V := ⟨⟨y,hV⟩⟩
  have hg : X.S.germToFunctionField V s = c/b := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hV,hs,he]
  refine ⟨hc,U ⊓ X.S.basicOpen s,⟨hU,(X.S.mem_basicOpen _ _ hV).mpr (hs.symm ▸ hu)⟩,
    fun P hP => ?_⟩
  obtain ⟨hp,hu'⟩ := (X.S.mem_basicOpen'' s P.val).mp hP.2
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit hu'
  rw [X.S.algebraMap_germ_eq_germToFunctionField hp,hg,Scheme.ord_div _ hc hb,sub_eq_zero] at ho
  rw [ord,ho]
  exact h P hP.1

private theorem generatedOn {D : Divisor X} (hx : IsNormal X.S) (W : Submodule k X.F)
    (hW : W = sectionSpace hx D) (x : Fin N → X.F) (hx' : ∀ i, x i ∈ W) (m : ℕ)
    (hm : W^(m+1) ≤ W^m * span k (Set.range x)) (y : X.S)
    (b : X.F) (hb : b ∈ W) (hg : GeneratesAt D 1 b y) :
    ∃ i, GeneratesAt D 1 (x i) y := by
  let R := X.S.presheaf.stalk y
  let ι := algebraMap R X.S.functionField
  let M := maximalIdeal R
  have reg (a : X.F) (ha : a ∈ W) : ∃ t : R, ι t = a/b := by
    by_cases h : a = 0
    · exact ⟨0,by simp [h]⟩
    rw [hW] at ha
    obtain ⟨hb,U,hU,hu⟩ := hg
    exact Session1.germ_of_order_nonneg hx hU _ (fun P hP => ratioOrder hb h ha P (hu P hP))
  let e := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ y trivial
  have he (c : k) : ι (e c) = algebraMap k X.F c :=
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  have hpow (a : X.F) (ha : a ∈ W^m) : ∃ t : R, ι t = a/b^m := by
    clear hm
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap c => exact ⟨e c,by simp [he]⟩
    | add x z i _ _ h₁ h₂ =>
      obtain ⟨s,hs⟩ := h₁
      obtain ⟨t,ht⟩ := h₂
      exact ⟨s+t, by rw [map_add,hs,ht,add_div]⟩
    | mem_mul a ha i z _ ih =>
      obtain ⟨s,hs⟩ := reg _ ha
      obtain ⟨t,ht⟩ := ih
      exact ⟨s*t,by rw [map_mul,hs,ht,div_mul_div_comm,pow_succ']⟩
  by_contra! h
  have vanish (a : X.F) (ha : a ∈ span k (Set.range x)) : ∃ t ∈ M, ι t = a/b := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨t,ht⟩ := reg _ (hx' i)
      refine ⟨t,?_,ht⟩
      rw [show M = maximalIdeal R from rfl,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
      exact fun hu => h i (unitRatio hg _ hu ht)
    | zero => exact ⟨0,M.zero_mem,by simp⟩
    | add x z _ _ h₁ h₂ =>
      obtain ⟨s,hs,h₁⟩ := h₁
      obtain ⟨t,ht,h₂⟩ := h₂
      exact ⟨s+t,M.add_mem hs ht,by rw [map_add,h₁,h₂,add_div]⟩
    | smul c a _ ih =>
      obtain ⟨s,hs,he'⟩ := ih
      exact ⟨e c*s,M.mul_mem_left _ hs,by rw [map_mul,he,he',Algebra.smul_def,mul_div_assoc]⟩
  have hvan (a : X.F) (ha : a ∈ W^m * span k (Set.range x)) :
      ∃ t ∈ M, ι t = a/b^(m+1) := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro y hy z hz
      obtain ⟨s,hs⟩ := hpow _ hy
      obtain ⟨t,ht,he'⟩ := vanish _ hz
      exact ⟨s*t,M.mul_mem_left _ ht,by rw [map_mul,hs,he',div_mul_div_comm,pow_succ]⟩
    · intro x z h₁ h₂
      obtain ⟨s,hs,h₁⟩ := h₁
      obtain ⟨t,ht,h₂⟩ := h₂
      exact ⟨s+t,M.add_mem hs ht,by rw [map_add,h₁,h₂,add_div]⟩
  obtain ⟨t,ht,h₁⟩ := hvan _ (hm (W.pow_mem_pow hb _))
  have ht' : t = 1 := IsFractionRing.injective R X.S.functionField (by
    rw [map_one]; exact h₁.trans (div_self (pow_ne_zero _ hg.1)))
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr (ht' ▸ ht))

theorem persistsGeneration (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (u : Fin h → X.F) (hW : span k (Set.range u) = sectionSpace hx D)
    (z : Fin N × Fin h → k)
    (hz : ∀ y : X.S, ∃ i : Fin N, GeneratesAt D 1 (∑ j, z (i,j) • u j) y) :
    ∃ g : MvPolynomial (Fin N × Fin h) k, MvPolynomial.eval z g ≠ 0 ∧
      ∀ t : Fin N × Fin h → k, MvPolynomial.eval t g ≠ 0 → ∀ y : X.S,
        ∃ i : Fin N, GeneratesAt D 1 (∑ j, t (i,j) • u j) y := by
  let W := span k (Set.range u)
  let x (t : Fin N × Fin h → k) (i : Fin N) := ∑ j, t (i,j) • u j
  have hu (j : Fin h) : u j ∈ W := subset_span (Set.mem_range_self j)
  have hx' (t : Fin N × Fin h → k) (i : Fin N) : x t i ∈ W :=
    W.sum_mem fun j _ => W.smul_mem _ (hu j)
  let Z := span k (Set.range (x z))
  have good (j : Fin h) : ∃ m : ℕ, u j^(m+1) ∈ W^m * Z := by
    by_cases h0 : u j = 0
    · exact ⟨0,by simp [h0]⟩
    let A := Algebra.adjoin k ((· / u j) '' (W : Set X.F))
    let α : Fin N → A.toSubring := fun i => ⟨x z i / u j,
      Algebra.subset_adjoin ⟨_,hx' z i,rfl⟩⟩
    apply powerOfSpan (hu j) h0 (x z) rfl A rfl α (fun i => rfl)
    by_contra hn
    obtain ⟨V,hA,hV⟩ := Ideal.image_subset_nonunits_valuationSubring
      (Ideal.span (Set.range α)) (mt (Ideal.eq_top_iff_one _).mp hn)
    obtain ⟨y,hy⟩ := valuationCenter hp V (fun a => hA (A.algebraMap_mem a))
    obtain ⟨i,hb,U,hU,he⟩ := hz y
    change x z i ≠ 0 at hb
    have hnu : x z i / u j ∈ V.nonunits := hV ⟨α i,Ideal.subset_span (Set.mem_range_self i),rfl⟩
    have hsec : IsSection D ⊤ 1 (u j) := by
      change u j ∈ sectionSpace hx D
      rw [← hW]; exact hu j
    obtain ⟨c,hc⟩ := Session1.germ_of_order_nonneg hx hU _
      (fun P hP => ratioOrder hb h0 hsec P (he P hP))
    have hv := hy c
    rw [hc] at hv
    exact (V.inv_mem_nonunits_iff.mp (by rw [inv_div]; exact hnu)).elim (div_ne_zero h0 hb) (fun h => h hv)
  obtain ⟨m,hm⟩ := powers u rfl good
  have fg : W.FG := fg_span (Set.finite_range _)
  rw [pow_succ] at hm
  obtain ⟨g,hg,hg'⟩ := persists u z (W^m) W hu hm ((fg.pow m).mul fg)
  refine ⟨g,hg,fun t ht y => ?_⟩
  obtain ⟨i,hi⟩ := hz y
  exact generatedOn hx W hW (x t) (hx' t) m (by rw [pow_succ]; exact hg' t ht) y _ (hx' z i) hi


open MvPolynomial

private theorem homogeneousTimes {p : MvPolynomial (Fin N) k} {d : ℕ}
    (hp : ∀ e ∈ p.support, e.sum (fun _ t => t) = d) (i : Fin N) (a : ℕ) :
    ∀ e ∈ (p * MvPolynomial.X i ^ a).support, e.sum (fun _ t => t) = d+a := by
  induction a with
  | zero => simpa only [pow_zero,mul_one,Nat.add_zero] using hp
  | succ a ih =>
    rw [pow_succ,← mul_assoc,support_mul_X]
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    change (x + Finsupp.single i 1).sum _ = _
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),ih _ hx]
    simp [Nat.add_assoc]

/-- Homogenization in an existing coordinate. -/
theorem homogeneousAt (i : Fin N) (p : MvPolynomial (Fin N) k) :
    ∃ (q : MvPolynomial (Fin N) k) (d : ℕ),
      (∀ e ∈ q.support, e.sum (fun _ t => t) = d) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (z : Fin N → R),
        z i = 1 → aeval z q = aeval z p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c,0,fun e he => ?_,fun _ _ _ _ _ => rfl⟩
    have : e = 0 := Finset.mem_singleton.mp (support_monomial_subset he)
    simp [this]
  | add p q hp hq =>
    obtain ⟨a,m,ha,ha'⟩ := hp
    obtain ⟨b,n,hb,hb'⟩ := hq
    refine ⟨a*MvPolynomial.X i ^ n + b*MvPolynomial.X i ^ m,m+n,?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp (support_add he) with h | h
      · exact homogeneousTimes ha i n e h
      exact (homogeneousTimes hb i m e h).trans (Nat.add_comm n m)
    intro R _ _ z hz
    simp [ha' R z hz,hb' R z hz,hz]
  | mul_X p j hp =>
    obtain ⟨a,m,ha,ha'⟩ := hp
    refine ⟨a * MvPolynomial.X j,m+1,by simpa using homogeneousTimes ha j 1,?_⟩
    intro R _ _ z hz
    rw [map_mul,map_mul,ha' R z hz]

/-- At a closed regular point, at most n functions force finitely many
prescribed functions to vanish after shrinking an affine chart. -/
theorem isolateMark {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing A]
    [IsRegularLocalRing A] [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (δ : R →+* k) (hδ : ∀ b, δ b = 0 ↔ algebraMap R A b ∈ maximalIdeal A)
    {n : ℕ} (hd : ringKrullDim A ≤ n) (v : Fin N → R) (hv : ∀ i, δ (v i) = 0) :
    ∃ (t : Fin n → R) (d : R), δ d ≠ 0 ∧ (∀ i, δ (t i) = 0) ∧
      ∀ ε : R →+* k, ε d ≠ 0 → (∀ i, ε (t i) = 0) → ∀ j, ε (v j) = 0 := by
  let I := maximalIdeal A
  obtain ⟨S,hcard,hS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank I.fg_of_isNoetherianRing
  have hdim : (S.card : WithBot ℕ∞) ≤ n := by
    rw [hcard, IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact hd
  have hle : S.card ≤ n := by exact_mod_cast hdim
  let u : Fin n → A := fun i => if h : i.val < S.card then (S.equivFin.symm ⟨i.val,h⟩).val else 0
  have hu : Ideal.span (Set.range u) = I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      dsimp [u]
      split
      · rw [← hS]
        exact Submodule.subset_span (S.equivFin.symm _).property
      exact I.zero_mem
    · rw [← hS]
      apply Submodule.span_mono
      intro y hy
      let i := S.equivFin ⟨y,hy⟩
      refine ⟨⟨i.val,i.isLt.trans_le hle⟩,?_⟩
      change (if h : i.val < S.card then (S.equivFin.symm ⟨i.val,h⟩).val else 0) = y
      rw [dif_pos i.isLt]
      exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨y,hy⟩)
  have hu' (i : Fin n) : ∃ (b : R) (s : M), u i * algebraMap R A s = algebraMap R A b := by
    obtain ⟨⟨b,s⟩,h⟩ := IsLocalization.surj M (u i)
    exact ⟨b,s,h⟩
  choose t s hs using hu'
  let J := Ideal.span (Set.range t)
  have him : I ≤ J.map (algebraMap R A) := by
    rw [← hu,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change u i ∈ J.map (algebraMap R A)
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A (s i)),hs]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _))
  choose d hd' hm using fun j => (IsLocalization.algebraMap_mem_map_algebraMap_iff M A J (v j)).mp
    (him ((hδ _).mp (hv j)))
  refine ⟨t,∏ j, d j,?_,?_,?_⟩
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ h
    have hh := (hδ _).mp h
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hh
    exact hh (IsLocalization.map_units A (⟨d j,hd' j⟩ : M))
  · intro i
    rw [hδ,← hs]
    exact I.mul_mem_right _ (show u i ∈ I from by rw [← hu]; exact Ideal.subset_span (Set.mem_range_self _))
  intro ε hε he j
  have hker : J ≤ RingHom.ker ε := Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (he _))
  rw [map_prod] at hε
  have h := RingHom.mem_ker.mp (hker (hm j))
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Finset.prod_ne_zero_iff.mp hε _ (Finset.mem_univ _))


theorem markEquations {σ : Type} {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [IsLocalRing A] [IsRegularLocalRing A] [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (δ : R →ₐ[k] k) (hδ : ∀ b, δ b = 0 ↔ algebraMap R A b ∈ maximalIdeal A)
    {n : ℕ} (hd : ringKrullDim A ≤ n)
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (v : Fin N → MvPolynomial σ k) (i : Fin N) (z : σ → k)
    (hz : eval z (v i) ≠ 0) (hv : ∀ j, eval z (v j) = δ (w j) * eval z (v i)) :
    ∃ (p : Fin n → MvPolynomial σ k) (d : MvPolynomial σ k), eval z d ≠ 0 ∧
      (∀ l, eval z (p l) = 0) ∧
      ∀ y : σ → k, eval y d ≠ 0 → (∀ l, eval y (p l) = 0) →
        (eval y (v i) ≠ 0 → RingHom.ker (aeval (R := k) w).toRingHom ≤
          RingHom.ker (aeval (R := k) (fun j => eval y (v j) / eval y (v i))).toRingHom) →
          ∀ j, eval y (v j) = δ (w j) * eval y (v i) := by
  have rep (a : R) : ∃ q : MvPolynomial σ k, ∀ y : σ → k, eval y (v i) ≠ 0 →
      ∀ ε : R →ₐ[k] k, (∀ j, eval y (v j) = ε (w j) * eval y (v i)) →
        (eval y q = 0 ↔ ε a = 0) := by
    obtain ⟨p,rfl⟩ := hw a
    have h (p : MvPolynomial (Fin N) k) : ∃ (q : MvPolynomial σ k) (l : ℕ),
        ∀ (y : σ → k) (ε : R →ₐ[k] k), (∀ j, eval y (v j) = ε (w j) * eval y (v i)) →
          eval y q = ε (aeval w p) * (eval y (v i))^l := by
      induction p using MvPolynomial.induction_on with
      | C c => exact ⟨C c,0,fun y ε _ => by simp⟩
      | add p q hp hq =>
        obtain ⟨p',r,hp'⟩ := hp
        obtain ⟨q',s,hq'⟩ := hq
        refine ⟨p'*(v i)^s + q'*(v i)^r,r+s,fun y ε he => ?_⟩
        simp only [map_add,map_mul,map_pow,hp' y ε he,hq' y ε he,pow_add]
        ring
      | mul_X p j hp =>
        obtain ⟨p',r,hp'⟩ := hp
        refine ⟨p' * v j,r+1,fun y ε he => ?_⟩
        rw [map_mul,hp' y ε he,he j,map_mul,aeval_X,map_mul,pow_succ]
        ring
    obtain ⟨q,l,hq⟩ := h p
    exact ⟨q,fun y hy ε he => by rw [hq y ε he,mul_eq_zero]; simp [pow_ne_zero l hy]⟩
  let b := fun j => w j - algebraMap k R (δ (w j))
  obtain ⟨t,d,hd',ht,hs⟩ := isolateMark M δ.toRingHom hδ hd b (fun j => by simp [b])
  obtain ⟨g,hg⟩ := rep d
  choose p hp using fun l => rep (t l)
  refine ⟨p,v i * g,?_,fun l => (hp l z hz δ hv).mpr (ht l),?_⟩
  · rw [map_mul]
    exact mul_ne_zero hz (mt (hg z hz δ hv).mp hd')
  intro y hy hp' hker
  rw [map_mul] at hy
  specialize hker (left_ne_zero_of_mul hy)
  let ε := AlgHom.liftOfSurjective (aeval w) hw
    (aeval (R := k) (fun j => eval y (v j) / eval y (v i))) hker
  have he (j) : eval y (v j) = ε (w j) * eval y (v i) := by
    rw [← div_eq_iff (left_ne_zero_of_mul hy)]
    have hh := AlgHom.liftOfSurjective_apply (aeval w) hw
      (aeval (R := k) (fun j => eval y (v j) / eval y (v i))) hker (MvPolynomial.X j)
    rw [aeval_X,aeval_X] at hh
    exact hh.symm
  have h := hs ε.toRingHom (mt (hg y (left_ne_zero_of_mul hy) ε he).mpr (right_ne_zero_of_mul hy))
    (fun l => (hp l y (left_ne_zero_of_mul hy) ε he).mp (hp' l))
  intro j
  have hj : ε (w j) = δ (w j) := by simpa [b,sub_eq_zero] using h j
  rw [he,hj]


theorem evaluationAtClosed [IsAlgClosed k] [LocallyOfFiniteType X.toSpec] (x : X.S)
    (h : IsClosed ({x} : Set X.S)) :
    ∃ (α : k →+* X.S.presheaf.stalk x) (β : X.S.presheaf.stalk x →+* k),
      (∀ c, algebraMap _ X.S.functionField (α c) = algebraMap k X.F c) ∧
      (∀ c, β (α c) = c) ∧ ∀ a, β a = 0 ↔ a ∈ maximalIdeal _ := by
  let f := pointOfClosedPoint X.toSpec x h
  have he : f (closedPoint k) = x := pointOfClosedPoint_apply ..
  have hf : f ≫ X.toSpec = 𝟙 _ := pointOfClosedPoint_comp ..
  rw [← he]
  let y := closedPoint k
  let ρ := Scheme.stalkClosedPointTo f
  let α := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.presheaf.germ ⊤ (f y) trivial).hom
  refine ⟨α,ρ.hom,fun _ => X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_,?_⟩
  · intro c
    let t := (Scheme.ΓSpecIso (.of k)).inv c
    let b := X.S.presheaf.germ ⊤ (f y) (Opens.mem_top _) (X.toSpec.appTop t)
    change (stalkClosedPointIso (.of k)).hom (f.stalkMap y b) = c
    unfold b
    refine (congrArg (stalkClosedPointIso (.of k)).hom
      (f.germ_stalkMap_apply ⊤ y (Opens.mem_top _) (X.toSpec.appTop t))).trans ?_
    change (stalkClosedPointIso (.of k)).hom ((Spec (.of k)).presheaf.germ ⊤ y
      (Opens.mem_top _) ((f ≫ X.toSpec).appTop t)) = c
    rw [hf]
    change ((Spec (.of k)).presheaf.germ ⊤ y trivial ≫
      (stalkClosedPointIso (.of k)).hom) t = c
    rw [germ_stalkClosedPointIso_hom]
    exact (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.apply_symm_apply c
  intro a
  rw [← maximalIdeal_comap ρ.hom,Ideal.mem_comap,IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

theorem chartCoordinates {s : Fin N → X.F} (i : Fin N) (U : X.S.Opens) [Nonempty U]
    (hU : Set.range (fun x : Γ(X.S,U) => X.S.germToFunctionField U x) =
      ↑(Algebra.adjoin k (Set.range fun j => s j / s i))) :
    let τ := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom
    let := τ.toAlgebra
    ∃ w : Fin N → Γ(X.S,U), (∀ j, X.S.germToFunctionField U (w j) = s j / s i) ∧
      Function.Surjective (aeval (R := k) w) := by
  let τ := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom
  let := τ.toAlgebra
  let ι := (X.S.germToFunctionField U).hom
  have hw (j : Fin N) : ∃ b, ι b = s j/s i := by
    change s j/s i ∈ Set.range (fun x : Γ(X.S,U) => X.S.germToFunctionField U x)
    rw [hU]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  choose w hw using hw
  refine ⟨w,hw,?_⟩
  intro b
  have hb : ι b ∈ Algebra.adjoin k (Set.range fun j => s j / s i) := by
    change ι b ∈ (↑(Algebra.adjoin k (Set.range fun j => s j / s i)) : Set X.F)
    rw [← hU]
    exact ⟨b,rfl⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p,hp⟩ := hb
  refine ⟨p,?_⟩
  apply (Scheme.germToFunctionField_injective X.S U)
  change ι (aeval w p) = ι b
  have hτ : ι.comp (algebraMap k Γ(X.S,U)) = algebraMap k X.F := by
    ext c
    change ι (algebraMap k Γ(X.S,U) c) = _
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [aeval_def,eval₂_comp_left,hτ,show ι ∘ w = _ from funext hw]
  exact hp

end BCHM.BB
