module

import BCHM.Divisors
public import BCHM.Session2.AmbientDescent
import BCHM.Session3.Crossings
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Principalize the product of two opposite fractional ideals. Unlike
clearing both by an arbitrary common denominator, this product is the
unit ideal off the original support. Dividing a local generator of the
product into its two factors computes the moving divisor of either one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y W : Variety k}

structure Free (a : Modification Y W) (D : Divisor W) (H : Divisor Y) : Prop where
  cartier : Cartier H
  sections : ∀ s ∈ Sections D, a.pull s ∈ Sections H
  gen : ∀ y : Y.S, ∃ s ∈ Sections D, GeneratesAt H 1 (a.pull s) y

theorem Free.nef {a : Modification Y W} {D : Divisor W} {H : Divisor Y} (h : Free a D H)
    (hy : IsNormal Y.S) : Nef a.f H := by
  apply Systems.nef_generated hy _ H (m := 1) Nat.one_pos (by simpa using h.cartier)
  intro y
  obtain ⟨s,hs,hg⟩ := h.gen y
  refine ⟨_,(section_iff _ _ _ _ hg.1).mpr fun P _ => ?_,hg⟩
  simpa using sectionAtPrime (h.sections s hs) hg.1 P

abbrev Pair (D : Divisor W) := Sections D × Sections (-D)

theorem splitFree (a : Modification Y W) (D : Divisor W) (G : Divisor Y)
    (low : ∀ i : Pair D, a.pull (i.1.val * i.2.val) ≠ 0 → ∀ P,
      G P ≤ (ord P (a.pull (i.1.val * i.2.val)) : ℝ))
    (gen : ∀ x : Y.S, ∃ (i : Pair D) (V : Y.S.Opens),
      a.pull (i.1.val * i.2.val) ≠ 0 ∧ x ∈ V ∧
      ∀ P : Prime Y, P.val ∈ V → G P = (ord P (a.pull (i.1.val * i.2.val)) : ℝ)) :
    ∃ H, Free a D H := by
  let f (s : W.F) (P : Prime Y) := (ord P (a.pull s) : ℝ)
  have aux (x : Y.S) : ∃ (s : Sections D) (t : Sections (-D)) (V : Y.S.Opens),
      a.pull s.val ≠ 0 ∧ a.pull t.val ≠ 0 ∧ x ∈ V ∧
      ∀ P : Prime Y, P.val ∈ V → G P = f s P + f t P ∧
        ∀ u ∈ Sections D, a.pull u ≠ 0 → f s P ≤ f u P := by
    obtain ⟨⟨s,t⟩,V,hst,hv,hg⟩ := gen x
    rw [map_mul] at hst
    have hs := left_ne_zero_of_mul hst
    have ht := right_ne_zero_of_mul hst
    refine ⟨s,t,V,hs,ht,hv,fun P hp => ?_⟩
    have h (z : W.F) (hz : a.pull z ≠ 0) :
        (ord P (a.pull (z*t.val)) : ℝ) = f z P + f t P := by
      simp only [f,ord,map_mul,Scheme.ord_mul hz ht,Int.cast_add]
    have he := (hg P hp).trans (h s hs)
    refine ⟨he,fun u hu hu' => ?_⟩
    have hl : G P ≤ (ord P (a.pull (u*t.val)) : ℝ) :=
      low (⟨u,hu⟩,t) (by change a.pull (u*t.val) ≠ 0; rw [map_mul];exact mul_ne_zero hu' ht) P
    rw [he,h u hu'] at hl
    exact le_of_add_le_add_right hl
  choose s t V hs ht hv he using aux
  let η := genericPoint Y.S
  obtain ⟨A,hA,_⟩ := principalExists _ (hs η)
  obtain ⟨B,hB,_⟩ := principalExists _ (ht η)
  let d := fun P : Prime Y => -f (s P.val) P
  have hd (P : Prime Y) (hp : d P ≠ 0) : P ∈ A.support ∪ B.support ∪ G.support := by
    by_contra hn
    simp only [Finset.mem_union,Finsupp.mem_support_iff,not_or,not_not] at hn
    have ha : f (s η) P = 0 := (hA.2 P).symm.trans hn.1.1
    have hb : f (t η) P = 0 := (hB.2 P).symm.trans hn.1.2
    have h₁ := (he P.val P (hv _)).2 _ (s η).property (hs _)
    have h₂ : G P ≤ (ord P (a.pull ((s P.val).val*(t η).val)) : ℝ) :=
      low (s P.val,t η) (by rw [map_mul];exact mul_ne_zero (hs _) (ht _)) P
    rw [map_mul,ord,Scheme.ord_mul (hs _) (ht _),Int.cast_add] at h₂
    change G P ≤ f (s P.val) P + f (t η) P at h₂
    rw [hb,add_zero,hn.2] at h₂
    exact hp (neg_eq_zero.mpr (le_antisymm (h₁.trans ha.le) h₂))
  let H : Divisor Y := Finsupp.onFinset _ d hd
  have hg (x : Y.S) (P : Prime Y) (hp : P.val ∈ V x) : H P = -f (s x) P := by
    change -f (s P.val) P = _
    exact congrArg Neg.neg (le_antisymm
      ((he P.val P (hv _)).2 _ (s x).property (hs _))
      ((he x P hp).2 _ (s P.val).property (hs _)))
  refine ⟨H,fun x => ⟨V x,(a.pull (s x).val)⁻¹,hv x,inv_ne_zero (hs _),fun P hp => ?_⟩,
    fun u hu x => ?_,fun x => ⟨_,(s x).property,hs x,V x,hv x,fun P hp => ?_⟩⟩
  · rw [hg _ _ hp,ord,Scheme.ord_inv,Int.cast_neg]
    rfl
  · by_cases hu' : a.pull u = 0
    · exact .inl hu'
    refine .inr fun P _ => ?_
    rw [hg _ _ (hv P.val)]
    exact sub_nonneg.mpr ((he P.val P (hv _)).2 _ hu hu')
  · rw [hg _ _ hp,Nat.cast_one,one_mul]
    exact add_neg_cancel _

theorem products [IsAffine W.S] (hw : IsNormal W.S) (D : Divisor W) :
    ∃ b : Pair D → Γ(W.S,⊤), ∀ i, W.S.germToFunctionField ⊤ (b i) = i.1.val * i.2.val := by
  have h (i : Pair D) : ∃ t : Γ(W.S,⊤), W.S.germToFunctionField ⊤ t = i.1.val * i.2.val := by
    apply exists_germToFunctionField_eq_of_forall_mem_range
    intro x
    apply regOfLocal hw
    simpa using localMul (i.1.property x.val) (i.2.property x.val)
  choose b hb using h
  exact ⟨b,hb⟩

theorem productFree [IsAffine W.S] (hw : IsNormal W.S) (D : Divisor W) :
    ∃ I : W.S.IdealSheafData, (∀ w : W.S, w ∉ support D → w ∉ I.support) ∧
      ∀ {Y : Variety k} (a : Modification Y W), (∀ y, InvertibleAt (I.comap a.f) y) →
      ∃ H, Free a D H := by
  obtain ⟨b,hb⟩ := products hw D
  let I := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range b))
  refine ⟨I,?_,?_⟩
  · intro w hw'
    have one (A : Divisor W) (ha : w ∉ support A) :
        ∃ s ∈ Sections A, s ≠ 0 ∧ Reg w s⁻¹ := by
      obtain ⟨s,hs,hle,_,V,hv,he⟩ := Systems.avoid hw A w ha
      have hs' (P : Prime W) (h : P.val ⤳ w) : (ord P s:ℝ) = 0 := by
        have hz : A P = 0 := Finsupp.notMem_support_iff.mp
          fun hP => ha (Set.mem_iUnion₂.mpr ⟨P,hP,specializes_iff_mem_closure.mp h⟩)
        simpa [hz] using he P (h.mem_open V.isOpen hv)
      refine ⟨s,fun _ => .inr fun P _ => hle P,hs,
        regOfLocal hw (.inr fun P h => ?_)⟩
      · simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.zero_apply,add_zero]
        exact neg_nonneg.mpr (hs' P h).le
    obtain ⟨s,hs,hs0,u,hu⟩ := one D hw'
    obtain ⟨t,ht,ht0,v,hv⟩ := one (-D) (by simpa [support] using hw')
    let i : Pair D := (⟨s,hs⟩,⟨t,ht⟩)
    have he : W.S.presheaf.germ ⊤ w trivial (b i) * (u*v) = 1 := by
      apply FaithfulSMul.algebraMap_injective _ W.S.functionField
      rw [map_mul,map_mul,map_one,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top w),hb,hu,hv]
      change s*t*(s⁻¹*t⁻¹) = 1
      rw [← mul_inv,mul_inv_cancel₀ (mul_ne_zero hs0 ht0)]
    have hmem := (W.S.mem_basicOpen _ _ trivial).mpr (IsUnit.of_mul_eq_one _ he)
    intro h
    change w ∈ W.S.zeroLocus (U := ⊤) (Ideal.span (Set.range b)) at h
    rw [Scheme.mem_zeroLocus_iff] at h
    exact h _ (Ideal.subset_span (Set.mem_range_self i)) hmem
  intro Y a h
  have hc : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap a.f) := by
    apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
    intro y
    obtain ⟨V,hv,t,ht,he⟩ := h y
    exact ⟨_,V.property,hv,t,isRegular_iff_mem_nonZeroDivisors.mpr ht,he⟩
  have hh (y : Y.S) := spanOn a.f b y
  obtain ⟨G,_,hle,hg⟩ := Systems.moving (Y := Y) _ hc
    (fun i : Pair D => a.pull (i.1.val*i.2.val)) (by
      intro y
      obtain ⟨c,he,hc⟩ := hh y
      refine ⟨c,he,fun i => ?_⟩
      rw [hc,← scalarAt _ y,← stalk_comm,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (a.f y)),hb])
  exact splitFree a D G hle hg

end BCHM.Comparison.Ambient
end
