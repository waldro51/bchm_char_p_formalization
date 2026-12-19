module

import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

public import BCHM.Types.BasePointFree
import BCHM.Session4.StageRestrict
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF
variable {k : Type u} [Field k] {X : Variety k}

private theorem generatorsAgree {I : X.S.IdealSheafData} {A B : X.S.affineOpens}
    {a : Γ(X.S,A.val)} {b : Γ(X.S,B.val)} (ha : I.ideal A = Ideal.span {a})
    (hb : I.ideal B = Ideal.span {b}) (hna : a ≠ 0)
    (P : Prime X) (hu : P.val ∈ A.val) (hv : P.val ∈ B.val)
    [Nonempty A.val] [Nonempty B.val] :
    ord P (X.S.germToFunctionField A.val a) = ord P (X.S.germToFunctionField B.val b) := by
  have eqn (V : X.S.affineOpens) (t : Γ(X.S,V.val)) (ht : I.ideal V = Ideal.span {t})
      (hx : P.val ∈ V.val) :
      IdealSheafData.stalk I P.val = Ideal.span {X.S.presheaf.germ V.val P.val hx t} := by
    rw [IdealSheafData.stalk_eq_map_germ _ _ V hx, ht, Ideal.map_span]
    simp
  obtain ⟨u,hu'⟩ := Ideal.span_singleton_eq_span_singleton.mp
    ((eqn A a ha hu).symm.trans (eqn B b hb hv))
  have h₀ : X.S.presheaf.germ A.val P.val hu a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral _ _ _)).mpr hna
  unfold ord
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hu,
    ← X.S.algebraMap_germ_eq_germToFunctionField hv,← hu',map_mul,
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero h₀)
      (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,add_zero]

/-- The order function of an invertible ideal has finite support, including
on a nonnormal model. No choice of normalization is needed. -/
theorem idealDivisorExists (I : X.S.IdealSheafData) (h : ∀ x, InvertibleAt I x) :
    ∃ E : Divisor X, IdealDivisor I E := by
  choose A hx t hn he using h
  letI inhabited (x : X.S) : Nonempty (A x).val := ⟨⟨x,hx x⟩⟩
  have ht (x : X.S) : t x ≠ 0 := by
    have : IsDomain Γ(X.S,(A x).val) := IsIntegral.component_integral _
    exact mem_nonZeroDivisors_iff_ne_zero.mp (hn x)
  let f (x : X.S) := X.S.germToFunctionField (A x).val (t x)
  let g (P : Prime X) := (ord P (f P.val) : ℝ)
  have hg (x : X.S) (P : Prime X) (hp : P.val ∈ (A x).val) :
      g P = (ord P (f x) : ℝ) :=
    congrArg Int.cast (generatorsAgree (he P.val) (he x) (ht P.val) P (hx P.val) hp)
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((A x).val : Set X.S))
    (fun x => (A x).val.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have hfin : (Function.support g).Finite := by
    apply (s.finite_toSet.biUnion (fun x _ => finiteOrderSupport (f x))).subset
    intro P hp
    obtain ⟨x,hx',hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨x,hx',fun hz => hp ((hg x P hv).trans (by simp [hz]))⟩
  refine ⟨Finsupp.ofSupportFinite g hfin,fun x => ⟨A x,hx x,t x,he x,?_⟩⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField (hx x)]
  exact ⟨(map_ne_zero_iff _ (X.S.germToFunctionField_injective _)).mpr (ht x),hg x⟩

theorem idealSupport (hx : IsNormal X.S) {I : X.S.IdealSheafData} {E : Divisor X}
    (h : IdealDivisor I E) : 0 ≤ E ∧ support E = (I.support : Set X.S) := by
  constructor
  · intro P
    obtain ⟨A,hx,t,ht,hne,hh⟩ := h P.val
    rw [Finsupp.zero_apply,hh P hx]
    have hne' : X.S.presheaf.germ A.val P.val hx t ≠ 0 :=
      fun he => hne (by rw [he,map_zero])
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne'
  · ext x
    obtain ⟨A,hx',t,ht,he⟩ := h x
    apply not_iff_not.mp
    change x ∉ support E ↔ x ∉ I.support
    rw [← Stacks.Divisors.stalk_eq_top_iff_notMem_support,
      IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hx' ht,
      Ideal.span_singleton_eq_top]
    exact (unitOfFrame hx rfl ⟨_,hx',he⟩).symm

end BCHM.Session4
end
