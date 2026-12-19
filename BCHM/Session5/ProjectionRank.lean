module

public import BCHM.Session1.BoundedHilbert
import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Algebraic.Basic

/-! A degree estimate from two sections of a linear system. Adjoining
one ratio to the scalar field measures the growth of each step of the pencil. -/
@[expose] public noncomputable section
open Module Submodule Polynomial
open scoped Classical
universe u
namespace BCHM.NR.Projection
variable {k K E : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E]

theorem powers {ι : Type*} [Fintype ι] (r : K) (hr : Transcendental k r)
    (v : ι → E) (hv : LinearIndependent K v) (j : ℕ) :
    LinearIndependent k (fun z : Fin j × ι => algebraMap K E r ^ z.1.val * v z.2) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h z
  let p (a : ι) := ∑ i : Fin j, Polynomial.C (c (i,a)) * (Polynomial.X : k[X])^i.val
  have h' : ∑ a, aeval r (p a) • v a = 0 := by
    rw [Fintype.sum_prod_type] at h
    rw [← h,Finset.sum_comm]
    simp only [p,map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.sum_mul,
      Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_assoc]
  have hz := transcendental_iff.mp hr (p z.2) (Fintype.linearIndependent_iff.mp hv _ h' z.2)
  have hz' := congrArg (fun q : k[X] => q.coeff z.1.val) hz
  simp [p,finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] at hz'
  exact hz'

theorem finiteExtend (K : Type u) [Field K] [Algebra k K] [Algebra K E] [IsScalarTower k K E]
    (S : Submodule k E) [Module.Finite k S] : Module.Finite K (span K (S : Set E)) := by
  obtain ⟨b,hb⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite k S))
  obtain ⟨hfin,hb⟩ := hb
  rw [← hb,span_span_of_tower k K]
  exact Module.Finite.span_of_finite _ hfin

theorem pencilStep (r : K) (hr : Transcendental k r)
    (S U V : Submodule k E) [Module.Finite k S] [Module.Finite k U] [Module.Finite k V]
    (hs : S ≤ U) (hu : U ≤ V) (hm : ∀ t ∈ U, algebraMap K E r * t ∈ V) :
    finrank k U + finrank K (span K (S : Set E)) ≤ finrank k V := by
  have := finiteExtend K S
  obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (S : Set E)
  have h0 : r ≠ 0 := by
    rintro h
    exact hr (h.symm ▸ isAlgebraic_zero)
  have h := Bounded.GrowthBound.step _ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr h0) v
    (powers r hr v hi) U V (fun i => hs (hv i)) hu hm
  simpa only [Fintype.card_fin] using h

open AlgebraicGeometry Bounded Bounded.GrowthBound
attribute [local instance] Variety.scalars

theorem pencilGrowth {T : Variety k} (ht : IsNormal T.S)
    (K : Type u) [Field K] [Algebra k K] [Algebra K T.F] [IsScalarTower k K T.F]
    (r : K) (hr : Transcendental k r) (D J : Divisor T)
    (h : (1 : T.F) ∈ complete J 1) (hr' : algebraMap K T.F r ∈ complete J 1)
    (hf : ∀ A : Divisor T, Module.Finite k (span k (complete A 1))) (l : ℕ) :
    hZero D + l * finrank K (span K (complete D 1)) ≤ hZero (D + l • J) := by
  let A (a : ℕ) := D + a • J
  let S (a : ℕ) := span k (complete (A a) 1)
  have hmul (j : ℕ) (t : T.F) (ht' : t ∈ complete J 1) (z : T.F) (hz : z ∈ S j) :
      t*z ∈ S (j+1) := by
    have he : A (j+1) = J + A j := by
      rw [show A (j+1) = D + (j+1) • J from rfl,succ_nsmul,← add_assoc,add_comm]
    unfold S
    rw [he]
    exact subset_span (multiply ht' (Session1.section_span_mem ht (A j) z hz))
  have hm (j : ℕ) : S j ≤ S (j+1) := fun z hz => by simpa using hmul j 1 h z hz
  have he : S 0 = span k (complete D 1) := by simp [S,A]
  induction l with
  | zero => simp
  | succ l ih =>
    have := hf D
    have : Module.Finite k (S l) := hf _
    have : Module.Finite k (S (l+1)) := hf _
    have hle : span k (complete D 1) ≤ S l := he ▸
      (monotone_nat_of_le_succ hm (Nat.zero_le l))
    have hh := pencilStep r hr _ _ _ hle (hm l) (hmul l _ hr')
    rw [span_span_of_tower k K] at hh
    rw [Nat.succ_mul,← add_assoc]
    exact (Nat.add_le_add_right ih _).trans hh

end BCHM.NR.Projection
end
