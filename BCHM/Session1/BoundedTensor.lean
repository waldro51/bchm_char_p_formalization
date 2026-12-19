module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

open scoped Classical TensorProduct
open Algebra
noncomputable section
universe u
namespace BCHM.Bounded

variable {k E L : Type u} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]

private lemma point [IsAlgClosed k] (S : Type u) [CommRing S] [Nontrivial S]
    [Algebra k S] [FiniteType k S] : Nonempty (S →ₐ[k] k) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (S ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(IsAlgClosed.lift : S ⧸ I →ₐ[k] k).comp (Ideal.Quotient.mkₐ k I)⟩

lemma tensor_coord_left {A : Type u} [CommRing A] [Algebra k A] {ι : Type u} (B : Module.Basis ι k A)
    {S T : Type u} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (x : A ⊗[k] S) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft B
      (Algebra.TensorProduct.map (AlgHom.id k A) f x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft B x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp [map_smul]
  | add a b ha hb => simp [ha, hb]

/-- Keep a nonzero coordinate invertible when descending to a finite type algebra. -/
private lemma descends {A : Type u} [CommRing A] [Algebra k A] (x : A ⊗[k] L) (hx : x ≠ 0) :
    ∃ s : Finset L, ∀ S : Subalgebra k L, (s : Set L) ⊆ S →
    ∃ z : A ⊗[k] S, Algebra.TensorProduct.map (AlgHom.id k A) S.val z = x ∧
      ∀ f : S →ₐ[k] k, Algebra.TensorProduct.map (AlgHom.id k A) f z ≠ 0 := by
  let B := Module.Free.chooseBasis k A
  let c := TensorProduct.equivFinsuppOfBasisLeft B x
  have hc : c ≠ 0 := (map_ne_zero_iff _ (TensorProduct.equivFinsuppOfBasisLeft B).injective).mpr hx
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hc
  refine ⟨insert (c i)⁻¹ (c.support.image c), fun S hs => ?_⟩
  have hcS (j) : c j ∈ S := by
    by_cases hj : c j = 0
    · rw [hj]; exact S.zero_mem
    exact hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finsupp.mem_support_iff.mpr hj)))
  let d (j) : S := ⟨c j, hcS j⟩
  let z := ∑ j ∈ c.support, B j ⊗ₜ[k] d j
  have h : Algebra.TensorProduct.map (AlgHom.id k A) S.val z = x := by
    have h := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply x
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
    simpa [z,d,c,Finsupp.sum] using h
  refine ⟨z,h,fun f hf => ?_⟩
  have he := tensor_coord_left B S.val z i
  rw [h] at he
  have hei : TensorProduct.equivFinsuppOfBasisLeft B z i = d i := Subtype.ext he.symm
  have hfi := tensor_coord_left B f z i
  rw [hf, map_zero, Finsupp.zero_apply, hei] at hfi
  let t : S := ⟨(c i)⁻¹,hs (Finset.mem_insert_self ..)⟩
  have hdt : d i * t = 1 := Subtype.ext (mul_inv_cancel₀ (Finsupp.mem_support_iff.mp hi))
  have hfdt := congrArg f hdt
  rw [map_mul, ← hfi, zero_mul, map_one] at hfdt
  exact zero_ne_one hfdt

/-- Two extensions of an algebraically closed field have an integral tensor
product. Specialize the coefficients of both factors at the same closed point. -/
theorem tensorDomain (k E L : Type u) [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [IsAlgClosed k] : IsDomain (E ⊗[k] L) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, ?_⟩
  · intro x y h
    by_contra! hn
    obtain ⟨s,hs⟩ := descends x hn.1
    obtain ⟨t,ht⟩ := descends y hn.2
    let S := adjoin k ((s ∪ t : Finset L) : Set L)
    obtain ⟨a, ha, ha'⟩ := hs S (fun _ hx => subset_adjoin (Finset.mem_union_left _ hx))
    obtain ⟨b, hb, hb'⟩ := ht S (fun _ hy => subset_adjoin (Finset.mem_union_right _ hy))
    have hab : a * b = 0 := by
      apply (TensorProduct.equivFinsuppOfBasisLeft (Module.Free.chooseBasis k E)).injective
      apply Finsupp.ext
      intro i
      apply (show Function.Injective S.val from Subtype.val_injective)
      rw [← tensor_coord_left, ← tensor_coord_left, map_mul, ha, hb, h]
      simp
    obtain ⟨f⟩ := point (k := k) S
    have := (Algebra.TensorProduct.rid k k E).injective.isDomain _
    exact mul_ne_zero (ha' f) (hb' f) (by rw [← map_mul, hab, map_zero])
  · exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k E L
      (algebraMap k E).injective (algebraMap k L).injective

namespace GraphChange
variable {A : Type u} [CommRing A] [Algebra k A]

private lemma injective_right {S : Subalgebra k L} :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k A) S.val) := by
  intro x y he
  let B := Module.Free.chooseBasis k A
  apply (TensorProduct.equivFinsuppOfBasisLeft B).injective
  apply Finsupp.ext
  intro i
  apply (show Function.Injective S.val from Subtype.val_injective)
  rw [← tensor_coord_left,← tensor_coord_left,he]

private lemma exchange {S T : Type u} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (σ : A →ₐ[k] E) (f : S →ₐ[k] T) (x : A ⊗[k] S) :
    Algebra.TensorProduct.map σ (AlgHom.id k T)
        (Algebra.TensorProduct.map (AlgHom.id k A) f x) =
      Algebra.TensorProduct.map (AlgHom.id k E) f
        (Algebra.TensorProduct.map σ (AlgHom.id k S) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add,hx,hy]

/-- Over algebraically closed constants, descend a prospective zero-divisor
relation to a finite type subalgebra of the extending field. A common
specialization preserves both the reduction of the first factor and a
nonzero coefficient of the second factor. -/
theorem geometric [IsAlgClosed k] (σ : A →ₐ[k] E)
    (ha : ∀ a : A, IsUnit a ∨ IsNilpotent a)
    (x y : A ⊗[k] L) (hx : Algebra.TensorProduct.map σ (AlgHom.id k L) x ≠ 0)
    (h : x*y = 0) : y = 0 := by
  by_contra hy
  obtain ⟨s,hs⟩ := descends x (show x ≠ 0 from fun he => hx (by rw [he,map_zero]))
  obtain ⟨t,ht⟩ := descends y hy
  obtain ⟨u,hu⟩ := descends _ hx
  let S := adjoin k (((s ∪ t) ∪ u : Finset L) : Set L)
  obtain ⟨a,fa,_⟩ := hs S (fun _ hz =>
    subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
  obtain ⟨b,fb,hb⟩ := ht S (fun _ hz =>
    subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
  obtain ⟨c,fc,hc⟩ := hu S (fun _ hz => subset_adjoin (Finset.mem_union_right _ hz))
  have he : Algebra.TensorProduct.map σ (AlgHom.id k S) a = c := by
    apply injective_right
    rw [← exchange,fa,fc]
  have hab : a*b = 0 := by
    apply injective_right
    rw [map_mul,fa,fb,h,map_zero]
  obtain ⟨f⟩ := point (k := k) S
  let π := (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) f)
  have hv : σ (π a) ≠ 0 := by
    have hπ : σ (π a) = Algebra.TensorProduct.rid k k E
        (Algebra.TensorProduct.map (AlgHom.id k E) f c) := by
      rw [← he, ← exchange]
      unfold π
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      generalize Algebra.TensorProduct.map (AlgHom.id k A) f a = w
      induction w using TensorProduct.inductionOn with
      | tmul r s => simp [map_smul]
      | add x y hx hy => simp only [map_add,hx,hy]
    rw [hπ]
    exact (map_ne_zero_iff _ (Algebra.TensorProduct.rid k k E).injective).mpr (hc f)
  rcases ha (π a) with hu | ⟨n,hn⟩
  · have h' : π a * π b = π a * 0 := by rw [← map_mul,hab,map_zero,mul_zero]
    exact hb f ((map_eq_zero_iff _ (Algebra.TensorProduct.rid k k A).injective).mp
      (hu.mul_right_inj.mp h'))
  · exact pow_ne_zero n hv (by rw [← map_pow,hn,map_zero])

end GraphChange
end BCHM.Bounded
end
end
