module

public import BCHM.Session5.Avoid
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Very general specialization on a finite affine diagram. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical TensorProduct
universe u
namespace BCHM.Session4.Fibre
variable {k R : Type u} [Field k] [CommRing R]

/-- A finite presentation involves only countably many constants, even if
we also specify a countable list of elements to be preserved. -/
theorem fieldData (k : Type u) [Field k] [Algebra k R] [Algebra.FiniteType k R]
    (Z : Set R) (hZ : Z.Countable) :
    ∃ C : Set k, C.Countable ∧ ∀ {T : Type u} [CommRing T] (v : R →+* T) (s : k →+* T),
    (∀ c ∈ C, s c = v (algebraMap k R c)) →
    ∃ w : R →+* T, (∀ c, w (algebraMap k R c) = s c) ∧ ∀ z ∈ Z, w z = v z := by
  obtain ⟨G,hG⟩ := Algebra.FiniteType.out (R:=k) (A:=R)
  let x : G → R := Subtype.val
  let f := (aeval x : MvPolynomial G k →ₐ[k] R).toRingHom
  have hf : Function.Surjective f := by
    intro z
    have hz : z ∈ Algebra.adjoin k (Set.range x) := by
      rw [show Set.range x = (G : Set R) from Subtype.range_val,hG]
      trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  let p := Function.surjInv hf
  have hp (z : R) : f (p z) = z := Function.surjInv_eq hf z
  obtain ⟨F,hF⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (RingHom.ker f)
  let W := (F : Set (MvPolynomial G k)) ∪ p '' Z
  have hW : W.Countable := F.countable_toSet.union (hZ.image p)
  let D := ⋃ r ∈ W, (r.coeffs : Set k)
  refine ⟨D,hW.biUnion fun r _ => r.coeffs.countable_toSet,?_⟩
  intro T _ v s hs
  let g := eval₂Hom s (fun i => v (x i))
  have he (r) (hr : r ∈ W) : g r = v (f r) := by
    change eval₂Hom s _ r = v (eval₂Hom (algebraMap k R) x r)
    rw [map_eval₂Hom,coe_eval₂Hom,coe_eval₂Hom,eval₂_eq,eval₂_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hs _ (Set.mem_iUnion₂.mpr ⟨r,hr,coeff_mem_coeffs d (mem_support_iff.mp hd)⟩)]
    rfl
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    rw [← hF,Ideal.span_le]
    intro r hr
    have h : r ∈ RingHom.ker f := by rw [← hF]; exact Ideal.subset_span hr
    change g r = 0
    rw [he _ (.inl hr),RingHom.mem_ker.mp h,map_zero]
  let w := f.liftOfSurjective hf ⟨g,hker⟩
  have hw (r) : w (f r) = g r := f.liftOfSurjective_comp_apply hf ⟨g,hker⟩ r
  refine ⟨w,fun c => ?_,fun z hz => ?_⟩
  · rw [← show f (MvPolynomial.C c) = algebraMap k R c from aeval_C x c,hw]
    exact eval₂Hom_C _ _ _
  exact (congrArg w (hp z).symm).trans
    ((hw _).trans ((he (p z) (.inr ⟨z,hz,rfl⟩)).trans (congrArg v (hp z))))

theorem countableRing (Z : Set R) (hZ : Z.Countable) :
    ∃ A : Subring R, Countable A ∧ Z ⊆ A := by
  have : Countable Z := hZ.to_subtype
  let v := (aeval (Subtype.val : Z → R) : MvPolynomial Z ℤ →ₐ[ℤ] R).toRingHom
  refine ⟨v.range,(Set.countable_range v).to_subtype,?_⟩
  intro a ha
  exact ⟨X (⟨a,ha⟩ : Z),aeval_X _ _⟩

/-- Over an uncountable field every point and every prescribed countable
subring admit a closed specialization with the same kernel on that subring. -/
theorem specialize (k : Type u) [Field k] [IsAlgClosed k] [Uncountable k] [Algebra k R]
    [Algebra.FiniteType k R] (P : Ideal R) [P.IsPrime] (A : Subring R) [Countable A] :
    ∃ M : Ideal R, M.IsMaximal ∧ P ≤ M ∧ ∀ a : A, a.val ∈ M ↔ a.val ∈ P := by
  let q := Ideal.Quotient.mk P
  let I := {a : A // a.val ∉ P}
  have hn (i : I) : q i.val.val ≠ 0 :=
    fun e => i.property (Ideal.Quotient.eq_zero_iff_mem.mp e)
  obtain ⟨x,hx,h⟩ := NR.avoidElements k (fun i : I => q i.val.val) hn
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hx
  have he : P ≤ x.asIdeal.comap q := fun a ha => by
    rw [Ideal.mem_comap,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact Ideal.zero_mem _
  exact ⟨x.asIdeal.comap q,Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective,
    he,fun a => ⟨fun ha => Classical.byContradiction fun h' => h ⟨a,h'⟩ ha,fun ha => he ha⟩⟩

/-- Two homomorphisms from the diagram ring into fields with identical
kernel become equal after embedding their codomains into a common field. -/
theorem jointField {E F : Type u} [Field E] [Field F] (f : R →+* E) (g : R →+* F)
    (h : ∀ r, f r = 0 ↔ g r = 0) :
    ∃ (L : Type u) (_ : Field L) (e : E →+* L) (b : F →+* L), ∀ r, e (f r) = b (g r) := by
  let A := f.range
  have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker g :=
    fun r hr => (h r).mp (congrArg Subtype.val (RingHom.mem_ker.mp hr))
  let v := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g,hk⟩
  have hv (r) : v (f.rangeRestrict r) = g r :=
    f.rangeRestrict.liftOfSurjective_comp_apply f.rangeRestrict_surjective ⟨g,hk⟩ r
  have hi : Function.Injective v := by
    apply (injective_iff_map_eq_zero v).mpr
    intro r hr
    obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective r
    rw [hv] at hr
    exact Subtype.ext ((h x).mpr hr)
  letI : Algebra A F := v.toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A E F
    Subtype.val_injective hi
  let T := E ⊗[A] F
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  let i : E →ₐ[A] T := Algebra.TensorProduct.includeLeft
  let j : F →ₐ[A] T := Algebra.TensorProduct.includeRight
  refine ⟨T ⧸ M,inferInstance,q.comp i.toRingHom,q.comp j.toRingHom,fun r => ?_⟩
  change q (i (f r)) = q (j (g r))
  rw [← hv]
  exact congrArg q ((i.commutes (f.rangeRestrict r)).trans (j.commutes _).symm)

end BCHM.Session4.Fibre
end
