module

public import BCHM.Session5.LinearProjection
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Eliminating coordinates of an affine variety without introducing a
point at the origin. All coordinate changes are linear over k. -/
@[expose] public noncomputable section
open scoped Classical Polynomial
open Polynomial
universe u
namespace BCHM.NR.Projection
variable {k R E : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Field E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  {m : ℕ}

def Avoids {ι : Type*} (x : ι → R) : Prop :=
  ∀ I : Ideal R, I.IsPrime → (∀ i, x i ∈ I) → False

private theorem integralChange {ι κ : Type*} (x : ι → R) (w : κ → R)
    (hle : Algebra.adjoin k (Set.range w) ≤ Algebra.adjoin k (Set.range x))
    (hi : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) R)
    (hx : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i)) :
    Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) R := by
  let A := Algebra.adjoin k (Set.range w)
  let B := Algebra.adjoin k (Set.range x)
  letI : Algebra A B := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A B := by
    constructor
    rintro ⟨z,hz⟩
    refine IsIntegral.tower_bot (B := R) Subtype.val_injective ?_
    change IsIntegral A z
    change z ∈ Algebra.adjoin k (Set.range x) at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact hx i
    | algebraMap c => exact isIntegral_algebraMap (x := algebraMap k A c)
    | add _ _ _ _ ha hb => exact ha.add hb
    | mul _ _ _ _ ha hb => exact ha.mul hb
  exact Algebra.IsIntegral.trans B

private theorem specialZero {A : Subalgebra k R} (z : R) (p : A[X]) (d : ℕ)
    (hp : aeval z p = 0) (I : Ideal R) (hi : I.IsPrime)
    (he : p.map ((Ideal.Quotient.mk I).comp (algebraMap A R)) = Polynomial.X ^ d) : z ∈ I := by
  let f := Ideal.Quotient.mk I
  have h := map_aeval_eq_aeval_map (φ := f.comp (algebraMap A R)) (ψ := f)
    (show (algebraMap (R ⧸ I) (R ⧸ I)).comp (f.comp (algebraMap A R)) =
      f.comp (algebraMap A R) from rfl) p z
  rw [hp,map_zero,he,map_pow,aeval_X] at h
  by_contra hn
  exact pow_ne_zero d (show f z ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hn) h.symm

include E in
theorem eliminate [Infinite k] (inj : Function.Injective (algebraMap R E))
    (hd : Algebra.trdeg k E < m)
    (x : Fin (m+1) → R) (hx : Avoids x)
    (hi : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) R) :
    ∃ w : Fin m → R, Avoids w ∧ Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) R ∧
      ∀ i, w i ∈ Submodule.span k (Set.range x) := by
  let z := x 0
  let y : Fin m → R := fun i => x i.succ
  let e := algebraMap R E
  obtain ⟨v,q,hq,hv⟩ := direction (k := k) (fun i => e (y i) / e z) (by
    intro h
    have h' := h.lift_cardinalMk_le_trdeg
    exact hd.not_ge (by simpa only [Cardinal.mk_fin,Cardinal.lift_natCast,
      Cardinal.lift_uzero] using h'))
  let w (i : Fin m) := y i - algebraMap k R (v i) * z
  let A := Algebra.adjoin k (Set.range w)
  let B := Algebra.adjoin k (Set.range x)
  let u : Fin m → A := fun i => ⟨w i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hz : IsIntegral A z ∧ ∀ I : Ideal R, I.IsPrime → (∀ i, w i ∈ I) → z ∈ I := by
    by_cases h : z = 0
    · rw [h]
      exact ⟨isIntegral_zero,fun I _ _ => I.zero_mem⟩
    obtain ⟨p,d,hm,hp,hsp⟩ := monicProjection (e z) ((map_ne_zero_iff _ inj).mpr h)
      (e ∘ y) v q hq hv u (by
        intro i
        change e (w i) = _
        unfold w e
        rw [map_sub,map_mul,← IsScalarTower.algebraMap_apply]
        rfl)
    have he : aeval z p = 0 := by
      apply inj
      rw [map_zero]
      exact (aeval_algHom_apply (IsScalarTower.toAlgHom A R E) z p).symm.trans hp
    refine ⟨⟨p,hm,he⟩,fun I hI hw => specialZero z p d he I hI ?_⟩
    let f : A →ₐ[k] R ⧸ I := (Ideal.Quotient.mkₐ k I).comp A.val
    exact hsp f fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hw i)
  have hy (i : Fin m) : y i = w i + algebraMap k R (v i) * z := (sub_add_cancel _ _).symm
  refine ⟨w,fun I hI hw => hx I hI ?_,integralChange x w ?_ hi ?_,?_⟩
  · have h := hz.2 I hI hw
    refine Fin.cases h fun i => ?_
    change y i ∈ I
    rw [hy]
    exact I.add_mem (hw i) (I.mul_mem_left _ h)
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact B.sub_mem (Algebra.subset_adjoin (Set.mem_range_self _))
      (B.mul_mem (B.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_range_self _)))
  · refine Fin.cases hz.1 fun i => ?_
    change IsIntegral A (y i)
    rw [hy]
    have hwi : IsIntegral A (w i) := isIntegral_algebraMap (x := u i)
    have hv' : IsIntegral A (algebraMap k R (v i)) := isIntegral_algebraMap (x := algebraMap k A (v i))
    exact hwi.add (hv'.mul hz.1)
  · intro i
    unfold w
    rw [← Algebra.smul_def]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i.succ))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))

end BCHM.NR.Projection
end
