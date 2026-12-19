module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

/-! Two evaluations on a single integral component of a finitely generated
coefficient algebra. Relations over an extension field persist after
specialization, by expanding their finitely many coefficients in a basis. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.NR.Matrices
variable {k F K : Type u} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K]

theorem component (S : Subalgebra k (ℕ → k)) [Algebra.FiniteType k S] :
    ∃ (I : Ideal S) (_ : I.IsPrime) (i j : ℕ) (a b : S ⧸ I →ₐ[k] k),
      i < j ∧ ∀ x : S, a (Ideal.Quotient.mkₐ k I x) = x.val i ∧
        b (Ideal.Quotient.mkₐ k I x) = x.val j := by
  let e (i : ℕ) := (Pi.evalAlgHom k (fun _ : ℕ => k) i).comp S.val
  have hp (i : ℕ) := RingHom.ker_isPrime (e i)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  choose p h hle using fun i : ℕ => Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal S) ≤ RingHom.ker (e i) from bot_le)
  have : Finite ((⊥ : Ideal S).minimalPrimes) :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing S ⊥).to_subtype
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨p i,h i⟩ : (⊥ : Ideal S).minimalPrimes))
  have he' : p i = p j := congrArg Subtype.val he
  wlog hij : i < j generalizing i j
  · exact this j i hn.symm he.symm he'.symm (by omega)
  let I := p i
  have hj : I ≤ RingHom.ker (e j) := he'.le.trans (hle j)
  exact ⟨I,(h i).1.1,i,j,Ideal.Quotient.liftₐ I (e i) (fun _ h => hle i h),
    Ideal.Quotient.liftₐ I (e j) (fun _ h => hj h),hij,fun _ => ⟨rfl,rfl⟩⟩

theorem specialize {ι : Type*} [Fintype ι] {S : Subalgebra k (ℕ → k)}
    (v : ι → F) (r : ι → S) (h : ∀ i, ∑ j, (r j).val i • v j = 0)
    (φ : S →ₐ[k] K) (σ : F →ₐ[k] K) : ∑ j, φ (r j) * σ (v j) = 0 := by
  let V := Submodule.span k (Set.range v)
  have : Module.Finite k V := Module.Finite.span_of_finite _ (Set.finite_range _)
  let b := Module.finBasis k V
  let w (j : ι) : V := ⟨v j,Submodule.subset_span (Set.mem_range_self _)⟩
  have hs (i : ℕ) : ∑ j, (r j).val i • w j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact h i
  have hr (d) : ∑ j, b.repr (w j) d • r j = 0 := by
    apply Subtype.ext
    funext i
    change S.val (∑ j, b.repr (w j) d • r j) i = (0 : k)
    rw [map_sum,Finset.sum_apply]
    have e := congrArg (b.coord d) (hs i)
    rw [map_sum,map_zero] at e
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans e
    rw [map_smul,map_smul]
    exact mul_comm (b.repr (w j) d) ((r j).val i)
  have hw (j : ι) : σ (v j) = ∑ d, b.repr (w j) d • σ (b d).val := by
    have e := congrArg (σ.toLinearMap.comp V.subtype) (b.sum_repr (w j))
    rw [map_sum] at e
    exact e.symm.trans (Finset.sum_congr rfl fun d _ => map_smul _ _ _)
  simp_rw [hw,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d _ => ?_
  have e := congrArg φ (hr d)
  rw [map_sum,map_zero] at e
  rw [← zero_mul (σ (b d).val),← e,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,mul_smul_comm,smul_mul_assoc]

theorem minors {n d : ℕ} {S : Subalgebra k (ℕ → k)}
    (v : Fin d → F) (r : Fin n → Fin n → Fin d → S)
    (h : ∀ m i j a b,
      (∑ t, (r i j t).val m • v t) * (∑ t, (r a b t).val m • v t) =
      (∑ t, (r i b t).val m • v t) * (∑ t, (r a j t).val m • v t))
    (φ : S →ₐ[k] K) (σ : F →ₐ[k] K) (i j a b : Fin n) :
    (∑ t, φ (r i j t) * σ (v t)) * (∑ t, φ (r a b t) * σ (v t)) =
    (∑ t, φ (r i b t) * σ (v t)) * (∑ t, φ (r a j t) * σ (v t)) := by
  let w (p : Fin d × Fin d) := v p.1 * v p.2
  let c (p : Fin d × Fin d) := r i j p.1 * r a b p.2 - r i b p.1 * r a j p.2
  have hc (m : ℕ) : ∑ p, (c p).val m • w p = 0 := by
    rw [Fintype.sum_prod_type]
    apply Eq.trans _ (sub_eq_zero.mpr (h m i j a b))
    simp only [Finset.sum_mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change (_ * _ - _ * _ : k) • (v x * v y) = _
    rw [sub_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  have h0 := specialize w c hc φ σ
  rw [Fintype.sum_prod_type] at h0
  apply sub_eq_zero.mp
  apply Eq.trans _ h0
  simp only [Finset.sum_mul_sum,← Finset.sum_sub_distrib,c,w,map_sub,map_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end BCHM.NR.Matrices
end
