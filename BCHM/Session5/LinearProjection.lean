module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A linear projection preserving separation from the origin.
A missing direction v yields a monic equation for the eliminated
coordinate. Over the origin the equation specializes to a pure power. -/
@[expose] public noncomputable section
open scoped Classical Polynomial
open Polynomial
universe u
namespace BCHM.NR.Projection
variable {k E : Type u} [Field k] [Field E] [Algebra k E] {ι : Type*}

theorem direction [Infinite k] (y : ι → E) (h : ¬ AlgebraicIndependent k y) :
    ∃ (v : ι → k) (q : MvPolynomial ι k),
      MvPolynomial.aeval y q = 0 ∧ MvPolynomial.aeval v q = 1 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨v,hv⟩ : ∃ v : ι → k, MvPolynomial.aeval v q ≠ 0 := by
    by_contra! hh
    exact hn (MvPolynomial.funext fun v => (hh v).trans (map_zero _).symm)
  exact ⟨v,MvPolynomial.C (MvPolynomial.aeval v q)⁻¹ * q,by rw [map_mul,hq,mul_zero],
    by rw [map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,inv_mul_cancel₀ hv]⟩

private theorem evalDirection {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (v : ι → k) (q : MvPolynomial ι k)
    (hq : MvPolynomial.aeval v q = 1) (r : ι → R[X]) (f : R[X] →ₐ[k] S)
    (h : ∀ i, f (r i) = algebraMap k S (v i)) : f (MvPolynomial.aeval r q) = 1 := by
  rw [MvPolynomial.comp_aeval_apply,show (fun i => f (r i)) =
    (fun i => (Algebra.ofId k S) (v i)) from funext h,
    ← MvPolynomial.comp_aeval_apply,hq,map_one]

theorem monicProjection {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra R E] [IsScalarTower k R E]
    (z : E) (hz : z ≠ 0) (y : ι → E) (v : ι → k)
    (q : MvPolynomial ι k) (hy : MvPolynomial.aeval (fun i => y i / z) q = 0)
    (hv : MvPolynomial.aeval v q = 1)
    (w : ι → R) (hw : ∀ i, algebraMap R E (w i) = y i - algebraMap k E (v i) * z) :
    ∃ (p : R[X]) (d : ℕ), p.Monic ∧ aeval z p = 0 ∧
      ∀ {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
        (∀ i, f (w i) = 0) → p.map f.toRingHom = Polynomial.X ^ d := by
  let r : ι → R[X] := fun i => C (algebraMap k R (v i)) + C (w i) * Polynomial.X
  let P := MvPolynomial.aeval r q
  have hc : P.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    exact evalDirection v q hv r ((aeval (0:R)).restrictScalars k) (by
      intro i
      change aeval (0:R) (C _ + C _ * Polynomial.X) = _
      simp)
  have he : aeval z⁻¹ P = 0 := by
    let f : R[X] →ₐ[k] E := (aeval z⁻¹).restrictScalars k
    have hf (i) : f (r i) = y i / z := by
      change aeval z⁻¹ (C (algebraMap k R (v i)) + C (w i) * Polynomial.X) = _
      rw [map_add,map_mul,aeval_C,aeval_C,aeval_X,hw,← IsScalarTower.algebraMap_apply]
      field_simp
      ring
    change f (MvPolynomial.aeval r q) = _
    rw [MvPolynomial.comp_aeval_apply,show (fun i => f (r i)) = _ from funext hf,hy]
  refine ⟨P.reverse,P.natDegree,?_,?_,?_⟩
  · have ht : P.natTrailingDegree = 0 :=
      Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero (hc.trans_ne one_ne_zero))
    rw [Monic,reverse_leadingCoeff,trailingCoeff,ht,hc]
  · let := invertibleOfNonzero (inv_ne_zero hz)
    have hu := (eval₂_reverse_eq_zero_iff (algebraMap R E) z⁻¹ P).mpr he
    rwa [invOf_eq_inv,inv_inv] at hu
  · intro S _ _ f hf
    have h : P.map f.toRingHom = 1 := by
      apply evalDirection v q hv r (mapAlgHom f)
      intro i
      simp [r,hf,Polynomial.algebraMap_apply]
    rw [Polynomial.reverse,← reflect_map,h,reflect_one]

end BCHM.NR.Projection
end
