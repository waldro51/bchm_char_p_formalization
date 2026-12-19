module

public import BCHM.Session5.ProjectionRank
import Mathlib.Tactic.FieldSimp

/-! Hilbert functions after adjoining a parameter to the scalar field.
The projection can be chosen over that larger field. -/
@[expose] public noncomputable section
open AlgebraicGeometry Module Submodule
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n m : ℕ} {D G : Divisor X}
  {K : Type u} [Field K] [Algebra K X.F]
attribute [local instance] Variety.scalars

theorem productInSpan {u v : X.F} (hu : u ∈ span K (complete D 1))
    (hv : v ∈ span K (complete G 1)) :
    u*v ∈ span K (complete (D+G) 1) := by
  induction hu using span_induction with
  | mem a ha =>
    induction hv using span_induction with
    | mem b hb => exact subset_span (multiply ha hb)
    | zero => simp
    | add _ _ _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

theorem powerInSpan {u : X.F} (hu : u ∈ span K (complete D 1)) (j : ℕ) :
    u^j ∈ span K (complete (j • D) 1) := by
  induction j with
  | zero =>
    rw [pow_zero,zero_smul]
    exact subset_span (Or.inr fun P _ => by simp [ord])
  | succ j ih => rw [pow_succ,succ_nsmul]; exact productInSpan ih hu

theorem evaluateSpan {s : X.F} (h : s ∈ complete D 1)
    (x : Fin m → X.F) (hx : ∀ j, s * x j ∈ span K (complete D 1))
    (b : ℕ) (q : Poly m K) (hq : q.totalDegree ≤ b) :
    s^b * MvPolynomial.aeval x q ∈ span K (complete (b • D) 1) := by
  have hprod (e : Fin m →₀ ℕ) (T : Finset (Fin m)) :
      s^(∑ j ∈ T, e j) * (∏ j ∈ T, (x j)^(e j)) ∈
        span K (complete ((∑ j ∈ T, e j) • D) 1) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.sum_empty,zero_smul,pow_zero,mul_one]
      exact subset_span (Or.inr fun P _ => by simp [ord])
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,add_smul,pow_add,
        mul_mul_mul_comm,← mul_pow]
      exact productInSpan (powerInSpan (hx j) _) ih
  have hq' : q ∈ MvPolynomial.restrictTotalDegree (Fin m) K b :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq
  rw [MvPolynomial.restrictTotalDegree,MvPolynomial.restrictSupport_eq_span] at hq'
  clear hq
  induction hq' using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨e,he,rfl⟩ := hq
    have he' : (∑ j, e j) ≤ b := by
      change e.sum (fun _ i => i) ≤ b at he
      rwa [Finsupp.sum_fintype _ _ (by simp)] at he
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he'
    rw [MvPolynomial.aeval_monomial,map_one,one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),ha,add_comm _ a,pow_add,mul_assoc,add_smul]
    exact productInSpan (subset_span (power h a)) (hprod e _)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem spanLower [Algebra k K] [IsScalarTower k K X.F]
    (hf : ∀ A : Divisor X, Module.Finite k (span k (complete A 1)))
    {s : X.F} (hs : s ≠ 0) (h : s ∈ complete D 1)
    (x : Fin (n+1) → X.F) (hx : ∀ j, s*x j ∈ span K (complete D 1))
    (g : Poly (n+1) K) (hg : g ≠ 0)
    (hker : RingHom.ker (MvPolynomial.aeval x).toRingHom = Ideal.span {g})
    (b l : ℕ) (hl : b+g.totalDegree ≤ l) :
    g.totalDegree * Fintype.card (Sym (Fin (n+1)) b) ≤ finrank K (span K (complete (l • D) 1)) := by
  let T := MvPolynomial.aeval (R := K) x
  let A := (MvPolynomial.restrictTotalDegree (Fin (n+1)) K (b+g.totalDegree)).map T.toLinearMap
  let B := span K (complete (l • D) 1)
  have : Module.Finite K B := by
    have := hf (l • D)
    have hf' := finiteExtend K (span k (complete (l • D) 1))
    rw [span_span_of_tower k K] at hf'
    exact hf'
  let L := shift K (s^l) (pow_ne_zero _ hs)
  have hle : A ≤ B.comap L.toLinearMap := by
    rintro _ ⟨p,hp,rfl⟩
    exact evaluateSpan h x hx l p (((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp).trans hl)
  apply (polynomial_bound g hg T hker b).trans
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (L.toLinearMap.comp A.subtype).codRestrict B (fun t => hle t.property))
    (fun _ _ h => Subtype.ext (L.injective (congrArg Subtype.val h)))

end BCHM.NR.Projection
end
