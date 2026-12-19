module

public import BCHM.Session1.BoundedHilbert
import BCHM.Session1.JetLength
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounding the degree of an equation by the Hilbert growth of a
restricted linear system. The system need not give an embedding. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter Module Submodule
open scoped Classical Topology
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n r : ℕ} {D : Divisor X}
attribute [local instance] Variety.scalars

theorem evaluate (hx : IsNormal X.S) {s : X.F} (hs : s ≠ 0) (h : s ∈ complete D 1)
    (x : Fin r → X.F) (hx' : ∀ j, s * x j ∈ complete D 1)
    (m : ℕ) (q : Poly r k) (hq : q.totalDegree ≤ m) :
    s^m * MvPolynomial.aeval x q ∈ complete (m • D) 1 := by
  have hprod (e : Fin r →₀ ℕ) (T : Finset (Fin r)) :
      s^(∑ j ∈ T, e j) * (∏ j ∈ T, (x j)^(e j)) ∈ complete ((∑ j ∈ T, e j) • D) 1 := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,Finset.sum_empty,zero_smul,pow_zero,mul_one]
               exact Or.inr fun P _ => by simp [ord]
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,add_smul,pow_add,
        mul_mul_mul_comm,← mul_pow]
      exact multiply (power (hx' j) _) ih
  have hq' : q ∈ MvPolynomial.restrictTotalDegree (Fin r) k m :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq
  rw [MvPolynomial.restrictTotalDegree,MvPolynomial.restrictSupport_eq_span] at hq'
  clear hq
  apply Session1.section_span_mem hx
  induction hq' using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨e,he,rfl⟩ := hq
    have he' : (∑ j, e j) ≤ m := by
      change e.sum (fun _ i => i) ≤ m at he
      rwa [Finsupp.sum_fintype _ _ (by simp)] at he
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he'
    rw [MvPolynomial.aeval_monomial,map_one,one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),ha,add_comm _ a,
      pow_add,mul_assoc,add_smul]
    exact subset_span (multiply (power h a) (hprod e _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem degreeBound (hx : IsNormal X.S) (I : IntersectionForm X n)
    (hc : Cartier D) (ha : AbsAmple D) (hp : 0 < I.value (fun _ => D))
    {s : X.F} (hs : s ≠ 0) (h : s ∈ complete D 1)
    (x : Fin (n+1) → X.F) (hx' : ∀ j, s * x j ∈ complete D 1)
    (g : Poly (n+1) k) (hg : g ≠ 0)
    (hker : RingHom.ker (MvPolynomial.aeval x).toRingHom = Ideal.span {g}) :
    (g.totalDegree : ℝ) ≤ I.value (fun _ => D) := by
  let e := g.totalDegree
  have hlim := (I.normalized D hc ha).comp (tendsto_add_atTop_nat e)
  have hleft : Tendsto (fun m : ℕ => (e : ℝ) * ((m : ℝ)/(m+e))^n) atTop (𝓝 (e : ℝ)) := by
    simpa using ((tendsto_natCast_div_add_atTop (e : ℝ)).pow n).const_mul (e : ℝ)
  apply le_of_tendsto_of_tendsto hleft hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hp)] with m hm
  let V := MvPolynomial.restrictTotalDegree (Fin (n+1)) k (m+e)
  let T := MvPolynomial.aeval (R := k) x
  let A := V.map T.toLinearMap
  let B := span k (complete ((m+e) • D) 1)
  have hpos : 0 < hZero ((m+e) • D) := by
    by_contra! hz
    change 0 < (n.factorial : ℝ) * hZero ((m+e) • D) / ((m+e : ℕ) : ℝ)^n at hm
    simp [Nat.eq_zero_of_le_zero hz] at hm
  have : Module.Finite k B := Module.finite_of_finrank_pos hpos
  let L := shift k (s^(m+e)) (pow_ne_zero _ hs)
  have hl : A ≤ B.comap L.toLinearMap := by
    rintro _ ⟨p,hp,rfl⟩
    exact subset_span (evaluate hx hs h x hx' _ p
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp))
  have hd : finrank k A ≤ finrank k B := LinearMap.finrank_le_finrank_of_injective
    (f := (L.toLinearMap.comp A.subtype).codRestrict B (fun t => hl t.property))
    (fun _ _ h => Subtype.ext (L.injective (congrArg Subtype.val h)))
  have hb : (e : ℝ) * Fintype.card (Sym (Fin (n+1)) m) ≤ hZero ((m+e) • D) := by
    exact_mod_cast (polynomial_bound g hg T hker m).trans hd
  change (e : ℝ) * ((m : ℝ)/(m+e))^n ≤
    (n.factorial : ℝ) * hZero ((m+e) • D) / ((m+e : ℕ) : ℝ)^n
  rw [div_pow,← mul_div_assoc,Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (size n m) (Nat.cast_nonneg e)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end BCHM.NR.Projection
end
