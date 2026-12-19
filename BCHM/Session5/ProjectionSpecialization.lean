module

public import BCHM.Session5.ProjectionClear
public import BCHM.Session5.ProjectionSpan
public import BCHM.Session5.ProjectionRoot
import BCHM.Session1.JetLength
import Mathlib.LinearAlgebra.Span.Basic

/-! A relation on the generic member of a pencil that misses one closed
point yields a polynomial with coefficients of bounded degree on the test
curve. Keep the generic and closed-point evaluations together to ensure
that the specialization is nonzero. -/
@[expose] public noncomputable section
open AlgebraicGeometry Module Submodule
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound
variable {k R E : Type u} [Field k] [CommRing R] [Field E] [Algebra k R] [Algebra k E]
  {C : Variety k} {m : ℕ}
attribute [local instance] Variety.scalars

def coeffSpace (β : R →ₐ[k] C.F) (s : C.F) (D : Divisor C) (d : ℕ) : Submodule k R :=
  (span k (complete (d • D) 1)).comap ((LinearMap.mul k C.F (s^d)).comp β.toLinearMap)

theorem inCoeffSpace (hc : IsNormal C.S) (β : R →ₐ[k] C.F) (s : C.F) (D : Divisor C)
    (d : ℕ) (r : R) :
    r ∈ coeffSpace β s D d ↔ s^d * β r ∈ complete (d • D) 1 :=
  ⟨Session1.section_span_mem hc _ _, fun h => subset_span h⟩

theorem evaluatePair (hc : IsNormal C.S) (β : R →ₐ[k] C.F) (s : C.F) (D : Divisor C)
    (hs : s ∈ complete D 1) (φ : R →ₐ[k] E × E)
    {K : Type u} [Field K] [Algebra K E] (w : Fin m → E × E)
    (hw : ∀ j, w j ∈ span K (φ '' (coeffSpace β s D 1 : Set R))) (g : Poly m K) :
    MvPolynomial.aeval w g ∈ span K (φ '' (coeffSpace β s D g.totalDegree : Set R)) := by
  let A := coeffSpace β s D
  let V := fun n => span K (φ '' (A n : Set R))
  have h1 (n) : 1 ∈ V n := by
    apply subset_span
    exact ⟨1, (inCoeffSpace hc β s D n 1).mpr (by rw [map_one,mul_one]; exact power hs n),
      map_one _⟩
  have hmul {a b : ℕ} {x y : E × E} (hx : x ∈ V a) (hy : y ∈ V b) :
      x*y ∈ V (a+b) := by
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      induction hy using span_induction with
      | mem y hy =>
        obtain ⟨y,hy,rfl⟩ := hy
        refine subset_span ⟨x*y,(inCoeffSpace hc β s D _ _).mpr ?_,map_mul _ _ _⟩
        rw [pow_add,map_mul,mul_mul_mul_comm,add_smul]
        exact multiply ((inCoeffSpace hc β s D _ _).mp hx) ((inCoeffSpace hc β s D _ _).mp hy)
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  have hp (j : Fin m) (n : ℕ) : (w j)^n ∈ V n := by
    induction n with
    | zero => rw [pow_zero]; exact h1 _
    | succ n ih => rw [pow_succ]; exact hmul ih (hw j)
  have hp' (e : Fin m →₀ ℕ) (T : Finset (Fin m)) :
      (∏ j ∈ T, (w j)^(e j)) ∈ V (∑ j ∈ T, e j) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact h1 _
    | @insert j T hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj]
      exact hmul (hp _ _) ih
  suffices ∀ b : ℕ, g.totalDegree ≤ b → MvPolynomial.aeval w g ∈ V b from this _ le_rfl
  intro b hb
  have hq : g ∈ MvPolynomial.restrictTotalDegree (Fin m) K b :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hb
  rw [MvPolynomial.restrictTotalDegree,MvPolynomial.restrictSupport_eq_span] at hq
  clear hb
  induction hq using span_induction with
  | mem q hq =>
    obtain ⟨e,he,rfl⟩ := hq
    change e.sum (fun _ i => i) ≤ b at he
    rw [Finsupp.sum_fintype _ _ (by simp)] at he
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [MvPolynomial.aeval_monomial,map_one,one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simpa using hmul (hp' e Finset.univ) (h1 a)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem separatePair (hc : IsNormal C.S) (β : R →ₐ[k] C.F) (s : C.F) (D : Divisor C)
    (hs : s ∈ complete D 1) (α γ : R →ₐ[k] E) (y : E)
    {l : ℕ} (u : Fin l → R) (hu : ∀ j, s * β (u j) ∈ complete D 1)
    (hγ : ∀ j, γ (u j) = 0)
    (w : Fin m → E)
    (hw : ∀ j, w j ∈ span (IntermediateField.adjoin k {y}) (Set.range (α ∘ u)))
    (g : Poly m (IntermediateField.adjoin k {y})) (hg : MvPolynomial.aeval w g = 0)
    (h0 : MvPolynomial.aeval (fun _ => (0 : IntermediateField.adjoin k {y})) g ≠ 0) :
    ∃ p : Polynomial R, (∀ i, s^g.totalDegree * β (p.coeff i) ∈ complete (g.totalDegree • D) 1) ∧
      Polynomial.eval₂ α.toRingHom y p = 0 ∧ Polynomial.eval₂ γ.toRingHom y p ≠ 0 := by
  let K := IntermediateField.adjoin k {y}
  let v : Fin m → E × E := fun i => (w i, 0)
  let S := coeffSpace β s D 1
  let φ := α.prod γ
  have hv (i) : v i ∈ span K (φ '' (S : Set R)) := by
    let L : E →ₗ[K] E × E := LinearMap.inl K E E
    have hle : span K (Set.range (α ∘ u)) ≤ (span K (φ '' (S : Set R))).comap L := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      refine subset_span ⟨u j,(inCoeffSpace hc β s D 1 _).mpr (by simpa using hu j),?_⟩
      exact Prod.ext rfl (hγ j)
    exact hle (hw i)
  let z := MvPolynomial.aeval v g
  have h₁ : z.1 = 0 := by
    change (AlgHom.fst K E E) (MvPolynomial.aeval v g) = 0
    exact (MvPolynomial.comp_aeval_apply v (AlgHom.fst K E E) g).trans hg
  have h₂ : z.2 ≠ 0 := by
    change (AlgHom.snd K E E) (MvPolynomial.aeval v g) ≠ 0
    apply ne_of_eq_of_ne (MvPolynomial.comp_aeval_apply v (AlgHom.snd K E E) g)
    have h : Algebra.ofId K E (MvPolynomial.aeval (fun _ => (0 : K)) g) ≠ 0 :=
      (map_ne_zero_iff (Algebra.ofId K E) (Algebra.ofId K E).injective).mpr h0
    apply ne_of_eq_of_ne _ h
    exact (congrArg (fun v : Fin m → E => MvPolynomial.aeval v g)
      (funext fun j => (map_zero (Algebra.ofId K E)).symm)).trans
        (MvPolynomial.comp_aeval_apply (fun _ => (0 : K)) (Algebra.ofId K E) g).symm
  obtain ⟨p,b,hp,hb,he,hf⟩ := clearCoefficients _ α γ y (evaluatePair hc β s D hs φ v hv g)
  refine ⟨p,fun i => (inCoeffSpace hc β s D _ _).mp (hp i),?_,?_⟩
  · rw [he]
    exact mul_eq_zero_of_right _ h₁
  rw [hf]
  exact mul_ne_zero hb h₂

theorem specializeEquation (hc : IsNormal C.S) (β : R →ₐ[k] C.F) (s : C.F)
    (hs : s ≠ 0) (D : Divisor C) (α γ : R →ₐ[k] E) (y : E) (r : C.F)
    (hv : ∀ a, β a = 0 → γ a = 0)
    (hr : ∀ p : Polynomial R, Polynomial.eval₂ α.toRingHom y p = 0 →
      Polynomial.eval₂ β.toRingHom r p = 0)
    (d : ℕ) (p : Polynomial R)
    (hp : ∀ i, s^d * β (p.coeff i) ∈ complete (d • D) 1)
    (hα : Polynomial.eval₂ α.toRingHom y p = 0)
    (hγ : Polynomial.eval₂ γ.toRingHom y p ≠ 0) :
    ∃ z : C.F, z ≠ 0 ∧ IsSection (d • D) ⊤ 1 z ∧ IsSection (d • D) ⊤ 1 (z*r) := by
  have hn : p.map β.toRingHom ≠ 0 := by
    intro he
    apply hγ
    rw [← Polynomial.eval_map]
    suffices p.map γ.toRingHom = 0 by rw [this,Polynomial.eval_zero]
    ext i
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    apply hv
    have h := congrArg (fun q : Polynomial C.F => q.coeff i) he
    simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at h
    exact h
  apply sectionRoot hc (Polynomial.C (s^d) * p.map β.toRingHom)
    (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hs)) hn)
  · rw [Polynomial.eval_mul,Polynomial.eval_map,hr p hα,mul_zero]
  intro i
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map]
  exact hp i

end BCHM.NR.Projection
end
