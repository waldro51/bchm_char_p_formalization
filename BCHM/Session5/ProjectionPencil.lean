module

public import BCHM.Session5.ProjectionParameter
public import BCHM.Session5.ProjectionGrowth
public import BCHM.Session5.ProjectionSpecialization
import BCHM.Session3.Frames

/-! The projection of a generic pencil member supplies two sections of
bounded degree on the curve. The specialization at the chosen point
ensures that the relation used to produce them is nonzero. -/
@[expose] public noncomputable section
open AlgebraicGeometry Filter Submodule
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound NV.Increment
attribute [local instance] Variety.scalars
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {T C : Variety k} {n m : ℕ} {D J : Divisor T} {B : Divisor C}

theorem pencil [Infinite k] (ht : IsNormal T.S) (hc : IsNormal C.S)
    (hf : ∀ A : Divisor T, Module.Finite k (span k (complete A 1)))
    (I : IntersectionForm T (n+1)) (hd : RCartier D) (hj : RCartier J)
    (h₀ : Normalized I D) (h₁ : ∀ᶠ M : ℕ in atTop, Normalized I (M • D + J))
    (α : R →ₐ[k] T.F) (β : R →ₐ[k] C.F) (φ : R →ₐ[k] k)
    (hα : ∀ z : T.F, ∃ a b, α a / α b = z)
    (hv : ∀ a, β a = 0 → φ a = 0)
    (u : Fin m → R) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (hφ : ∀ i, φ (u i) = 0)
    (s : T.F) (hs : s ≠ 0) (hs' : s ∈ complete D 1)
    (hxs : ∀ i, s * α (u i) ∈ complete D 1)
    (t : C.F) (ht' : t ≠ 0) (ht'' : t ∈ complete B 1)
    (hxt : ∀ i, t * β (u i) ∈ complete B 1)
    (y : T.F) (hy : Transcendental k y) (h1 : (1 : T.F) ∈ complete J 1)
    (hy' : y ∈ complete J 1) (a b : R) (he : α a = y * α b) (hb : φ b ≠ 0)
    (r : C.F) (hr : ∀ p : Polynomial R, Polynomial.eval₂ α.toRingHom y p = 0 →
      Polynomial.eval₂ β.toRingHom r p = 0) :
    ∃ d : ℕ, (d : ℝ) ≤ q I J D ∧
      ∃ z : C.F, z ≠ 0 ∧ IsSection (d • B) ⊤ 1 z ∧ IsSection (d • B) ⊤ 1 (z*r) := by
  let K := IntermediateField.adjoin k {y}
  let yK : K := ⟨y,IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  have hyK : Transcendental k yK := by
    apply transcendental_iff.mpr
    intro p hp
    apply transcendental_iff.mp hy p
    exact (Polynomial.aeval_algHom_apply K.val yK p).trans (by rw [hp,map_zero])
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (α ∘ u))) T.F := by
    constructor
    intro z
    obtain ⟨b,c,rfl⟩ := hα z
    have hmem (x : R) : α x ∈ Algebra.adjoin K (Set.range (α ∘ u)) := by
      have hx : x ∈ Algebra.adjoin k (Set.range u) := by rw [hu]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        exact Algebra.subset_adjoin (Set.mem_range_self j)
      | algebraMap c =>
        rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k K T.F]
        exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ h g => rw [map_add]; exact Subalgebra.add_mem _ h g
      | mul _ _ _ _ h g => rw [map_mul]; exact Subalgebra.mul_mem _ h g
    exact fractionAlgebraic _ _ _ (hmem b) (hmem c)
  have hdim : Algebra.trdeg k T.F = ↑(n+1 : ℕ) := by
    have := T.genericDimension.1
    have h : Cardinal.toNat (Algebra.trdeg k T.F) = n+1 := by
      exact_mod_cast T.genericDimension.2.symm.trans I.dimension
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k T.F),h]
  obtain ⟨p,hp,hp'⟩ := chartEquation u hu α φ hφ y hy a b he hb
  have : Infinite K := Infinite.of_injective (algebraMap k K) (RingHom.injective _)
  obtain ⟨w,hw,hind,hdep,ho⟩ := project (parameterDegree y hy hdim) _ ha p hp hp'
  obtain ⟨g,hg,hker⟩ := one_relation w hind hdep
  have hw' (j) : s * w j ∈ span K (complete D 1) := by
    suffices ∀ x ∈ span K (Set.range (α ∘ u)), s * x ∈ span K (complete D 1) from
      this _ (hw j)
    intro x h
    induction h using span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact subset_span (hxs i)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h g => rw [mul_add]; exact add_mem h g
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  refine ⟨g.totalDegree,mixedEquation ht hf I hd hj h₀ h₁ yK hyK h1 hy' hs hs' w hw' g hg hker,?_⟩
  let γ := (Algebra.ofId k T.F).comp φ
  have hγ (i) : γ (u i) = 0 := by simp [γ,hφ]
  have hg' : MvPolynomial.aeval w g = 0 := by
    change g ∈ RingHom.ker (MvPolynomial.aeval (R := K) w).toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨P,hP,hP',hP''⟩ := separatePair hc β t B ht'' α γ y u hxt hγ w hw g hg' (ho g hker)
  exact specializeEquation hc β t ht' B α γ y r (fun x hx => by simp [γ,hv x hx])
    hr _ P hP hP' hP''

end BCHM.NR.Projection
end
