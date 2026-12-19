module

public import BCHM.Session5.Origin
public import BCHM.Session5.ProjectionDegree
public import BCHM.Session5.ProjectedSections
import BCHM.Session3.Frames

/-! A projected equation separates the chosen closed point from the
generic point of the divisor. Its degree is bounded on the normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {X W : Variety k} {m n : ℕ}
attribute [local instance] Variety.scalars

private theorem chartDegree (I : IntersectionForm W n) (y : Fin m → W.F)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) W.F) :
    Algebra.trdeg k W.F = n := by
  obtain ⟨B,hB,h⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range y)
  letI := ((Set.finite_range y).subset hB).fintype
  have hd : Cardinal.toNat (Algebra.trdeg k W.F) = n := by
    exact_mod_cast W.genericDimension.2.symm.trans I.dimension
  rw [← h.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toNat_natCast] at hd
  rw [← h.cardinalMk_eq_trdeg,Cardinal.mk_fintype,hd]

theorem coordinates [Infinite k] (I : IntersectionForm W n) (φ : R →ₐ[k] k) (ρ : R →ₐ[k] W.F)
    (hf : ∀ w : W.F, ∃ a b, ρ a / ρ b = w) (hu : ∃ a, φ a ≠ 0 ∧ ρ a = 0)
    (z : Fin m → R) (hz : Algebra.adjoin k (Set.range z) = ⊤) (ho : 1 ∈ Set.range z) :
    ∃ (w : Fin (n+1) → R) (g : Poly (n+1) k), (∀ i, w i ∈ Submodule.span k (Set.range z)) ∧
      g ≠ 0 ∧ RingHom.ker (aeval (ρ ∘ w)).toRingHom = Ideal.span {g} ∧
      φ (aeval w g) ≠ 0 ∧ ρ (aeval w g) = 0 := by
  let u : Fin m → R := fun i => z i - algebraMap k R (φ (z i))
  have hu' : Algebra.adjoin k (Set.range u) = ⊤ := by
    apply top_unique
    nth_rw 1 [← hz]
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact sub_add_cancel (z i) (algebraMap k R (φ (z i))) ▸
      (Algebra.adjoin k (Set.range u)).add_mem (Algebra.subset_adjoin (Set.mem_range_self i))
        ((Algebra.adjoin k (Set.range u)).algebraMap_mem (φ (z i)))
  obtain ⟨a,hφ,hρ⟩ := hu
  have hq : a ∈ Algebra.adjoin k (Set.range u) := by rw [hu']; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hq
  obtain ⟨q,rfl⟩ := hq
  change φ (aeval u q) ≠ 0 at hφ
  change ρ (aeval u q) = 0 at hρ
  have h0 (i) : φ (u i) = 0 := by simp [u]
  rw [comp_aeval_apply,funext h0] at hφ
  rw [comp_aeval_apply] at hρ
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (ρ ∘ u))) W.F := by
    constructor
    intro w
    obtain ⟨b,c,rfl⟩ := hf w
    have hmem (t : R) : ρ t ∈ Algebra.adjoin k (Set.range (ρ ∘ u)) := by
      rw [Set.range_comp,← AlgHom.map_adjoin,hu']
      exact ⟨t,trivial,rfl⟩
    exact fractionAlgebraic _ _ _ (hmem b) (hmem c)
  obtain ⟨v,hv,ht,hd,he⟩ := project (chartDegree I _ ha) _ ha q hρ hφ
  have hl (i) : v i ∈ (Submodule.span k (Set.range u)).map ρ.toLinearMap := by
    rw [Submodule.map_span,← Set.range_comp]
    exact hv i
  choose w hw hw' using hl
  have hwv : ρ ∘ w = v := funext hw'
  obtain ⟨g,hg,hker⟩ := one_relation v ht hd
  refine ⟨w,g,?_,hg,by rw [hwv]; exact hker,?_,?_⟩
  · have hle : Submodule.span k (Set.range u) ≤ Submodule.span k (Set.range z) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hc := Submodule.smul_mem (Submodule.span k (Set.range z)) (φ (z i))
        (Submodule.subset_span ho)
      rw [Algebra.smul_def,mul_one] at hc
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i)) hc
    exact fun i => hle (hw i)
  · have hle : Submodule.span k (Set.range u) ≤ LinearMap.ker φ.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h0 i
    rw [comp_aeval_apply,show (fun i => φ (w i)) = fun _ => 0 from funext fun i => hle (hw i)]
    exact he g hker
  · rw [comp_aeval_apply]
    change g ∈ RingHom.ker (aeval (R := k) (ρ ∘ w)).toRingHom
    rw [hwv,hker]
    exact Ideal.subset_span (Set.mem_singleton _)

theorem separate [Infinite k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (I : IntersectionForm W n) (φ : R →ₐ[k] k) (ρ : R →ₐ[k] W.F)
    (hf : ∀ w : W.F, ∃ a b, ρ a / ρ b = w) (hu : ∃ a, φ a ≠ 0 ∧ ρ a = 0)
    (z : Fin m → R) (hz : Algebra.adjoin k (Set.range z) = ⊤) (ho : 1 ∈ Set.range z)
    (α : R →ₐ[k] X.F) (D : Divisor X) (s : X.F) (hs : s ≠ 0) (hs' : IsSection D ⊤ 1 s)
    (hz' : ∀ i, IsSection D ⊤ 1 (s * α (z i))) (B : Divisor W) (hc : Cartier B)
    (ha : AbsAmple B) (t : W.F) (ht : t ≠ 0) (ht' : IsSection B ⊤ 1 t)
    (hz'' : ∀ i, IsSection B ⊤ 1 (t * ρ (z i))) (d : ℕ)
    (hd : I.value (fun _ => B) = d) (hd' : 0 < I.value (fun _ => B)) :
    ∃ r : R, φ r ≠ 0 ∧ ρ r = 0 ∧ IsSection (d • D) ⊤ 1 (s^d * α r) := by
  obtain ⟨w,g,h,hg,hker,hφ,hρ⟩ := coordinates I φ ρ hf hu z hz ho
  have hl {T : Variety k} (β : R →ₐ[k] T.F) (i) :
      β (w i) ∈ Submodule.span k (Set.range (β ∘ z)) := by
    change β (w i) ∈ Submodule.span k (Set.range (β.toLinearMap ∘ z))
    rw [Set.range_comp,← Submodule.map_span]
    exact ⟨w i,h i,rfl⟩
  have hle := degreeBound hw I hc ha hd' ht ht' (ρ ∘ w)
    (fun i => linearSection hw (ρ ∘ z) t hz'' (hl ρ i)) g hg hker
  rw [hd] at hle
  refine ⟨aeval w g,hφ,hρ,?_⟩
  rw [comp_aeval_apply]
  exact evaluate hx hs hs' (α ∘ w) (fun i => linearSection hx (α ∘ z) s hz' (hl α i)) d g
    (by exact_mod_cast hle)

end BCHM.NR.Projection
end
