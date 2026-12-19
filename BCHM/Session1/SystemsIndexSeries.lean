module

public import BCHM.Session1.SystemsIndexVolume
import BCHM.Session1.HilbertLower
import BCHM.Session1.BoundedMoving
import BCHM.Session1.BoundedLoss
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.Linear
import BCHM.Session1.JetLength
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.GCongr
/-! A basis of a birational linear system has the same field of ratios. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.Index
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X}
    {s : Set X.F} {n r d : ℕ}

theorem tuple_generates (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = d) (hd' : 0 < d)
    (hg : BirationalSeries X (complete D 1))
    (hf : Module.Finite k (Submodule.span k (complete D 1))) :
    ∃ t : Fin (hZero D) → X.F, 0 < hZero D ∧ (∀ i, t i ≠ 0) ∧
      Set.range t ⊆ complete D 1 ∧ BirationalSeries X (Set.range t) := by
  let V := Submodule.span k (complete D 1)
  let b := Module.finBasis k V
  let t : Fin (hZero D) → X.F := fun i => (b i).val
  have hh : ∃ z ∈ complete D 1, z ≠ 0 := by
    by_contra h
    have hr : ratios (complete D 1) = ∅ := Set.eq_empty_of_forall_notMem (by
      rintro _ ⟨_,_,z,hz,hz',_⟩;exact h ⟨z,hz,hz'⟩)
    unfold BirationalSeries at hg
    rw [hr,IntermediateField.adjoin_empty] at hg
    have halt : Algebra.IsAlgebraic k X.F := by
      constructor
      intro z
      obtain ⟨c,hc⟩ := (show z ∈ (⊥ : IntermediateField k X.F) by rw [hg];trivial)
      rw [← hc]
      exact isAlgebraic_algebraMap _
    have he : Algebra.trdeg k X.F = 0 := trdeg_eq_zero
    rw [dimension_trdeg hd] at he
    exact hd'.ne' (by exact_mod_cast he)
  obtain ⟨z,hz,hz'⟩ := hh
  have hn : 0 < hZero D := (Module.finrank_pos_iff (M := V) (R := k)).mpr
    ⟨⟨⟨z,Submodule.subset_span hz⟩,0,fun e => hz' (congrArg Subtype.val e)⟩⟩
  have ht (i) : t i ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
  refine ⟨t,hn,ht,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact section_span_mem hx D _ (b i).property
  let i : Fin (hZero D) := ⟨0,hn⟩
  let L := IntermediateField.adjoin k (ratios (Set.range t))
  have hspan : Submodule.span k (Set.range t) = V := by
    change Submodule.span k (Set.range (V.subtype ∘ b)) = V
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  have hmem (z) (hz : z ∈ V) : z / t i ∈ L := by
    rw [← hspan] at hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact IntermediateField.subset_adjoin k _ ⟨_,hy,_,Set.mem_range_self i,ht i,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_div];exact add_mem hx hy
    | smul c x _ hx => rw [Algebra.smul_def,mul_div_assoc]; exact mul_mem (L.algebraMap_mem c) hx
  apply top_unique
  rw [← show IntermediateField.adjoin k (ratios (complete D 1)) = ⊤ from hg]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x,hx,y,hy,_,rfl⟩
  have h := div_mem (hmem x (Submodule.subset_span hx)) (hmem y (Submodule.subset_span hy))
  rwa [div_div_div_cancel_right₀ (ht i)] at h

theorem span_power_map (e : X.F ≃ₐ[k] Y.F) (U : Set X.F) (m : ℕ) :
    (Submodule.span k U ^ m : Submodule k X.F).map e.toLinearEquiv.toLinearMap =
      Submodule.span k (e '' U) ^ m := by
  rw [Submodule.span_pow,Submodule.span_pow,Submodule.map_span]
  change Submodule.span k (e '' U^m) = _
  rw [Set.image_pow]

theorem moving_le (e : X.F ≃ₐ[k] Y.F) (t : Fin n → X.F) (h : Set.range t ⊆ complete (r • D) 1)
    (hf : ∀ m, 0 < m → Module.Finite k (Submodule.span k (complete ((m*r) • D) 1)))
    (hr : 0 < r) {w v : ℝ} (hw : MovingDegree Y (Set.range (e ∘ t)) d w) (hv : Volume D d v) :
    w ≤ (r : ℝ)^d*v := by
  have he (m : ℕ) (hm : 0 < m) :
      Module.finrank k (Submodule.span k (products (Set.range (e ∘ t)) m)) ≤ hZero ((m*r) • D) := by
    rw [Set.range_comp,Loss.products_pow,← Submodule.span_pow,← span_power_map,
      LinearEquiv.finrank_map_eq,Submodule.span_pow]
    have hle : Submodule.span k ((Set.range t)^m) ≤ Submodule.span k (complete ((m*r) • D) 1) :=
      Submodule.span_mono (by rw [mul_smul];exact Loss.sections_pow h _)
    have := hf m hm
    change _ ≤ Module.finrank k (Submodule.span k (complete ((m*r) • D) 1))
    exact Submodule.finrank_mono hle
  apply le_of_tendsto_of_tendsto hw (growth_scaled hv hr)
  filter_upwards [eventually_gt_atTop 0] with m hm
  gcongr
  exact he m hm

theorem embedding_top (hx : IsNormal X.S) (I : IntersectionForm X d)
    (hp : IsHProjective X.toSpec) {t : Fin n → X.F} {C : ℕ} (h : EmbeddedDegree D t C) :
    I.value (fun _ => D) ≤ C := by
  obtain ⟨he,j,v,hj,hv,hle⟩ := h
  have hd : j = d := by exact_mod_cast hj.symm.trans I.dimension
  subst j
  suffices I.value (fun _ => D) = v from this.le.trans hle
  refine tendsto_nhds_unique (I.normalized D he.1 (GrowthBound.ample hp he)) ?_
  apply Tendsto.congr' _ hv
  filter_upwards [Moving.eventually_products hx he] with m hm
  have he' : Submodule.span k (products (Set.range t) m) =
      Submodule.span k (complete (m • D) 1) := by
    rw [Loss.products_pow]
    apply le_antisymm (Submodule.span_mono (Loss.sections_pow (by
      rintro _ ⟨i,rfl⟩;exact (he.2.1 i).2) _))
    rw [GrowthBound.nsmul_complete]
    exact Submodule.span_le.mpr hm
  rw [he']
  rfl
end BCHM.Bounded.Index
end
