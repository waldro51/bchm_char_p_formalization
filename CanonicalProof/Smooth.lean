module

public import CanonicalProof.Lattice
public import BCHM.Divisors
public import BCHM.Session3.ValCanonical
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

/-! Identification of the stalks of the canonical bundle with the local equations
of the divisor of the rational form corresponding to 1. -/

@[expose] public noncomputable section

open AlgebraicGeometry TopologicalSpace BCHM

universe u

namespace CanonicalProof

attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n : ℕ}

private theorem lattice_generator (hn : topologicalKrullDim X.S = n)
    (e : (⋀[X.F]^n Ω[X.F⁄k]) ≃ₗ[X.F] X.F) (hX : Graphs.Regular X)
    (K : Divisor X)
    (hk : ∀ P, ∃ m : ℤ, K P = (m : ℝ) ∧ IsLeast (frameOrders P (e.symm 1)) (-m))
    (x : X.S) :
    ∃ g : X.F, g ≠ 0 ∧ lattice e x = Submodule.span (X.S.presheaf.stalk x) {g} ∧
      LocalEquation K x g⁻¹ := by
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.F := IsScalarTower.of_algebraMap_eq fun _ =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨_,_,u,hr,hu,_⟩ := hX.snc_zero x
  obtain ⟨s,_,_,hs⟩ := X.parameters x hn u hr hu
  let w (t : Fin n → R) := exteriorPower.ιMulti X.F n
    (fun i => KaehlerDifferential.D k X.F (algebraMap R X.F (t i)))
  have hw : w s ≠ 0 := generator_nonzero s hs (X.topLine n hn)
  have hg : e (w s) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hw
  have hω : e.symm 1 ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr one_ne_zero
  refine ⟨e (w s), hg, ?_, canonicalParameterEquation hX.normal x s hs _ hω hk hg ?_⟩
  · change Submodule.span R (Set.range fun t => e (w t)) = _
    refine le_antisymm (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span ⟨s, rfl⟩))
    rintro _ ⟨t, rfl⟩
    have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
    obtain ⟨c,hc⟩ := generator_integral (K := X.F) (⊥ : Submonoid R) s hs t
    change w t = algebraMap R X.F c • w s at hc
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    change c • e (w s) = e (w t)
    rw [hc, map_smul, Algebra.smul_def, smul_eq_mul]
  · change w s = _
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]

/-- The rational volume form `e.symm 1` defines a Cartier canonical divisor on
a smooth variety. Its local equations invert generators of the lattice. -/
theorem canonicalBridge [Smooth X.toSpec] (hn : topologicalKrullDim X.S = n)
    (e : (⋀[X.F]^n Ω[X.F⁄k]) ≃ₗ[X.F] X.F) :
    ∃ K : Divisor X, IsCanonical K ∧ Cartier K ∧ Klt K 0 ∧
      ∀ x : X.S, ∃ g : X.F, g ≠ 0 ∧
        lattice e x = Submodule.span (X.S.presheaf.stalk x) {g} ∧ LocalEquation K x g⁻¹ := by
  have hX : Graphs.Regular X := isRegularLocalRing_stalk_of_smooth_over_field X.toSpec
  have hω : e.symm 1 ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr one_ne_zero
  obtain ⟨K,hk⟩ := canonicalFromFrame hX.normal hn (e.symm 1) hω
  have hK : IsCanonical K := ⟨n,hn,e.symm 1,hω,hk⟩
  have hgen := lattice_generator hn e hX K hk
  refine ⟨K,hK,?_,hX.klt_zero K hK,hgen⟩
  intro x
  obtain ⟨g,_,_,V,hx,he⟩ := hgen x
  exact ⟨V,g⁻¹,hx,he⟩

end CanonicalProof
end
