module

public import BCHM.Session3.Frames

/-! Determinants of differentials over a function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] {n : ℕ}

/-- A nonzero determinant exists whenever the differentials in the
given family span and the exterior power is a line. -/
theorem exists_nonzero_wedge {ι : Type u} (t : ι → K)
    (hs : Submodule.span K (Set.range fun x => KaehlerDifferential.D k K (t x)) = ⊤)
    (h : Module.finrank K (⋀[K]^n (KaehlerDifferential k K)) = 1) :
    ∃ s : Fin n → ι,
      exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (t (s i))) ≠ 0 := by
  by_contra! hz
  have ht : (⊤ : Submodule K (⋀[K]^n (KaehlerDifferential k K))) ≤ ⊥ := by
    rw [← exteriorPower.ιMulti_span_of_span K n _ hs, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    choose s hs using fun i => (show Set.range a ⊆ _ from ha) (Set.mem_range_self i)
    change exteriorPower.ιMulti K n a = 0
    rw [← funext hs]
    exact hz s
  have : Subsingleton (⋀[K]^n (KaehlerDifferential k K)) :=
    ⟨fun x y => sub_eq_zero.mp (ht (show x - y ∈ ⊤ from trivial))⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  contradiction

/-- Exterior push of differentials along an isomorphism of fields over the base. -/
theorem exterior_transport (e : K ≃ₐ[k] L) (n : ℕ) :
    ∃ g : (⋀[K]^n (KaehlerDifferential k K)) → (⋀[L]^n (KaehlerDifferential k L)),
      (∀ (x : K) v, g (x • v) = e x • g v) ∧
      (∀ t : Fin n → K,
        g (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (t i)) =
          exteriorPower.ιMulti L n fun i => KaehlerDifferential.D k L (e (t i))) := by
  let : Algebra K L := e.toAlgHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let : Module K (⋀[L]^n (KaehlerDifferential k L)) := Module.compHom (⋀[L]^n (KaehlerDifferential k L)) (algebraMap K L)
  let w' := exteriorPower.ιMulti L n (M := KaehlerDifferential k L)
  let w : KaehlerDifferential k L [⋀^Fin n]→ₗ[K] (⋀[L]^n (KaehlerDifferential k L)) :=
    { toFun := w'
      map_update_add' := w'.toMultilinearMap.map_update_add
      map_update_smul' := fun m i c x => by
        rw [← IsScalarTower.algebraMap_smul L c x]
        exact w'.map_update_smul m i (algebraMap K L c) x
      map_eq_zero_of_eq' := w'.map_eq_zero_of_eq' }
  let a := w.compLinearMap (KaehlerDifferential.map k k K L)
  refine ⟨exteriorPower.alternatingMapLinearEquiv a, fun x v => ?_, fun t => ?_⟩
  · exact map_smul _ x v
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [a, AlternatingMap.compLinearMap_apply, KaehlerDifferential.map_D]
    rfl

end BCHM
end
