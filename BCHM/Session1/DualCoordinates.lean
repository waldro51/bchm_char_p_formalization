module

public import BCHM.Session1.DualRegular
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Basic

/-! The constant extension of a regular lattice. A constant-coordinate
functional on the generic tensor product sends integral elements back
into the original local ring. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality

open scoped nonZeroDivisors
variable {k C F : Type u} [Field k] [Field C] [Field F] [Algebra k C] [Algebra k F]
variable {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra R F]
    [IsFractionRing R F] [IsScalarTower k R F]


theorem regular_coordinates [IsRegularRing (R ⊗[k] C)]
    (l : F ⊗[k] C →ₗ[F] F) (hl : ∀ c : C, l (1 ⊗ₜ[k] c) ∈ (algebraMap k F).range)
    {x : F ⊗[k] C} (hx : IsIntegral R x) : l x ∈ (algebraMap R F).range := by
  let f : R ⊗[k] C →ₐ[k] F ⊗[k] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R F) (AlgHom.id k C)
  letI := f.toRingHom.toAlgebra
  have he (r : R) (c : C) :
      algebraMap (R ⊗[k] C) (F ⊗[k] C) (r ⊗ₜ[k] c) = algebraMap R F r ⊗ₜ[k] c := by
    change f _ = _
    unfold f
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have : IsScalarTower R (R ⊗[k] C) (F ⊗[k] C) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change algebraMap R F r ⊗ₜ[k] (1:C) = algebraMap (R ⊗[k] C) (F ⊗[k] C) (r ⊗ₜ[k] 1)
    exact (he r 1).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[k] C) R⁰) (F ⊗[k] C) := by
    apply IsLocalization.tensorProduct_tensorProduct k C R⁰ F
    ext c
    exact (he 1 c).trans (by rw [map_one]; rfl)
  have hm : Algebra.algebraMapSubmonoid (R ⊗[k] C) R⁰ ≤ (R ⊗[k] C)⁰ := by
    rintro _ ⟨r,hr,rfl⟩
    have hv (y : R ⊗[k] C) : algebraMap R (R ⊗[k] C) r * y = 0 → y = 0 := by
      rw [← Algebra.smul_def]
      exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hr)).mp
    exact mem_nonZeroDivisors_iff.mpr ⟨hv,fun y => by rw [mul_comm]; exact hv y⟩
  obtain ⟨z,rfl⟩ := regular_localization _ hm (show IsIntegral (R ⊗[k] C) x from hx.tower_top)
  clear hx
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add]; exact add_mem hu hv
  | tmul r c =>
    rw [he,show algebraMap R F r ⊗ₜ[k] c =
      algebraMap R F r • ((1:F) ⊗ₜ[k] c) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
      map_smul,smul_eq_mul]
    obtain ⟨a,ha⟩ := hl c
    rw [← ha,IsScalarTower.algebraMap_apply k R F]
    exact ⟨r*algebraMap k R a,map_mul _ _ _⟩


end BCHM.Session1.Duality
end
