module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

/-! Finite systems of strict sign conditions and rational linear equalities. -/

@[expose] public noncomputable section
open scoped Classical
namespace BCHM

/-- A rational linear functional on the reals can preserve strict positivity on
any prescribed finite list. Choose its values on a basis close to the inclusion. -/
theorem positiveFunctional (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, 0 < φ x := by
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let U (x : ℝ) := {p : ι → ℝ | 0 < b.constr ℚ p x}
  have hU (x : ℝ) : IsOpen (U x) := by
    apply isOpen_lt continuous_const
    simp only [Module.Basis.constr_apply, Finsupp.sum, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hid : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_eq ℚ fun _ => rfl
  have hne : (⋂ x ∈ S, U x).Nonempty := by
    refine ⟨fun i => b i, Set.mem_iInter₂.mpr fun x hx => ?_⟩
    change 0 < b.constr ℚ (fun i => b i) x
    rw [hid]
    exact hS x hx
  have hd : DenseRange (Pi.map (fun _ : ι => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hd.exists_mem_open (isOpen_biInter_finset fun x _ => hU x) hne
  refine ⟨b.constr ℚ q, fun x hx => ?_⟩
  have h : 0 < b.constr ℚ (fun i => (q i : ℝ)) x := Set.mem_iInter₂.mp hq x hx
  have he : ((b.constr ℚ q x : ℚ) : ℝ) = b.constr ℚ (fun i => (q i : ℝ)) x := by
    simp [Module.Basis.constr_apply, Finsupp.sum, ← Rat.cast_smul_eq_qsmul ℝ]
  rw [← he] at h
  exact_mod_cast h

/-- Clearing the finitely many denominators by a positive square keeps all
the strict inequalities, without having to choose a sign for a denominator. -/
theorem integerFunctional {r : ℕ} (c : Fin r → ℝ) (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ), (∀ x ∈ S, 0 < φ x) ∧ ∀ i, φ (c i) = n i := by
  obtain ⟨φ, hφ⟩ := positiveFunctional S hS
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => φ (c i))
  have hn : ∀ i, ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * φ (c i) := by
    intro i
    obtain ⟨z, hz⟩ := hd i
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose n hn using hn
  have hd0 : d.val ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hp : 0 < (d.val : ℚ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hd0)
  refine ⟨(d.val : ℚ)^2 • φ, fun i => d.val * n i, fun x hx => mul_pos hp (hφ x hx), ?_⟩
  intro i
  simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, hn, sq, mul_assoc]

end BCHM
end
