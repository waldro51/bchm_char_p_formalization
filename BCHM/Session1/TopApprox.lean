module

public import BCHM.Session1.TopWeights
public import BCHM.Session1.TopContinuity
public import BCHM.Session1.DegreeDiagonal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous approximation of ample divisors in the intersection form. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {D H : Divisor X}

open Session5
variable {I : (Fin n → Divisor X) → ℝ}

def Approximates (S : Finset ℝ) (φ : ℕ → ℝ →ₗ[ℚ] ℚ) (d : ℕ → ℕ) :=
  ∀ x ∈ S, (∀ m, 0 < φ m x ∧ (∃ z : ℤ, φ m x = z) ∧ (φ m x : ℝ) / d m < x) ∧
      Tendsto (fun m => (φ m x : ℝ) / d m) atTop (𝓝 x)

lemma approximation (hi : Degree.LinearSlots I) (ha : Ample π D) :
    ∃ S : Finset ℝ, (∀ x ∈ S, 0 < x) ∧
    ∀ (φ : ℕ → ℝ →ₗ[ℚ] ℚ) (d : ℕ → ℕ), (∀ m, 0 < d m) → Approximates S φ d →
      (∀ m, IntegralAmple π (mapped (φ m) D) ∧ Ample π (d m • D - mapped (φ m) D)) ∧
      ∀ H : Divisor X, RCartier H →
        Tendsto (fun m => I (fun _ => mapped (φ m) D + d m • H) / (d m : ℝ)^n)
          atTop (𝓝 (I (fun _ => D + H))) := by
  obtain ⟨r,c,B,hb,rfl⟩ := ha
  refine ⟨Finset.univ.image c,?_,fun φ d hd hs => ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hb i).1
  have h (i) := hs _ (Finset.mem_image_of_mem c (Finset.mem_univ i))
  choose z hz hz' using fun m i =>
    positiveIndex (φ m) ((h i).1 m).1 ((h i).1 m).2.1
  have hm (m) : mapped (φ m) (∑ i, c i • B i) = ∑ i, z m i • B i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mappedCartier (φ m) (hb i).2.1 (show φ m (c i) = ((z m i : ℤ) : ℚ) by
      simpa using hz' m i), natCast_zsmul]
  have hc (m i) : ((φ m (c i) : ℚ) : ℝ) = (z m i : ℝ) := by simp [hz']
  constructor
  · intro m
    rw [hm]
    have hh := sumAmpleCartier Finset.univ _ (fun i =>
      natAmpleCartier (hb i).2 (hz m i)) Finset.univ_nonempty
    refine ⟨⟨hh.1,ampleOfCartier hh⟩,r,fun i => (d m : ℝ)*c i-z m i,B,fun i => ⟨?_,(hb i).2⟩,?_⟩
    · have e := ((h i).1 m).2.2
      rw [hc,div_lt_iff₀ (by exact_mod_cast hd m),mul_comm] at e
      exact sub_pos.mpr e
    · simp only [Finset.smul_sum,← Finset.sum_sub_distrib,
        ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,sub_smul]
  intro H hh
  let a := fun m i => (φ m (c i) : ℝ) / d m
  have hb' (i) := realCartier (hb i).2.1
  have ht := sum_tendsto hi hh B hb' c a (fun i => (h i).2)
  rw [add_comm (∑ i, c i • B i)]
  refine ht.congr fun m => ?_
  rw [hm,div_eq_inv_mul,← inv_pow,← hi.smul _ (fun _ => realAdd
    (realSum _ _ fun i => by
      rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul (hb' i) _)
    (by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hh _))]
  have hd' := (Nat.cast_ne_zero.mpr (hd m).ne' : (d m : ℝ) ≠ 0)
  simp only [smul_add,Finset.smul_sum,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ hd',one_smul,a,hc,div_eq_inv_mul]
  rw [add_comm H]

end BCHM.Session1.Top
end
