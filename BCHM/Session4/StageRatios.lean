module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
open scoped Classical

namespace BCHM.BPF

/-- Positive ratios of integers with bounded numerator attain their maximum. -/
theorem exists_greatest_positive_ratio {ι : Type*} (S : Set ι) (hS : S.Nonempty)
    (r s : ι → ℤ) (N : ℤ) (hr : ∀ i ∈ S, 0 < r i ∧ r i ≤ N) (hs : ∀ i ∈ S, 0 < s i) :
    ∃ i ∈ S, ∀ j ∈ S, (r j : ℚ) / s j ≤ (r i : ℚ) / s i := by
  obtain ⟨i₀, hi₀⟩ := hS
  let q (i : ι) : ℚ := (r i : ℚ) / s i
  have hq₀ : 0 < q i₀ := div_pos (Int.cast_pos.mpr (hr i₀ hi₀).1) (Int.cast_pos.mpr (hs i₀ hi₀))
  let M : ℤ := ⌈(N : ℚ) / q i₀⌉
  let T : Set ℚ := {a | ∃ i ∈ S, q i₀ ≤ q i ∧ a = q i}
  have hT : T.Finite :=
    (((Set.finite_Icc (1 : ℤ) N).prod (Set.finite_Icc (1 : ℤ) M)).image
      (fun v : ℤ × ℤ => (v.1 : ℚ) / v.2)).subset (by
      rintro a ⟨i, hi, hqi, rfl⟩
      have hsi : (0 : ℚ) < s i := Int.cast_pos.mpr (hs i hi)
      have hra : (r i : ℚ) ≤ N := Int.cast_le.mpr (hr i hi).2
      have hb : (s i : ℚ) ≤ (N : ℚ) / q i₀ :=
        (le_div_iff₀ hq₀).mpr (by
          have h := (le_div_iff₀ hsi).mp hqi
          linarith)
      have hb' : s i ≤ M := by simpa [M] using Int.ceil_mono hb
      exact ⟨⟨r i, s i⟩, ⟨⟨by have := (hr i hi).1; omega, (hr i hi).2⟩,
        ⟨by have := hs i hi; omega, hb'⟩⟩, rfl⟩)
  have hmem : q i₀ ∈ hT.toFinset := hT.mem_toFinset.mpr ⟨i₀, hi₀, le_rfl, rfl⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image hT.toFinset id ⟨q i₀, hmem⟩
  obtain ⟨i, hi, hqi, rfl⟩ := hT.mem_toFinset.mp ha
  refine ⟨i, hi, fun j hj => ?_⟩
  by_cases hqj : q i₀ ≤ q j
  · exact hmax _ (hT.mem_toFinset.mpr ⟨j, hj, hqj, rfl⟩)
  · exact (not_le.mp hqj).le.trans hqi

end BCHM.BPF
end
