module

public import BCHM.Session5.AmpleSums
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous rational approximation from below, preserving all
rational linear relations among the coefficients in the list. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Session1.Top
open Session5

private lemma rational_cut (l : ℝ) (hl : 0 < l) (hl' : l < 1)
    (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ (φ : ℝ →ₗ[ℚ] ℚ) (d : ℕ), 0 < d ∧ ∀ x ∈ S, 0 < φ x ∧
      (∃ z : ℤ, φ x = z) ∧ l*x < (φ x : ℝ)/d ∧ l*((φ x : ℝ)/d) < x := by
  have h (x : ℝ) (hx : x ∈ S) : ∃ a b : ℚ, l*x < a ∧ (a : ℝ) < x ∧
      x < b ∧ (b : ℝ) < x/l := by
    have he := mul_lt_of_lt_one_left (hs x hx) hl'
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn he
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ((lt_div_iff₀ hl).mpr ((mul_comm x l).trans_lt he))
    exact ⟨a,b,ha,ha',hb,hb'⟩
  choose! a b ha ha' hb hb' using h
  let R := insert (1 : ℝ) (S ∪ (S.image (fun x => x - (a x : ℝ)) ∪
    S.image (fun x => (b x : ℝ) - x)))
  have hr (x) (hx : x ∈ R) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact one_pos
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hs x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr (ha' t ht)
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact sub_pos.mpr (hb t ht)
  obtain ⟨φ,hp,hi⟩ := integerWeights R R hr
  obtain ⟨d,hd,hd'⟩ := positiveIndex φ (hp _ (Finset.mem_insert_self ..))
    (hi _ (Finset.mem_insert_self ..))
  have hφ (r : ℚ) : φ (r : ℝ) = r * d := by
    simpa [Rat.smul_def,hd'] using φ.map_smul r (1 : ℝ)
  refine ⟨φ,d,hd,fun x hx => ?_⟩
  have hxr : x ∈ R := Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have h₁ := hp (x - (a x : ℝ)) (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
  have h₂ := hp ((b x : ℝ) - x) (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  rw [map_sub,hφ,sub_pos] at h₁ h₂
  refine ⟨hp _ hxr,hi _ hxr,(ha x hx).trans ((lt_div_iff₀ (by positivity)).mpr ?_),?_⟩
  · exact_mod_cast h₁
  rw [mul_comm,← lt_div_iff₀ hl]
  exact lt_trans ((div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast h₂)) (hb' x hx)

theorem approximate (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x) :
    ∃ (φ : ℕ → ℝ →ₗ[ℚ] ℚ) (d : ℕ → ℕ), (∀ m, 0 < d m) ∧
    ∀ x ∈ S, (∀ m, 0 < φ m x ∧ (∃ z : ℤ, φ m x = z) ∧ (φ m x : ℝ) / d m < x) ∧
      Tendsto (fun m => (φ m x : ℝ) / d m) atTop (𝓝 x) := by
  let a := fun m : ℕ => m+1
  let b := fun m => a m + 1
  let l := fun m => (a m : ℝ) / b m
  have hl (m) : 0 < l m := by unfold l b a; positivity
  have hl' (m) : l m < 1 := by
    unfold l b
    exact div_lt_one (by positivity) |>.mpr (by exact_mod_cast Nat.lt_succ_self _)
  choose φ d hd h using fun m => rational_cut (l m) (hl m) (hl' m) S hs
  have ht : Tendsto l atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (show Tendsto b atTop atTop from tendsto_atTop_mono (fun m => by unfold b a; change m ≤ m + 1 + 1; omega) tendsto_id)))
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    simp only [l,b,Function.comp_apply,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  refine ⟨fun m => a m • φ m,fun m => b m * d m,
    fun m => Nat.mul_pos (Nat.succ_pos _) (hd m),fun x hx => ?_⟩
  have he (m) : (((a m • φ m) x : ℚ) : ℝ) / ((b m * d m : ℕ) : ℝ) =
      l m * ((φ m x : ℝ) / d m) := by
    simp only [l,LinearMap.smul_apply,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,Nat.cast_mul]
    rw [div_mul_div_comm]
  simp only [he]
  constructor
  · intro m
    obtain ⟨hp,⟨z,hz⟩,_,hh⟩ := h m x hx
    simp only [LinearMap.smul_apply,nsmul_eq_mul]
    exact ⟨mul_pos (by unfold a; positivity) hp,⟨(a m : ℤ)*z,by simp [hz]⟩,hh⟩
  have hlx := (ht.mul ht).mul_const x
  rw [one_mul,one_mul] at hlx
  refine hlx.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards with m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h m x hx).2.2.1.le (hl m).le
  · exact Eventually.of_forall fun m => (h m x hx).2.2.2.le

end BCHM.Session1.Top
end
