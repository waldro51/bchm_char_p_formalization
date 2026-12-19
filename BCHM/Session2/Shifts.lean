module

public import BCHM.Session2.Marked
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Principal corrections on the normalization and simultaneous conductor tests. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ} {A : Setup k n}
  {T : Target A} {D D' : Divisor X} {f g : X.F}

theorem principalMul (h : Principal D f) (h' : Principal D' g) : Principal (D+D') (f*g) := by
  refine ⟨mul_ne_zero h.1 h'.1, fun E => ?_⟩
  rw [Finsupp.add_apply, h.2, h'.2]
  simp [ord, h.1, h'.1]

theorem principalZPow (h : Principal D f) (i : ℤ) : Principal (i • D) (f^i) := by
  refine ⟨zpow_ne_zero _ h.1, fun E => ?_⟩
  rw [Finsupp.smul_apply, h.2]
  simp [ord, zsmul_eq_mul]

theorem principalPow (h : Principal D f) (i : ℕ) : Principal (i • D) (f^i) := by
  simpa using principalZPow h i

theorem principalUnit : Principal (0 : Divisor X) 1 :=
  ⟨one_ne_zero, fun _ => by simp [ord]⟩

theorem restrictUnit (ι : Y.S ⟶ X.S) : RestrictsFunction ι 1 1 :=
  ⟨1, map_one _, map_one (ι.stalkMap _).hom⟩

theorem restrictUnitOrder (A : Setup k n) (D : Divisor A.X) (h : D A.L = 0)
    (f : A.X.F) (hf : Principal D f) :
    ∃ s, RestrictsFunction A.ν.ι f s ∧ s ≠ 0 := by
  have hz : ord A.L f = 0 := by exact_mod_cast (hf.2 A.L).symm.trans h
  have := primeDVR A.normalX A.L
  obtain ⟨s, hs⟩ := restrictOfReg A.ν (show Reg A.L.val f from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg f).mpr hz.ge)
  exact ⟨s, hs, (restrictInvOfOrdZero A.normalX hf.1 hz hs).1⟩

/-- The simultaneous principal relation in the two chosen frames. -/
def Corresponds (T : Target A) (D : Divisor A.X) (G : Divisor T.T) : Prop :=
  ∃ (h : ℕ) (f : A.X.F) (s : A.S.F), 0 < h ∧ Principal (h • D) f ∧
    RestrictsFunction A.ν.ι f s ∧ Principal (h • G) (T.transport s)

theorem corresponding {J : Divisor A.X} {c : ℚ} {G : Divisor T.T} (h : Shifted T J c G) :
    Corresponds T (J - (c : ℝ) • A.P) (G - (c : ℝ) • T.H) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  exact h

namespace Corresponds
variable {J J' : Divisor A.X} {G G' : Divisor T.T}

theorem sub (h : Corresponds T J G) (h' : Corresponds T J' G') :
    Corresponds T (J-J') (G-G') := by
  obtain ⟨d, x, s, hd, hx, hs, ht⟩ := h
  obtain ⟨e, y, t, he, hy, hr, hu⟩ := h'
  have ht0 := (map_ne_zero _).mp hu.1
  have ho : ord A.L y = 0 := by
    have h1 : 0 ≤ ord A.L y := by
      have := primeDVR A.normalX A.L
      apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg y).mp
      rw [← A.ν.generic]
      obtain ⟨a, ha, _⟩ := hr
      exact ⟨a, ha⟩
    have h2 : ¬ 1 ≤ ord A.L y :=
      fun hh => ht0 (restrictUnique hr ((restrictZeroIff A.normalX A.ν hy.1).mpr hh))
    omega
  have hinv := (restrictInvOfOrdZero A.normalX hy.1 ho hr).2
  refine ⟨d*e, x^e * (y⁻¹)^d, s^e * (t⁻¹)^d, Nat.mul_pos hd he, ?_,
    restrictMul (restrictPow hs _) (restrictPow hinv _), ?_⟩
  · have hi : Principal (-(e • J')) y⁻¹ := by simpa using principalZPow hy (-1)
    rw [smul_sub, mul_smul, smul_comm d e J, mul_smul, sub_eq_add_neg, ← smul_neg]
    exact principalMul (principalPow hx _) (principalPow hi _)
  · have hi : Principal (-(e • G')) (T.transport t)⁻¹ := by simpa using principalZPow hu (-1)
    rw [map_mul, map_pow, map_pow, map_inv₀, smul_sub, mul_smul, smul_comm d e G, mul_smul,
      sub_eq_add_neg, ← smul_neg]
    exact principalMul (principalPow ht _) (principalPow hi _)

theorem equation (h : Corresponds T J G) {f : A.X.F} {s : A.S.F}
    (hf : Principal J f) (hs : RestrictsFunction A.ν.ι f s) (hs0 : s ≠ 0) :
    Principal G (T.transport s) := by
  obtain ⟨d, y, t, hd, hy, ht, he⟩ := h
  refine ⟨(map_ne_zero _).mpr hs0, fun E => ?_⟩
  have eq := he.2 E
  rw [transportOrder T _ _ _ _ _ hy (principalPow hf d) ht (restrictPow hs d)
    (pow_ne_zero d hs0) E, map_pow] at eq
  simp only [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_pow, Int.cast_mul,
    Int.cast_natCast] at eq
  exact mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) eq

theorem unique (h : Corresponds T J G) (h' : Corresponds T J G') : G = G' := by
  have hh := h.sub h'
  rw [sub_self] at hh
  have he := hh.equation principalUnit (restrictUnit _) one_ne_zero
  apply sub_eq_zero.mp
  ext E
  simpa [ord] using he.2 E

end Corresponds

theorem shiftedUnique {D : Divisor A.X} {c : ℚ} {G G' : Divisor T.T}
    (h : Shifted T D c G) (h' : Shifted T D c G') : G = G' := by
  exact sub_left_inj.mp ((corresponding h).unique (corresponding h'))

/-- A signed degree is bounded by testing powers against positive
degrees approaching the infimum at the chosen prime. -/
theorem signedBound (T : Target A) (E : Prime T.T)
    (h : IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ 1 ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E f : ℝ) / m} (-T.H E))
    (l : ℤ) (s : A.S.F) (hs : s ∈ Image A.ν (l • A.P)) (hs0 : s ≠ 0) :
    0 ≤ (ord E (T.transport s) : ℝ) + l * T.H E := by
  by_contra! hn
  let k := l.natAbs+1
  have hk : 0 < k := by unfold k; omega
  let δ := -((ord E (T.transport s) : ℝ) + l * T.H E) / k
  have hd : 0 < δ := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨_, ⟨m, _, hm, _, ⟨t, ht, rfl⟩, ht0, rfl⟩, hh⟩ :=
    (isGLB_lt_iff h).mp (lt_add_of_pos_right _ hd)
  rw [add_zero, natCast_zsmul] at ht
  let j := m * (l+k).toNat
  have hpos : (0 : ℤ) < l+k := by unfold k; omega
  have hj : 0 < j := Nat.mul_pos hm (by omega)
  have hj' : (j : ℤ) = m * (l+k) := by simp [j, Int.toNat_of_nonneg hpos.le]
  have he : s^m*t^k ∈ Image A.ν ((j : ℤ) • A.P + 0) := by
    rw [add_zero, hj', mul_smul, add_smul, natCast_zsmul, natCast_zsmul, smul_add,
      smul_comm m k]
    exact imageMul (imagePow hs m) (imagePow ht k)
  have hs' := (map_ne_zero T.transport).mpr hs0
  have ht' : T.transport (s^m*t^k) ≠ 0 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hs') (pow_ne_zero _ ht0)
  have hl := h.1 (show (ord E (T.transport (s^m*t^k)) : ℝ) / j ∈ _ from
    ⟨j, _, hj, one_dvd _, ⟨_, he, rfl⟩, ht', rfl⟩)
  rw [le_div_iff₀ (by positivity), map_mul, map_pow, map_pow, ord, Scheme.ord_mul
    (pow_ne_zero _ hs') (pow_ne_zero _ ht0), Scheme.ord_pow, Scheme.ord_pow] at hl
  have hr : (j : ℝ) = m * ((l : ℝ)+k) := by exact_mod_cast hj'
  push_cast at hl
  rw [hr] at hl
  rw [div_lt_iff₀ (by positivity), add_mul] at hh
  unfold δ ord at hh
  rw [div_mul_eq_mul_div] at hh
  have hne : (k : ℝ) ≠ 0 := by positivity
  have heq := div_mul_cancel₀ (-((Scheme.ord (T.transport s) E.val : ℝ) +
    (l : ℝ) * T.H E) * m) hne
  linarith only [mul_lt_mul_of_pos_right hh (by positivity : (0 : ℝ) < k), heq, hl]

theorem shiftedUpper (T : Target A) (D : Divisor A.X) (c : ℚ) (G : Divisor T.T)
    (h : Shifted T D c G)
    (hs : ∀ E : Prime T.T, IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ 1 ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E f : ℝ) / m} (-T.H E))
    (m : ℤ) : Restricted T D m ⊆ Sections (m • T.H + G) := by
  obtain ⟨d, f, b, hd, hf, hb, hg⟩ := corresponding h
  rintro _ ⟨s, hmem, rfl⟩ x
  by_cases h0 : s = 0
  · exact .inl (by simp [h0])
  refine .inr fun E _ => ?_
  have hb0 := (map_ne_zero _).mp hg.1
  have hr : b ∈ Image A.ν (-(d • (D - (c : ℝ) • A.P))) :=
    ⟨f, fun y => negativeLocal hf y, hb⟩
  let l := (d : ℤ) * (m*c.den + c.num)
  have he : (l : ℝ) = (d : ℝ) * ((m : ℝ) * c.den + c * c.den) := by
    unfold l
    push_cast
    have hc : (c.num : ℝ) = (c : ℝ)*c.den := by
      rw [← div_eq_iff (by positivity : (c.den : ℝ) ≠ 0)]
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
        congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den c)
    rw [hc]
  have him : (s^d*b)^c.den ∈ Image A.ν (l • A.P) := by
    have ht := imagePow (imageMul (imagePow hmem d) hr) c.den
    have heq : c.den • (d • (m • A.P + D) + -(d • (D - (c : ℝ) • A.P))) = l • A.P := by
      simp only [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, he]
      module
    rwa [heq] at ht
  have hle := signedBound T E (hs E) l _ him
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h0) hb0))
  have hor := hg.2 E
  unfold ord at hor
  rw [he, map_pow, map_mul, map_pow, ord, Scheme.ord_pow,
    Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr h0)) hg.1, Scheme.ord_pow,
    Int.cast_mul, Int.cast_add, ← hor] at hle
  have hden := c.den_pos
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < d * (c.den : ℝ))
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul,
    zsmul_eq_mul, nsmul_eq_mul, ord] at hle ⊢
  push_cast at hle
  linarith only [hle]

end BCHM.Comparison
end
end

