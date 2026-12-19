module

public import BCHM.Session2.Shifts
import BCHM.Session1.Restriction
import BCHM.Divisors
import BCHM.Session2.Uniform
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The principal correction of a shift restricts in the chosen frame.
We clear the two denominators before comparing local equations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {A : Setup k n}

private theorem correction {D P L : Divisor X} {d : ℕ} (hd : 0 < d) (c : ℚ)
    (he : d • (D - (c : ℝ) • P) = L) (m : ℕ) :
    (d*(c.den*m)) • D = (c.den*m) • L + (c.num*d : ℤ) • (m • P) := by
  have hc : (c.num : ℝ) = (c : ℝ)*c.den := by
    rw [← div_eq_iff (by positivity : (c.den : ℝ) ≠ 0)]
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den c)
  rw [← he]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Nat.cast_mul,
    Int.cast_mul, Int.cast_natCast, hc]
  module

private theorem correctedIndex {D P : Divisor X} {d : ℕ} (hd : 0 < d) (c : ℚ)
    {f : X.F} (hf : Principal (d • (D - (c : ℝ) • P)) f)
    {m : ℕ} (hm : Cartier (m • P)) : Cartier ((d*(c.den*m)) • D) := by
  rw [correction (D := D) (P := P) hd c rfl m]
  exact cartierAdd (cartierNat (fun _ => ⟨⊤, _, trivial, hf.1, fun E _ => hf.2 E⟩) _)
    (cartierInt hm _)

private theorem restrictZPow {ι : Y.S ⟶ X.S} {f : X.F} {s : Y.F}
    (hf : RestrictsFunction ι f s) (hs : s ≠ 0) (j : ℤ) :
    RestrictsFunction ι (f^j) (s^j) := by
  cases j with
  | ofNat m => simpa using restrictPow hf m
  | negSucc m =>
    simpa only [zpow_negSucc] using
      Session1.restrict_inv (restrictPow hf (m+1)) (pow_ne_zero _ hs)

theorem correctedRestriction {D P : Divisor X} {G B : Divisor Y} {d : ℕ}
    {ι : Y.S ⟶ X.S} (hr : Restriction ι P B) (hd : 0 < d) (c : ℚ)
    {f : X.F} {s : Y.F} (hf : Principal (d • (D - (c : ℝ) • P)) f)
    (hs : Principal (d • (G - (c : ℝ) • B)) s) (he : RestrictsFunction ι f s) :
    Restriction ι D G := by
  obtain ⟨m, hm, hp, hb, h⟩ := hr
  refine ⟨d*(c.den*m), Nat.mul_pos hd (Nat.mul_pos c.den_pos hm),
    correctedIndex hd c hf hp, correctedIndex hd c hs hb, fun E => ?_⟩
  obtain ⟨a, b, ⟨U, hu, ha, ha'⟩, ht, hb0, hE⟩ := h E
  let l := c.den*m
  let j := (c.num*d : ℤ)
  refine ⟨f^l * a^j, s^l * b^j, ⟨U, hu, mul_ne_zero (pow_ne_zero _ hf.1) (zpow_ne_zero _ ha),
    fun Q hQ => ?_⟩, restrictMul (restrictPow he _) (restrictZPow ht hb0 _),
    mul_ne_zero (pow_ne_zero _ hs.1) (zpow_ne_zero _ hb0), ?_⟩
  · rw [correction (D := D) (P := P) hd c rfl m, Finsupp.add_apply,
      (principalPow hf l).2, Finsupp.smul_apply, ha' Q hQ]
    unfold ord
    rw [Scheme.ord_mul (pow_ne_zero _ hf.1) (zpow_ne_zero _ ha)]
    simp [zsmul_eq_mul, j, l]
  · rw [← smul_eq_mul, ← Finsupp.smul_apply, Nat.cast_smul_eq_nsmul,
      correction (D := G) (P := B) hd c rfl m, Finsupp.add_apply, (principalPow hs l).2,
      Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, hE]
    unfold ord
    rw [Scheme.ord_mul (pow_ne_zero _ hs.1) (zpow_ne_zero _ hb0)]
    simp [zsmul_eq_mul, j, l]

theorem correctedEquation {D P : Divisor X} {G B : Divisor Y}
    (a : Modification Y X) (hx : IsNormal X.S) (hD : PullsTo a D G) (hP : PullsTo a P B)
    {d : ℕ} (c : ℚ) {f : X.F} (hf : Principal (d • (D - (c : ℝ) • P)) f) :
    Principal (d • (G - (c : ℝ) • B)) (a.pull f) := by
  have he : EquationOn (d • (D - (c : ℝ) • P)) ⊤ f := ⟨hf.1, fun E _ => hf.2 E⟩
  refine ⟨(map_ne_zero _).mpr hf.1, fun E => ?_⟩
  have h := coeffSmul (coeffSub (hD E) (coeffSmul (hP E) c)) d
  rw [Nat.cast_smul_eq_nsmul] at h
  rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  exact h.unique (he.pullCoeff a E trivial) hx

theorem shiftExists (T : Target A) (D : Divisor A.X) (c : ℚ) (ha : D A.L = 0)
    (hr : QPrincipal (D - (c : ℝ) • A.P)) : ∃ G, Shifted T D c G := by
  obtain ⟨d, f, hd, hf⟩ := hr
  obtain ⟨s, hs, hs0⟩ := restrictUnitOrder A _ (by simp [ha,A.Pavoids]) _ hf
  obtain ⟨L, hl, _⟩ := principalExists s hs0
  obtain ⟨U, hu, _⟩ := principalExists (T.transport s) ((map_ne_zero _).mpr hs0)
  obtain ⟨P, P', H, hp, hp', hh, he⟩ := T.graph
  let B := (d : ℝ)⁻¹ • L + (c : ℝ) • P
  let G := (d : ℝ)⁻¹ • U + (c : ℝ) • T.H
  have hB : Principal (d • (B - (c : ℝ) • P)) s := by
    unfold B
    rw [add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
    exact hl
  have hG : Principal (d • (G - (c : ℝ) • T.H)) (T.transport s) := by
    unfold G
    rw [add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
    exact hu
  obtain ⟨m, hm, hm'⟩ := T.index
  have hg := correctedIndex hd c hG hm'
  have hr' := correctedRestriction hp hd c hf hB hs
  obtain ⟨i, hi, _, hi', _⟩ := id hr'
  obtain ⟨B', hb', _⟩ := pullbackExists A.ν.normal T.normalV T.r B
    (realOfIndex B i hi hi')
  obtain ⟨G', hg', _⟩ := pullbackExists T.normal T.normalV T.π G
    (realOfIndex G _ (Nat.mul_pos hd (Nat.mul_pos c.den_pos hm)) hg)
  refine ⟨G, ⟨_, Nat.mul_pos hd (Nat.mul_pos c.den_pos hm), hg⟩, B, B', G', hr',
    hb', hg', ?_, d, f, s, hd, hf, hs, hG⟩
  have h₁ := correctedEquation T.r A.ν.normal hb' hp' c hB
  have h₂ := correctedEquation T.π T.normal hg' hh c hG
  have eq : T.π.pull (T.transport s) = T.r.pull s := RingEquiv.apply_symm_apply _ _
  rw [eq] at h₂
  rw [he]
  ext E
  have h := (h₂.2 E).trans (h₁.2 E).symm
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, nsmul_eq_mul] at h ⊢
  linarith only [mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) h]

end BCHM.Comparison
end
