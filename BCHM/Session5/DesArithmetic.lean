module

public import BCHM.Session5.DesProper
public import BCHM.Session5.DesGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Common indices for integral linear systems compared at a rational scale. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {V W X Y : Variety k}

lemma clearIndex {B : Divisor V} (hb : QCartier B) (t : ℚ) (ht : 0 < t) (d₀ : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ m : ℕ, 0 < m → r ∣ m → Cartier (m • B) ∧
      ∃ d : ℕ, d₀ ≤ d ∧ (m : ℝ) * t = d := by
  obtain ⟨n,hn,hB⟩ := hb
  refine ⟨(d₀ + 1) * t.den * n, Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) t.den_pos) hn,
    fun m hm h => ?_⟩
  obtain ⟨l,rfl⟩ := h
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hp : 0 < t.num.toNat := by
    have : 0 < t.num := Rat.num_pos.mpr ht
    omega
  have hc : Cartier (((d₀ + 1) * t.den * n * l) • B) := by
    rw [Nat.mul_right_comm _ n l, mul_smul]
    exact cartierNat hB _
  refine ⟨hc, (d₀ + 1) * (t.num.toNat * n * l), ?_, ?_⟩
  · exact le_trans (Nat.le_succ d₀) (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (Nat.mul_pos hp hn) hl))
  have hd : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_pos.ne'
  have hz : (t.num.toNat : ℝ) = (t.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ht.le)
  rw [Rat.cast_def]
  simp only [Nat.cast_mul, hz]
  field_simp

lemma scaleIndex (D A : Divisor X) {m d : ℕ} {t : ℝ} (ht : (m : ℝ) * t = d) :
    m • (D + t • A) = m • D + d • A := by
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ m (t • A), ← mul_smul, ht, Nat.cast_smul_eq_nsmul]

lemma indexFromPull {f : W.S ⟶ V.S} (hs : Function.Surjective f) (hv : IsNormal V.S)
    {B : Divisor V} {A L : Divisor W} (hl : ProperRestriction f B L)
    (ha : Cartier A) {m : ℕ} (hb : Cartier (m • B)) {d : ℕ} {t : ℝ}
    (ht : (m : ℝ) * t = d) : Cartier (m • (L + t • A)) := by
  rw [scaleIndex L A ht]
  exact Session1.cartier_add (properCartier hs hv (properNat hl m) hb) (cartierNat ha d)

lemma pushesSection (hx : IsNormal X.S) (a : Modification Y X)
    {D : Divisor X} {J : Divisor Y} (hp : PullsTo a D J) {m : ℕ} {s : Y.F}
    (hs : IsSection J ⊤ m s) : IsSection D ⊤ m (a.pull.symm s) := by
  rcases hs with hs|hs
  · exact Or.inl (by rw [hs, map_zero])
  refine Or.inr fun P _ => ?_
  obtain ⟨F,hF⟩ := liftPrime a hx P
  have ho := Resolution.ord_pull a hx F.val (by rw [hF,P.property]) (a.pull.symm s)
  rw [hF, a.pull.apply_symm_apply] at ho
  have h := hs F trivial
  rw [pullPush a hx hp P F hF, ord, ho] at h
  exact h

end BCHM.NV
end
end
