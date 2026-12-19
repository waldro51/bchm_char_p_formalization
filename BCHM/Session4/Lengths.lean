module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.LengthTheorems
public import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {K B L : Divisor X}

theorem lcOfKlt (h : KltPair K B) : LC K B := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro T ht a E
  obtain ⟨M, hm, ha, hd⟩ := h.2.2 T ht a
  obtain ⟨d, hd, hlt⟩ := hd E
  refine ⟨1 + M E - d, ⟨M, hm, ha, ?_⟩, sub_nonneg.mpr hlt.le⟩
  rwa [sub_sub_cancel]

theorem realOfQ (h : QCartier L) : RCartier L := by
  obtain ⟨n, hn, hc⟩ := h
  have h' := realSmul (realCartier hc) (n : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at h'

variable [IsAlgClosed k] {p n : ℕ} [InductionBound.{u} p] [CharP k p]

/-- Evaluate the nonnegative and negative summands of the cone theorem separately.
On the negative summands it suffices to check the short representatives. -/
theorem nefCombination (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (h : LC K B) (hl : Nef π L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : ∀ C : Curve X, C.Vertical π → degree C (K+B) < 0 →
      -degree C (K+B) ≤ 2*n → 0 ≤ a * degree C L + b * degree C (K+B)) :
    Nef π (a • L + b • (K+B)) := by
  have hx := h.2.1.1
  have hk := h.2.1.2.2
  have hD := realAdd (realSmul hl.1 a) (realSmul hk b)
  have hpos := (nefCurveCriterion π hπ hx L hl.1).mp hl
  obtain ⟨S, _, hs, _, dec⟩ := coneDecomposition hp hr hπ hd K B h
  refine (nefCurveCriterion π hπ hx _ hD).mpr fun C hv => ?_
  obtain ⟨β, hβ, hβk, r, F, t, hf, he⟩ := dec _ (curve_mem hv)
  have hβl := cone_nonneg hl.1 hpos hβ
  have hβzero : β 0 = 0 := by
    have hlin := cone_linear hx (realZero (X := X)) realZero 1 hβ
    simpa using hlin.symm
  have hβa : β (a • L) = a * β L := by
    simpa [hβzero] using cone_linear hx realZero hl.1 a hβ
  have heval : degree C (a • L + b • (K+B)) = C.cls (a • L + b • (K+B)) := by
    simp only [Curve.cls, ite_eq_left hD]
  rw [heval, he, Pi.add_apply, Finset.sum_apply, cone_linear hx (realSmul hl.1 a) hk b hβ, hβa]
  refine add_nonneg (add_nonneg (mul_nonneg ha hβl) (mul_nonneg hb hβk))
    (Finset.sum_nonneg fun i _ => ?_)
  obtain ⟨hray, _, hneg, hbound⟩ := hs _ (hf i).1
  simp only [Pi.smul_apply, smul_eq_mul, Curve.cls, ite_eq_left hD,
    linearDegree hx _ _ _ _ (realSmul hl.1 a) hk, degree_smul hx _ hl.1]
  exact mul_nonneg (hf i).2 (test _ hray.1 (neg_pos.mp hneg) hbound)

/-- A positive degree multiplied by a Cartier index is a positive integer. -/
theorem indexDegree (hx : IsNormal X.S) (C : Curve X) (hl : RCartier L) {e : ℕ}
    (he : 0 < e) (hc : Cartier (e • L)) (hpos : 0 < degree C L) :
    1 ≤ (e : ℝ) * degree C L := by
  obtain ⟨z, hz⟩ := integralDegree hx C _ hc
  rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx C hl] at hz
  have hzpos : 0 < (z : ℝ) := hz ▸ mul_pos (Nat.cast_pos.mpr he) hpos
  have hz' : 0 < z := by exact_mod_cast hzpos
  rw [hz]
  exact_mod_cast (show 1 ≤ z by omega)

/-- The index estimate requires only a test on actual vertical curves of weight zero. -/
theorem nefIndex (hp : p.Prime) (hr : InScope p X) (hπ : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = n) (h : LC K B) (hl : Nef π L)
    {e : ℕ} (he : 0 < e) (hc : Cartier (e • L))
    (test : ∀ C : Curve X, C.Vertical π → degree C L = 0 → 0 ≤ degree C (K+B)) :
    Nef π (K + B + (2*n*e) • L) := by
  have hx := h.2.1.1
  suffices Nef π (((2*n*e : ℕ) : ℝ) • L + (1 : ℝ) • (K+B)) by
    simpa only [Nat.cast_smul_eq_nsmul, one_smul, add_comm] using this
  refine nefCombination hp hr hπ hd h hl (Nat.cast_nonneg _) zero_le_one ?_
  intro C hv hneg hlen
  have hpos := (nefCurveCriterion π hπ hx L hl.1).mp hl C hv
  have hstrict : 0 < degree C L := hpos.lt_of_ne (fun heq =>
    (not_lt_of_ge (test C hv heq.symm)) hneg)
  have hb := mul_le_mul_of_nonneg_left (indexDegree hx C hl.1 he hc hstrict)
    (show 0 ≤ 2 * (n : ℝ) by positivity)
  push_cast
  linarith

end BCHM.Session4
end
end
