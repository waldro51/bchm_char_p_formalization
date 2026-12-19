module

public import BCHM.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Tactic.NormNum

/-! Heights on a finite cover of a prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
variable {k : Type u} [Field k] {W Y : Variety k}

theorem strictFinite (v : Y.S ⟶ W.S) (hv : AlgebraicGeometry.IsFinite v) :
    StrictMono v := by
  intro s t h
  have hs := Scheme.le_iff_specializes.mp h.le
  refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (hs.map v.continuous),?_⟩
  intro hge
  have he := ((Scheme.le_iff_specializes.mp hge).antisymm (hs.map v.continuous)).eq
  let F := v ⁻¹' ({v t} : Set W.S)
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
    (v.isDiscrete_preimage_singleton (v t))
  have ht : (⟨t,rfl⟩ : F) ⤳ ⟨s,he⟩ := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
  exact h.ne' (congrArg Subtype.val ht.eq)

theorem primeUnder (v : Y.S ⟶ W.S) (hv : AlgebraicGeometry.IsFinite v)
    (hη : Order.coheight (v (genericPoint Y.S)) = 1)
    (y : Y.S) (hy : Order.coheight (v y) = 2) : Order.coheight y = 1 := by
  have h := strictFinite v hv
  let η := genericPoint Y.S
  have hg (z : Y.S) : z ≤ η := Scheme.le_iff_specializes.mpr (genericPoint_specializes z)
  have h0 : Order.coheight η = 0 := Order.coheight_eq_zero.mpr fun _ _ => hg _
  have hle := Order.coheight_le_coheight_apply_of_strictMono _ h y
  rw [hy] at hle
  suffices Order.coheight y = (0:ℕ) + (1:ℕ∞) by simpa using this
  apply Order.coheight_eq_coe_add_one_iff.mpr
  refine ⟨hle.trans_lt (by exact ENat.natCast_lt_top 2),⟨η,lt_iff_le_not_ge.mpr ⟨hg y,?_⟩,by simpa using h0⟩,?_⟩
  · intro hy'
    have e := ((Scheme.le_iff_specializes.mp hy').antisymm (Scheme.le_iff_specializes.mp (hg y))).eq
    rw [e,hη] at hy
    norm_num at hy
  intro z hz
  by_cases he : z = η
  · rw [he,h0]; exact bot_le
  have h₁ := Order.coheight_add_one_le (h (lt_iff_le_not_ge.mpr ⟨hg z,fun h' => he
    ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp (hg z))).eq⟩))
  have h₂ := Order.coheight_add_one_le (h hz)
  have h₃ := add_le_add_left h₁ (1:ℕ∞)
  have h₄ := h₃.trans h₂
  rw [hy,hη] at h₄
  norm_num at h₄

end BCHM.Comparison.FloorInput
end
