module
public import BCHM.Session2.InitialForm
import BCHM.Session2.Joint
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The coordinate twist is torsion. Compare both signed degrees on the
first floor, then restrict the two inequalities to the common cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C}

theorem relation (G : Cut C) (hg : G.Valid) (J : PencilWeights C) :
    ∃ z, G.reduces J.z z ∧ Principal (J.g • Pencil.twist G J) z := by
  have hp : J.z ∈ Sections (Weight C (-(J.m:ℤ)) J.l) := by
    intro x
    simpa [Weight,sub_eq_add_neg,add_comm] using negativeLocal J.rel x
  have hn : J.z⁻¹ ∈ Sections (Weight C J.m (-(J.l:ℤ))) := by
    intro x
    simpa [Weight,sub_eq_add_neg] using principalLocal J.rel x
  obtain ⟨v,hv⟩ := InitialForm.wtReg hp
  obtain ⟨w,hw⟩ := InitialForm.wtReg hn
  have he : v * w = 1 := by
    apply IsFractionRing.injective (X.S.presheaf.stalk C.x) X.S.functionField
    rw [map_mul,hv,hw,mul_inv_cancel₀ J.rel.1,map_one]
  have hz : G.res v ≠ 0 := by
    have hh := congrArg G.res he
    rw [map_mul,map_one] at hh
    exact left_ne_zero_of_mul_eq_one hh
  refine ⟨_,⟨v,hv,rfl⟩,hz,fun P => ?_⟩
  obtain ⟨_,_,_,_,_,_,R,_,hr,_,⟨E,ν,_,_,_,_,hH,hQ,ha⟩,_⟩ := hg
  obtain ⟨_,hs⟩ := hr.2.2.2.2.2.2.2
  obtain ⟨u,hu,hu'⟩ := ha J.z _ ⟨v,hv,rfl⟩
  obtain ⟨t,ht,ht'⟩ := ha J.z⁻¹ _ ⟨w,hw,rfl⟩
  have hm := (hs _ _).1 (show R.field u ∈ R.image (-(J.m:ℤ)) J.l from
    ⟨u,⟨_,hp,hu⟩,rfl⟩)
  have hl := (hs _ _).1 (show R.field t ∈ R.image J.m (-(J.l:ℤ)) from
    ⟨t,⟨_,hn,ht⟩,rfl⟩)
  have h₁ := restrictionOrder R.normal ν.ι P _ hz (hm _) hu'
    (show Restriction ν.ι (R.weight (-(J.m:ℤ)) J.l) (J.l • G.Q - J.m • G.H) by
      simpa [Side.weight,sub_eq_add_neg,add_comm] using
        restrictionSub (restrictionNat hQ J.l) (restrictionNat hH J.m))
  have hi : G.res w = (G.res v)⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,he,map_one]
  rw [hi] at ht'
  have h₂ := restrictionOrder R.normal ν.ι P _ (inv_ne_zero hz) (hl _) ht'
    (show Restriction ν.ι (R.weight J.m (-(J.l:ℤ))) (J.m • G.H - J.l • G.Q) by
      simpa [Side.weight,sub_eq_add_neg] using
        restrictionSub (restrictionNat hH J.m) (restrictionNat hQ J.l))
  have hgb : J.g * J.b = J.m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hga : J.g * J.a = J.l := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [Pencil.twist,smul_sub,← mul_smul,← mul_smul,hgb,hga]
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.sub_apply] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end BCHM.Comparison.PencilExpansion
end
