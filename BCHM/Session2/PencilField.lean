module

import BCHM.Session1.FrameRelations
public import BCHM.Session2.PencilRational
import BCHM.Session1.Restriction
import Mathlib.RingTheory.Localization.FractionRing

/-! Identify the two fields by their polynomial generators. The
identification records the primitive monomial as well as its power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {ν : Normalization B.E Y}

theorem evalInjective {K L : Type u} [Field K] [Field L] (ι : K →+* L)
    (t : L) (h : ∀ p : Polynomial K, p.eval₂ ι t = 0 → p = 0) :
    Function.Injective (eval₂RingHom ι t) := by
  intro f g he
  apply sub_eq_zero.mp
  apply h
  change eval₂RingHom ι t (f-g) = 0
  rw [map_sub,he,sub_self]

theorem Root.field (L : Root G B ν) (hb : B.Properties) (R : Bundle (Pencil.twist G J)) :
    ∃ e : Y.F ≃+* R.T.F, e L.t = R.ζ ∧ ∀ c, e (L.ι c) = R.ι c := by
  let v := eval₂RingHom R.ι R.ζ
  let w := eval₂RingHom L.ι L.t
  letI := v.toAlgebra
  have : FaithfulSMul (Polynomial G.G.F) R.T.F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (evalInjective R.ι R.ζ R.trans)
  have : IsFractionRing (Polynomial G.G.F) R.T.F :=
    IsFractionRing.of_field _ _ fun z => by
      obtain ⟨a,b,_,he⟩ := R.rational z
      exact ⟨a,b,he⟩
  have hi : Function.Injective w := evalInjective _ _ (L.trans hb)
  let j : R.T.F →+* Y.F := IsFractionRing.lift hi
  have hj (p : Polynomial G.G.F) : j (v p) = w p := IsFractionRing.lift_algebraMap hi p
  have ht : j R.ζ = L.t := by simpa [v,w] using hj Polynomial.X
  have hc (c : G.G.F) : j (R.ι c) = L.ι c := by simpa [v,w] using hj (Polynomial.C c)
  have hs : Function.Surjective j := fun b => RingHom.mem_fieldRange.mp
    (L.generates hb (K := j.fieldRange) (fun c => RingHom.mem_fieldRange.mpr ⟨_,hc c⟩)
      (RingHom.mem_fieldRange.mpr ⟨_,ht⟩) b)
  let e := RingEquiv.ofBijective j ⟨j.injective,hs⟩
  exact ⟨e.symm,e.symm_apply_eq.mpr ht.symm,fun c => e.symm_apply_eq.mpr (hc c).symm⟩

theorem Root.coordinate (L : Root G B ν) {z : G.G.F} (h : G.reduces J.z z) (hz : z ≠ 0) :
    RestrictsFunction ν.ι (B.r.pull J.μ) ((L.ι z)⁻¹ * L.t^J.g) := by
  have hgb : J.b * J.g = J.m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hga : J.a * J.g = J.l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : B.r.pull J.μ = (B.r.pull J.z)⁻¹ * (variableOn B)^J.g := by
    rw [variableOn,← map_pow,div_pow,← pow_mul,← pow_mul,hga,hgb,PencilWeights.μ,
      mul_div_assoc,map_mul,map_inv₀]
  rw [he]
  exact restrictMul (Session1.restrict_inv (L.res h) ((_root_.map_ne_zero L.ι).mpr hz))
    (restrictPow L.root _)

end BCHM.Comparison.PencilExpansion
end
