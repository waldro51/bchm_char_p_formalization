module

public import BCHM.Session2.BundleAxis
import BCHM.Session2.Primitive
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The chart coordinate has simple vanishing at its own end.
Clear the denominator of a uniformizer in one affine chart and
use divisibility by the indeterminate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel.Axis
open Primitive
variable {k : Type u} [Field k] {S : Variety k} {N : Divisor S}
  {B : Prebundle N} {σ : Bool} (A : Axis B σ)

theorem fraction (r : B.T.S.presheaf.stalk A.P.val) :
    ∃ (V : S.S.affineOpens) (hv : Nonempty V.val)
      (a b : Γ(B.T.S,openChart B σ V)),
      let γ := B.T.S.presheaf.germ _ _ (A.mem V hv)
      IsUnit (γ b) ∧ r * γ b = γ a := by
  obtain ⟨U,hU,hη,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (genericPoint S.S))
  let V : S.S.affineOpens := ⟨U,hU⟩
  have hv : Nonempty V.val := ⟨⟨_,hη⟩⟩
  let x : openChart B σ V := ⟨_,A.mem V hv⟩
  have h : IsAffineOpen (openChart B σ V) := (B.signed σ V hv).1
  let := B.T.S.presheaf.algebra_section_stalk x
  have := h.isLocalization_stalk x
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (h.primeIdealOf x).asIdeal.primeCompl
    (show B.T.S.presheaf.stalk x.val from r)
  exact ⟨V,hv,a,b.val,IsLocalization.map_units _ b,he⟩

theorem orderOne (hn : IsNormal S.S) : ord A.P (B.t σ) = 1 := by
  have := primeDVR B.normal A.P
  obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_irreducible (B.T.S.presheaf.stalk A.P.val)
  obtain ⟨V,hv,a,b,hb,he⟩ := A.fraction r
  let γ := B.T.S.presheaf.germ _ _ (A.mem V hv)
  have hu : ord A.P (algebraMap _ B.T.S.functionField (γ a)) = 1 := by
    change r * γ b = γ a at he
    rw [← he,map_mul,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hr.ne_zero)
      (Scheme.algebraMap_functionField_ne_zero hb.ne_zero),Scheme.ord_algebraMap_irreducible hr,
      Scheme.ord_algebraMap_eq_zero_of_isUnit hb,add_zero]
  have ha : algebraMap _ B.T.S.functionField (γ a) ≠ 0 := by
    intro h
    rw [h,ord,Scheme.ord_zero] at hu
    exact zero_ne_one hu
  obtain ⟨c,_,hc,hd⟩ := A.sectionTerm hn V hv a
  have h0 : c = 0 := A.constantOnly (by
    simpa only [γ,sub_sub_cancel] using sub_mem ((atPrime B.normal ha).mpr hu.ge)
      (hc _ A.outside (A.mem V hv).2))
  rw [h0,map_zero,sub_zero,div_eq_mul_inv] at hd
  have ht := nonnegative hd (P := A.P) (specializes_refl _)
  change 0 ≤ Scheme.ord (algebraMap _ B.T.S.functionField (γ a) * (B.t σ)⁻¹) A.P.val at ht
  rw [Scheme.ord_mul ha (inv_ne_zero (B.nz σ)),Scheme.ord_inv] at ht
  have hpos := A.pos
  unfold ord at hu hpos ⊢
  omega

end BCHM.Comparison.BundleModel.Axis
end
