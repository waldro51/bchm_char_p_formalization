module
public import BCHM.Session2.PencilLocal
import BCHM.Session2.ResolutionPencilAffine
import BCHM.Session2.ResolutionPencilImage

/-! The two graph charts and the marking forced by comparison of all orders. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {T : PencilModel B G}

theorem necessary (h : T.Compares) : Compatible T :=
  ⟨PencilRoots.generic h,fun hf hb => PencilRoots.marking h hf hb⟩

theorem regionAffine [IsAlgClosed k] (B : Pencil J) (σ : Bool) :
    IsAffineOpen (region B σ) := by
  have := D.affine
  have hz : D.f.pull.symm J.μ ≠ 0 := by
    apply (map_ne_zero _).mpr
    exact div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
      (pow_ne_zero _ C.divt.1)
  cases σ with
  | true => exact PencilReturn.graphChartAffine B.s hz B.gw
  | false =>
    have h : GraphOf (D.f.pull.symm J.μ)⁻¹ B.s := by
      refine ⟨B.gw.1,fun y => ?_,fun Z hZ g hg => B.gw.2.2 Z hZ g (fun z => ?_)⟩
      · simpa only [map_inv₀,inv_inv] using (B.gw.2.1 y).symm
      · simpa only [map_inv₀,inv_inv] using (hg z).symm
    simpa only [region,signed,base,map_inv₀,Bool.false_eq_true,ite_false] using
      PencilReturn.graphChartAffine B.s (inv_ne_zero hz) h

end BCHM.Comparison.PencilExpansion
end
