module

public import BCHM.Session1.DualParameters
public import BCHM.Session1.BBGround
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A canonical divisor on a smooth target after changing constants.
Its local equations come from differential bases on the original target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open KaehlerDifferential BB.Line
attribute [local instance] Variety.scalars
variable {L : Type u} [Field L] [Algebra k L] {Y : Variety L}

set_option maxHeartbeats 1200000 in
theorem frame_pull (C : Extension X Y) (hx : Smooth X.toSpec) (hy : Smooth Y.toSpec)
    {K : Divisor X} (hK : IsCanonical K) {J : Divisor Y}
    (he : ExtendedFrames C.f C.i K J) : IsCanonical J := by
  obtain ⟨n,hd,ω,hω,h⟩ := hK
  obtain ⟨g,hg,hg'⟩ := C.transport n
  have hy' : topologicalKrullDim Y.S = n := C.dimension.trans hd
  have hf (y : Y.S) :
      letI := Y.stalkScalars y
      ∃ (s : Fin n → Y.S.presheaf.stalk y) (a : Y.F),
        Submodule.span (Y.S.presheaf.stalk y) (Set.range fun j => D L _ (s j)) = ⊤ ∧
        a ≠ 0 ∧ LocalEquation J y a⁻¹ ∧ g ω ≠ 0 ∧
        exteriorPower.ιMulti Y.F n (fun j => D L Y.F (algebraMap _ Y.S.functionField (s j))) =
          a • g ω := by
    letI := X.stalkScalars (C.f y)
    letI := Y.stalkScalars y
    have := stalk_tower (P := X) (C.f y)
    have := stalk_tower (P := Y) y
    obtain ⟨s,hs⟩ := smooth_parameters hx hd (C.f y)
    have hw := generator_nonzero s hs (smooth_line hx hd)
    obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (smooth_line hx hd) hω
      (y := exteriorPower.ιMulti X.F n
        (fun j => D k X.F (algebraMap _ X.S.functionField (s j))))
    have ha0 : a ≠ 0 := fun hz => hw (by rw [← ha,hz,zero_smul])
    have hfr := canonicalParameterEquation C.sourceNormal _ s hs ω hω h ha0 ha.symm
    have hs' := C.spanning y s hs
    let t := fun j => C.f.stalkMap y (s j)
    have heq : exteriorPower.ιMulti Y.F n
        (fun j => D L Y.F (algebraMap _ Y.S.functionField (t j))) = C.i a • g ω := by
      have hw' := congrArg g ha.symm
      rw [hg',hg] at hw'
      simp only [C.generic.germ] at hw'
      exact hw'
    refine ⟨t,C.i a,hs',(map_ne_zero C.i).mpr ha0,?_,?_,heq⟩
    · rw [← map_inv₀]
      exact he y _ hfr
    have hne := generator_nonzero t hs' (smooth_line hy hy')
    intro hz
    exact hne (by rw [heq,hz,smul_zero])
  obtain ⟨_,_,_,_,_,hn,_⟩ := hf (genericPoint Y.S)
  refine ⟨n,hy',g ω,hn,fun Q => ?_⟩
  obtain ⟨s,a,hs,ha,⟨V,hv,_,hV⟩,_,heq⟩ := hf Q.val
  refine ⟨-ord Q a,?_,?_⟩
  · rw [hV Q hv,ord,Scheme.ord_inv]
    rfl
  rw [neg_neg]
  exact parameter_frame_order C.normal Q.val s hs _ hn ha heq Q (specializes_refl _)

theorem smooth_pull (C : Extension X Y) (hx : Smooth X.toSpec) (hy : Smooth Y.toSpec)
    {K : Divisor X} (hK : IsCanonical K) :
    ∃ J : Divisor Y, IsCanonical J ∧ ExtendedFrames C.f C.i K J :=
  ⟨_,frame_pull C hx hy hK (C.pull_frames K),C.pull_frames K⟩

end BCHM.Session1.Duality
end
