module

public import BCHM.Types.Directed
import BCHM.Session4.DirMovable
import BCHM.Session4.ExPullback
import BCHM.Session4.ExStepGeometry
import BCHM.Session5.Twists
import BCHM.Session5.DesNef
import BCHM.Session5.MovContractions
import BCHM.Session1.FrameRelations
import BCHM.Session3.Frames
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] {X Y W Z U : Variety k}

/-- A rational trivialization on the source of a modification can be
absorbed into a principal correction downstairs, as in the ample-model
construction of Session5.CanonicalTarget. -/
theorem normalize_frame (a : Modification X Y) {D : Divisor X} {L : Divisor Y}
    (h : RestrictsCartier a.f L D) : ∃ H, Cartier H ∧ PullsTo a H D := by
  obtain ⟨hL,_,t,s,⟨_,_,ht,_⟩,hs,hE⟩ := h
  let u := a.pull.symm s / t
  have hu : u ≠ 0 := div_ne_zero ((map_ne_zero_iff _ a.pull.symm.injective).mpr hs) ht
  obtain ⟨M,hM,_⟩ := principalExists u hu
  have heq : EquationOn M ⊤ u := ⟨hu,fun P _ => hM.2 P⟩
  refine ⟨L+M,cartier_add hL (fun _ => ⟨⊤,u,trivial,heq⟩),fun E => ?_⟩
  obtain ⟨v,b,hv,⟨r,hr,hr'⟩,_,he⟩ := hE E
  have hb : a.pull (v / t) = b := by
    rw [← hr,← a.pull_stalk]
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) _ = b
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact hr'
  obtain ⟨V,hV,hf⟩ := frame_mul hv (show LocalEquation M _ u from ⟨⊤,trivial,heq⟩)
  have hh : a.pull (v * u) = s*b := by
    rw [show v * u = a.pull.symm s * (v / t) by rw [← mul_div_assoc,mul_comm v,mul_div_assoc],
      map_mul,a.pull.apply_symm_apply,hb]
  rw [he,← hh]
  exact hf.pullCoeff a E hV

theorem normalize_descent (a : Modification X Y) {D : Divisor X} {L : Divisor Y}
    (h : Restricts a.f L D) : ∃ H, RCartier H ∧ PullsTo a H D := by
  obtain ⟨n,c,A,B,h,_,hD⟩ := h
  choose H hH hh using fun i => normalize_frame a (h i)
  exact ⟨_,⟨n,c,H,hH,rfl⟩,by rw [hD]; exact Session5.sumPull _ _ hh⟩

end BCHM.Scaling
end
