module

public import BCHM.Session4.RegularBlowup
public import BCHM.Session1.BBPointModel
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Resolution
variable {k : Type u} [Field k] {X U W : Variety k}
variable {π : X.S ⟶ U.S} {L : Divisor X}

/-- The ideal frame on the prescribed point blowup computes the order in
the image of a curve, including the unit frame away from the centre. -/
theorem pointFramesOfIdealDivisor (R : Quotient π L) (g : Modification W R.Y)
    (E : Divisor W) (h : IdealDivisor ((PointIdeal R).comap g.f) E) :
    BB.PointFrames g R.z E := by
  intro y
  obtain ⟨A,hy,t,ht,he⟩ := h y
  let b := W.S.presheaf.germ A.1 y hy t
  have hb : b ≠ 0 := fun h => he.1 (by
    change algebraMap _ W.F b = 0
    rw [h,map_zero])
  have hi : IdealSheafData.stalk ((PointIdeal R).comap g.f) y = Ideal.span {b} :=
    IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := A) hy ht
  refine ⟨b,hb,⟨A.1,hy,he⟩,fun hz => ?_,fun hz => ?_⟩
  · have hm : IdealSheafData.stalk (PointIdeal R) (g.f y) = IsLocalRing.maximalIdeal _ := by
      rw [hz]
      change IdealSheafData.stalk
        (Scheme.IdealSheafData.vanishingIdeal ⟨{R.z},R.closed⟩) R.z = _
      simpa only [show Closeds.closure ({R.z} : Set R.Y.S) =
          (⟨{R.z},R.closed⟩ : Closeds R.Y.S) by exact SetLike.coe_injective R.closed.closure_eq]
        using Stacks.Divisors.stalk_vanishingIdeal_closure_singleton R.z
    rw [AlgebraicGeometry.stalk_comap,hm] at hi
    exact hi
  · rw [← Ideal.span_singleton_eq_top,← hi,Stacks.Divisors.stalk_eq_top_iff_notMem_support,
      Scheme.IdealSheafData.support_comap]
    change g.f y ∉ ((PointIdeal R).support : Set R.Y.S)
    unfold PointIdeal
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hz

/-- The universal model of the point blowup is unchanged on the punctured open. -/
theorem isoPointBlowupAway (R : Quotient π L) (g : Modification W R.Y)
    (h : BlowupOf (PointIdeal R) g.f) :
    IsIso (g.f ∣_ (⟨({R.z} : Set R.Y.S)ᶜ,R.closed.isOpen_compl⟩ : R.Y.S.Opens)) := by
  let O : R.Y.S.Opens := ⟨({R.z} : Set R.Y.S)ᶜ,R.closed.isOpen_compl⟩
  have ho : (O : Set R.Y.S) ⊆ ((PointIdeal R).support : Set R.Y.S)ᶜ := by
    intro x hx
    change x ∉ ((PointIdeal R).support : Set R.Y.S)
    unfold PointIdeal
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx
  have hh : IsIso (blowUpToBase (PointIdeal R) ∣_ O) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support (PointIdeal R) O ho
  obtain ⟨e,he⟩ := isoOfBlowup h
  change IsIso (g.f ∣_ O)
  rw [← he,morphismRestrict_comp]
  have hi : IsIso (e.hom ∣_ (blowUpToBase (PointIdeal R) ⁻¹ᵁ O)) :=
    (isPullback_morphismRestrict e.hom _).isIso_fst_of_isIso
  exact IsIso.comp_isIso' hi hh

end BCHM.Session4
end
