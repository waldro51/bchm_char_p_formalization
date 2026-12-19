module

public import BCHM.Session4.ExPullback
public import BCHM.Session4.StageIdeal
public import BCHM.Session4.FibreDimensions
public import BCHM.Session4.ExDimension
public import BCHM.Session1.ProjectiveAmple
public import BCHM.BasePointFreeStages
public import BCHM.Applications
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}

theorem pullsReal (a : Modification Y X) (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) :
    ∃ M, PullsTo a D M := by
  obtain ⟨n,c,A,hA,rfl⟩ := hd
  choose G hG _ using fun i => (hA i).pull hx a
  exact ⟨_,pullsSum a Finset.univ c A G (fun i _ => hG i)⟩

variable [IsAlgClosed k]

private theorem selfRestriction (D : Divisor X) (hd : RCartier D) :
    Restricts (𝟙 X.S) D D := by
  obtain ⟨r, c, A, ha, he⟩ := hd
  refine ⟨r, c, A, A, fun i => ?_, he, he⟩
  obtain ⟨V, t, hη, ht, hv⟩ := ha i (genericPoint X.S)
  refine ⟨ha i, ha i, t, t, ⟨V, hη, ht, hv⟩, ht, fun P => ?_⟩
  obtain ⟨O, a, hP, ha0, hO⟩ := ha i P.val
  refine ⟨a, a/t, ⟨O, hP, ha0, hO⟩, ⟨a/t, ?_, ?_⟩, div_ne_zero ha0 ht, ?_⟩
  · change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) (a/t) = a/t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  · rw [Scheme.Hom.stalkMap_id]
    rfl
  · rw [mul_div_cancel₀ _ ht]
    exact hO P hP

theorem relativeBig (hx : IsNormal X.S) (hp : ProjectiveOver π) {D : Divisor X}
    (h : AbsBig D) : Big π D := by
  obtain ⟨A,⟨T,f,ht,hf,ha⟩,hle⟩ := h
  refine ⟨A,(ampleConeCriterion π hp hx A (ampleReal ha)).mpr fun α hα hne => ?_,hle⟩
  apply (ampleConeCriterion f hf hx A (ampleReal ha)).mp ha α _ hne
  apply closure_mono _ hα
  rintro β ⟨n,C,c,hC,rfl⟩
  exact ⟨n,C,c,fun i => ⟨fun _ _ => T.toSpec.homeomorph.injective (Subsingleton.elim _ _),(hC i).2⟩,rfl⟩

theorem curveBaseBig (R : BPF.Quotient π L) (hd : topologicalKrullDim R.Y.S = 1) :
    Big R.v R.P := by
  have hx := R.contraction.2.1
  have := pointSubsingleton R.point
  have hp := projectiveOfPoint R.projective inferInstance R.point
  obtain ⟨I⟩ := intersectionExists hx hp 1 (by simpa using hd)
  obtain ⟨H,hH,_⟩ := effectiveAmple hx R.projective
  have hP : AbsNef R.P := ⟨R.nef.1,fun C =>
    (nefCurveCriterion R.v R.projective hx _ R.nef.1).mp R.nef C
      (fun _ _ => Subsingleton.elim _ _)⟩
  apply relativeBig hx R.projective
  apply (nefBigTop hx hp I _ hP).mpr
  have h := positiveMixed R H hH hx hp (𝟙 R.Y.S) inferInstance (Category.id_comp _)
    ⟨R.z,rfl⟩ R.P H (selfRestriction _ R.nef.1) (selfRestriction _ (realCartier hH.1))
    (n := 0) I
  have he : Fin.cons R.P (fun _ : Fin 0 => H) = (fun _ : Fin 1 => R.P) := by
    ext i
    exact Fin.cases (by simp) (fun j => j.elim0) i
  rw [he] at h
  exact h

end BCHM.Session4
end
end
