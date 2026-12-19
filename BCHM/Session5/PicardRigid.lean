module

public import BCHM.Session5.PicardLocus
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardSchemeStructure

/-! Normalize a class along the marked point of the curve, then use the
representing isomorphism for the rigidified Picard functor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical CategoryTheory.MonObj
universe u
namespace BCHM.NR.Line
open Stacks.RigidifiedPicard Stacks.Picard
variable {k : Type u} [Field k] {C T : Variety k} {Y : Over (Spec (.of k))}

theorem into_eq (Q : Product T C) (a : Over.mk T.toSpec ⟶ Y) :
    into Q a = Q.square.flip.isoPullback.hom ≫ bcMap C.toSpec a := by
  apply pullback.hom_ext
  · rw [into,pullback.lift_fst,Category.assoc,bcMap_fst]
    exact (Q.square.flip.isoPullback_hom_fst).symm
  · change _ ≫ bcProj C.toSpec Y = _ ≫ bcProj C.toSpec Y
    rw [Category.assoc,bcMap_snd,← Category.assoc]
    unfold into bcProj
    rw [pullback.lift_snd]
    exact congrArg (fun b => b ≫ a.left) Q.square.flip.isoPullback_hom_snd.symm

theorem atPoint_eq (C : Variety k) (r : RatPoint Y) :
    atPoint C r = toBcId C.toSpec ≫ bcMap C.toSpec r := by
  apply pullback.hom_ext
  · rw [atPoint,pullback.lift_fst,Category.assoc,bcMap_fst,toBcId_fst]
  · change _ ≫ bcProj C.toSpec Y = _ ≫ bcProj C.toSpec Y
    rw [Category.assoc,bcMap_snd,← Category.assoc]
    unfold atPoint bcProj toBcId
    rw [pullback.lift_snd,pullback.lift_snd]

variable (C : Variety k) (σ : Spec (.of k) ⟶ C.S) (hσ : σ ≫ C.toSpec = 𝟙 _)
    (P : Grp (Over (Spec (.of k)))) (e : yonedaGrp.obj P ≅ functor C.toSpec σ hσ)

theorem point_comparison :
    pointClass C (universalClass C.toSpec σ hσ P e) = pointClassOf C.toSpec σ hσ P e := by
  funext r
  rw [pointClass,atPoint_eq,← schemePullbackClass_comp,← classOf_hom_app]
  rfl

theorem normalized {T : Over (Spec (.of k))} (B : ofScheme (bc C.toSpec T)) :
    ∃ (a : T ⟶ P.X) (N : ofScheme T.left),
      B = schemePullbackClass (bcMap C.toSpec a) (universalClass C.toSpec σ hσ P e) +
        schemePullbackClass (bcProj C.toSpec T) N := by
  let s := bcSection C.toSpec σ hσ T
  let N := schemePullbackClass s B
  let z := B - schemePullbackClass (bcProj C.toSpec T) N
  have hz : schemePullbackClass s z = 0 := by
    change schemePullbackClassHom s (B - _) = _
    rw [map_sub]
    exact sub_eq_zero.mpr (schemePullbackClass_bcSection_bcProj C.toSpec σ hσ T N).symm
  let a := eltHom C.toSpec σ hσ P e (mkElt C.toSpec σ hσ z hz)
  have ha : schemePullbackClass (bcMap C.toSpec a) (universalClass C.toSpec σ hσ P e) = z := by
    rw [← classOf_hom_app]
    change classOfElt C.toSpec σ hσ (homElt C.toSpec σ hσ P e a) = z
    unfold a
    rw [homElt_eltHom,classOfElt_mkElt]
  refine ⟨a,N,?_⟩
  rw [ha]
  exact (sub_add_cancel _ _).symm

theorem allFamilies (T : Variety k) (Q : Product T C) (B : ofScheme Q.W.S) :
    ∃ (a : Over.mk T.toSpec ⟶ P.X) (N : ofScheme T.S),
      B = schemePullbackClass (into Q a) (universalClass C.toSpec σ hσ P e) +
        schemePullbackClass Q.fst N := by
  let d := Q.square.flip.isoPullback
  obtain ⟨a,N,ha⟩ := normalized C σ hσ P e (T := Over.mk T.toSpec)
    (schemePullbackClass d.inv B)
  have h := congrArg (schemePullbackClass d.hom) ha
  rw [schemePullbackClass_comp,Iso.hom_inv_id,schemePullbackClass_id,
    schemePullbackClass_add,schemePullbackClass_comp,schemePullbackClass_comp] at h
  have hs : d.hom ≫ bcProj C.toSpec (Over.mk T.toSpec) = Q.fst :=
    Q.square.flip.isoPullback_hom_snd
  rw [hs] at h
  refine ⟨a,N,?_⟩
  rw [into_eq]
  exact h

end BCHM.NR.Line
end
