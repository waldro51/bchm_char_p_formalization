module

public import BCHM.Session5.Avoid
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Finiteness over a pair of points in a relative product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace BCHM.NR
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U W : Variety k}

theorem finitePairInProduct {f : X.S ⟶ U.S} (hf : f ≫ U.toSpec = X.toSpec)
    (g : Y.S ⟶ U.S) (x : X.S) (hx : IsClosed ({x} : Set X.S))
    {S : Set Y.S} (hs : S.Finite) :
    ((pullback.fst f g ⁻¹' {x}) ∩ (pullback.snd f g ⁻¹' S)).Finite := by
  have := varietyFiniteType X
  let r := X.S.fromSpecResidueField x
  have : IsIso (r ≫ X.toSpec) := by
    rw [show r ≫ X.toSpec = _ from (SpecMap_residueFieldIsoBase_inv X.toSpec x hx).symm]
    infer_instance
  have : LocallyQuasiFinite ((r ≫ f) ≫ U.toSpec) := by
    rw [Category.assoc,hf]
    infer_instance
  have hq := LocallyQuasiFinite.of_comp (r ≫ f) U.toSpec
  have hqc : QuasiCompact (r ≫ f) := quasiCompact_of_compactSpace _
  let p := pullback.fst f g
  let q := pullback.snd f g
  let i := pullback.snd r p
  have h := (IsPullback.of_hasPullback r p).paste_vert (IsPullback.of_hasPullback f g)
  have : LocallyQuasiFinite (i ≫ q) := MorphismProperty.of_isPullback h hq
  have : QuasiCompact (i ≫ q) := MorphismProperty.of_isPullback h hqc
  refine (((i ≫ q).finite_preimage hs).image i).subset ?_
  rintro z ⟨hz,hy⟩
  have hr : r (genericPoint _) = p z := (Scheme.fromSpecResidueField_apply x _).trans
    (show p z = x from hz).symm
  obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := r) (g := p) (genericPoint _) z hr
  refine ⟨w,?_,hw⟩
  change q (i w) ∈ S
  rw [show i w = z from hw]
  exact hy

theorem finitePair {f : X.S ⟶ U.S} {g : Y.S ⟶ U.S}
    (hf : f ≫ U.toSpec = X.toSpec) {a : W.S ⟶ X.S} {b : W.S ⟶ Y.S}
    (e : a ≫ f = b ≫ g) (hi : AlgebraicGeometry.IsFinite (pullback.lift a b e))
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (y : Y.S) :
    ((a ⁻¹' {x}) ∩ (b ⁻¹' {y})).Finite := by
  let i := pullback.lift a b e
  have : AlgebraicGeometry.IsFinite i := hi
  refine (i.finite_preimage (finitePairInProduct hf g x hx (Set.finite_singleton y))).subset ?_
  rintro z ⟨hz,hy⟩
  change (i ≫ pullback.fst f g) z = x ∧ (i ≫ pullback.snd f g) z = y
  unfold i
  rw [pullback.lift_fst,pullback.lift_snd]
  exact ⟨hz,hy⟩

end BCHM.NR
end
