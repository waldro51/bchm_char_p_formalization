module

public import BCHM.Session5.Coordinates
import Mathlib.FieldTheory.AlgebraicClosure

/-! A projective parameter space realizing specified algebraic coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
variable {k Ω L : Type u} [Field k] [Field Ω] [Algebra k Ω] [Field L] [Algebra k L]
  {X Y : Variety k}
attribute [local instance] Variety.scalars

def fieldPoint (e : X.F →ₐ[k] L) : Spec (.of L) ⟶ X.S :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)

theorem fieldPoint_apply (e : X.F →ₐ[k] L) (x : Spec (.of L)) :
    fieldPoint e x = genericPoint X.S := by
  rw [fieldPoint,Scheme.Hom.comp_apply,show Spec.map (CommRingCat.ofHom e.toRingHom) x =
    IsLocalRing.closedPoint X.F from Subsingleton.elim (α := PrimeSpectrum X.F) _ _]
  exact Scheme.fromSpecStalk_closedPoint

theorem fieldPoint_comp {d : Y.S ⟶ X.S} {i : X.F →ₐ[k] Y.F}
    (a : Y.F →ₐ[k] L) (hi : FieldMap d i) : fieldPoint a ≫ d = fieldPoint (a.comp i) := by
  unfold fieldPoint
  rw [Category.assoc,hi,← Category.assoc,← Spec.map_comp]
  rfl

theorem pointProjects (δ : Spec (.of L) ⟶ Y.S) (hδ : DenseRange δ)
    (d : Y.S ⟶ X.S) (hd : d ≫ X.toSpec = Y.toSpec)
    (e : X.F →ₐ[k] L) (he : δ ≫ d = fieldPoint e) :
    ∃ (a : Y.F →ₐ[k] L) (i : X.F →ₐ[k] Y.F), fieldPoint a = δ ∧
      FieldMap d i ∧ a.comp i = e := by
  let z := IsLocalRing.closedPoint L
  have hz : δ z = genericPoint Y.S := by
    apply Inseparable.eq
    apply Specializes.antisymm _ (genericPoint_specializes _)
    apply specializes_iff_mem_closure.mpr
    refine closure_minimal (s := Set.range δ) ?_ isClosed_closure (hδ _)
    rintro _ ⟨x,rfl⟩
    rw [show x = z from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨r,hr⟩ := pointFromStalk δ hz
  have hs : DenseRange d := by
    intro x
    apply (genericPoint_specializes x).mem_closed isClosed_closure
    exact subset_closure ⟨δ z,(congrArg (fun g : Spec (.of L) ⟶ X.S => g z) he).trans
      (fieldPoint_apply e z)⟩
  obtain ⟨i,hi⟩ := genericFieldMap hd hs
  have hc : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom r =
      CommRingCat.ofHom e.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp,Category.assoc,← hi,← Category.assoc,hr,he]
    rfl
  have h (t : X.F) : r (i t) = e t :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) t
  let a : Y.F →ₐ[k] L := {
    toRingHom := r
    commutes' := fun t => by
      change r (algebraMap k Y.F t) = _
      rw [← i.commutes,h,e.commutes] }
  exact ⟨a,i,hr,hi,AlgHom.ext h⟩

theorem algebraicParameterModel (e : X.F →ₐ[k] Ω) {n : ℕ} (s : ULift.{u} (Fin n) → Ω)
    (hs : ∀ i, IsAlgebraic e.fieldRange (s i)) :
    ∃ (Y : Variety k) (d : Y.S ⟶ X.S) (a : Y.F →ₐ[k] Ω) (i : X.F →ₐ[k] Y.F),
      ProjectiveOver d ∧ FieldMap d i ∧ a.comp i = e ∧
      (∀ z ∈ a.fieldRange, IsAlgebraic e.fieldRange z) ∧ ∀ t, s t ∈ a.fieldRange := by
  let A := (algebraicClosure e.fieldRange Ω).restrictScalars k
  let c : X.F →ₐ[k] A := e.codRestrict A.toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A := Ω)
      (⟨e x,AlgHom.mem_fieldRange.mpr ⟨x,rfl⟩⟩ : e.fieldRange))
  let t : ULift.{u} (Fin n) → A := fun i => ⟨s i,mem_algebraicClosure_iff.mpr (hs i)⟩
  obtain ⟨Y,d,δ,hd,hδ,he,hc⟩ :=
    coordinateModel (U := X) A.val.toRingHom (fieldPoint c) n t
  obtain ⟨b,i,hb,hi,h⟩ := pointProjects δ hδ d hd.2 c he
  let a := A.val.comp b
  refine ⟨Y,d,a,i,hd,hi,?_,?_,?_⟩
  · rw [show a.comp i = A.val.comp (b.comp i) from rfl,h]
    rfl
  · rintro _ ⟨x,rfl⟩
    exact mem_algebraicClosure_iff.mp (b x).property
  · intro j
    apply AlgHom.mem_fieldRange.mpr
    apply hc Y.F a.toRingHom (Y.S.fromSpecStalk (genericPoint Y.S)) _ j
    rw [← hb,fieldPoint,← Category.assoc,← Spec.map_comp]
    rfl

end BCHM.NR
end
