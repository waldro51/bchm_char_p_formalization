module

public import BCHM.Session5.ChainChart
public import BCHM.Session5.Separating
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.AlgebraicClosure

/-! Generic points of the fibre square in a large algebraically closed field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {W Y : Variety k}
attribute [local instance] Variety.scalars

private theorem large (K : Type u) [Field K] [Algebra k K] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E), IsAlgClosed E ∧
      Universal k E ∧ Nonempty (K →ₐ[k] E) := by
  let A := MvPolynomial ℕ K
  let B := FractionRing A
  let E := AlgebraicClosure B
  have hi := (MvPolynomial.algebraicIndependent_X ℕ K).map'
    (f := IsScalarTower.toAlgHom K A B) (IsFractionRing.injective A B)
  have hj := hi.map' (f := IsScalarTower.toAlgHom K B E) (algebraMap B E).injective
  have h := hj.restrictScalars (algebraMap k K).injective
  exact ⟨E,inferInstance,inferInstance,inferInstance,
    fun n => ⟨_,h.comp (Fin.val : Fin n → ℕ) Fin.val_injective⟩,
    ⟨IsScalarTower.toAlgHom k K E⟩⟩

private theorem asPoint (d : Spec (.of Ω) ⟶ W.S)
    (hd : d ≫ W.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hη : d (IsLocalRing.closedPoint Ω) = genericPoint W.S) :
    ∃ x : W.F →ₐ[k] Ω, fieldPoint x = d := by
  obtain ⟨r,hr⟩ := pointFromStalk d hη
  have h : CommRingCat.ofHom (algebraMap k W.F) ≫ CommRingCat.ofHom r =
      CommRingCat.ofHom (algebraMap k Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp,← genericScalars,← Category.assoc,hr,hd]
  exact ⟨{toRingHom := r,commutes' := fun t =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) t},hr⟩

theorem genericPair (g : W.S ⟶ Y.S) (hg : g ≫ Y.toSpec = W.toSpec) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E), IsAlgClosed E ∧ Universal k E ∧
      ∃ (x z : W.F →ₐ[k] E) (h : fieldPoint x ≫ g = fieldPoint z ≫ g),
        pullback.lift (fieldPoint x) (fieldPoint z) h (IsLocalRing.closedPoint E) ∈
          genericPoints (pullback g g : Scheme.{u}) := by
  let P : Scheme.{u} := pullback g g
  let a := pullback.fst g g
  let b := pullback.snd g g
  let w := genericPoint W.S
  obtain ⟨q,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := g) w w rfl
  let p := (isIrreducible_irreducibleComponent (x := q)).genericPoint
  have hp : IsGenericPoint p (irreducibleComponent q) :=
    isIrreducible_irreducibleComponent.isGenericPoint_genericPoint isClosed_irreducibleComponent
  have hs := hp.specializes (mem_irreducibleComponent (x := q))
  have hh (l : P ⟶ W.S) (hl : l q = w) : l p = w :=
    Inseparable.eq (Specializes.antisymm (hl ▸ hs.map l.continuous) (genericPoint_specializes _))
  let r := P.fromSpecResidueField p
  obtain ⟨t,ht⟩ := Spec.map_surjective (r ≫ a ≫ W.toSpec)
  let K : Type u := P.residueField p
  let : Algebra k K := t.hom.toAlgebra
  obtain ⟨E,hE,he,hac,hU,⟨j⟩⟩ := large (k := k) K
  let d := Spec.map (CommRingCat.ofHom j.toRingHom) ≫ r
  have hd : d (IsLocalRing.closedPoint E) = p := Scheme.fromSpecResidueField_apply p _
  have hK : (d ≫ a) ≫ W.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k E)) := by
    unfold d
    rw [Category.assoc,Category.assoc,← ht,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => j.commutes c)
  have hK' : (d ≫ b) ≫ W.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k E)) := by
    rw [← hK,← hg,Category.assoc d b,Category.assoc d a,← Category.assoc b,← Category.assoc a,
      show a ≫ g = b ≫ g from pullback.condition]
  obtain ⟨x,hx⟩ := asPoint (d ≫ a) hK ((congrArg a hd).trans (hh a h₁))
  obtain ⟨z,hz⟩ := asPoint (d ≫ b) hK' ((congrArg b hd).trans (hh b h₂))
  have e : fieldPoint x ≫ g = fieldPoint z ≫ g := by
    rw [hx,hz,Category.assoc d a,Category.assoc d b,show a ≫ g = b ≫ g from pullback.condition]
  have hh' : pullback.lift (fieldPoint x) (fieldPoint z) e = d :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans hx) ((pullback.lift_snd _ _ _).trans hz)
  refine ⟨E,hE,he,hac,hU,x,z,e,?_⟩
  rw [hh',hd]
  change closure ({p} : Set P) ∈ irreducibleComponents P
  rw [hp]
  exact irreducibleComponent_mem_irreducibleComponents _

end BCHM.NR.Links
end
