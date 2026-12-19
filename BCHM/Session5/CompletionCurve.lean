module

public import BCHM.Session5.CompletionDegree
import BCHM.Session5.NullParameters
import BCHM.Session3.OpenModel
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.KrullDimension.Basic

/-! Complete a nonsingular parameter curve without changing its open part. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Completion
open NV
variable {k : Type u} [Field k] {T C : Variety k}

theorem regularCurve (hn : IsNormal C.S) (hd : topologicalKrullDim C.S = 1) : Regular C := by
  intro x
  let R := C.S.presheaf.stalk x
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk] at hd
  have h := (le_iSup (fun y : C.S => ringKrullDim (C.S.presheaf.stalk y)) x).trans hd.le
  have hdim : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by rw [Nat.cast_one]; exact h)
  have : Ring.DimensionLEOne R :=
    ⟨fun {_} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim _⟩
  have : IsDedekindRing R :=
    { (inferInstance : IsNoetherianRing R), (inferInstance : Ring.DimensionLEOne R),
      (hn.stalk_normal x) with }
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing R

theorem compactCurve (ht : Regular T) (hd : topologicalKrullDim T.S = 1) :
    ∃ (C : Variety k) (i : T.S ⟶ C.S), Regular C ∧ topologicalKrullDim C.S = 1 ∧
      IsHProjective C.toSpec ∧ IsOpenImmersion i ∧ i ≫ C.toSpec = T.toSpec := by
  obtain ⟨V,j,hp,hj,hk⟩ := Null.compactify T
  obtain ⟨C,a,hn,hf⟩ := Resolution.normalization V
  obtain ⟨i,hi,he⟩ := Session3.Open.lift_normalization j (normalOfRegular ht) a
  have : IsHProjective C.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have hC : topologicalKrullDim C.S = 1 := by
    have := NR.varietyFiniteType C
    have h := topologicalKrullDim_eq_of_isOpen k _ C.toSpec _ i.opensRange.isOpen
      (show (i.opensRange : Set C.S).Nonempty from Set.range_nonempty i)
    exact h.trans (i.isoOpensRange.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans hd)
  exact ⟨C,i,regularCurve hn hC,hC,this,hi,by rw [← a.projective.2,← Category.assoc,he,hk]⟩

end BCHM.NR.Completion
end
