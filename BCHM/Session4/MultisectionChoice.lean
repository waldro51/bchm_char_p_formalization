module

public import BCHM.Session4.MultisectionComparison
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal

/-! The generic point of a closed multisection admits a diagonal
lift to a component dominating the source. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {C Z U T : Scheme.{u}}

theorem properOntoOfGeneric [IrreducibleSpace Z] (f : C ⟶ Z) [IsProper f]
    (h : genericPoint Z ∈ Set.range f) : Function.Surjective f :=
  fun y => (genericPoint_specializes y).mem_closed f.isClosedMap.isClosed_range h

theorem closureScheme (x : C) :
    ∃ (T : Scheme.{u}) (_ : IsIntegral T) (j : T ⟶ C),
      IsClosedImmersion j ∧ Set.range j = closure {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set C))
  let i := I.subschemeι
  have e : Set.range i = closure {x} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  exact ⟨_,isIntegral_of_irreducibleSpace_of_isReduced _,i,inferInstance,e⟩

/-- A closed point of the generic fibre gives a closed integral
multisection with a zero-dimensional generic fibre. -/
theorem closedMultisection [IrreducibleSpace Z] (f : C ⟶ Z) [IsProper f]
    (hs : Function.Surjective f) :
    ∃ (T : Scheme.{u}) (_ : IsIntegral T) (i : T ⟶ C),
      IsClosedImmersion i ∧ Function.Surjective (i ≫ f) ∧
      Subsingleton ((i ≫ f).fiber (genericPoint Z)) := by
  let z := genericPoint Z
  obtain ⟨y,hy⟩ := hs z
  have hne : Nonempty (f.fiber z) := ⟨(f.fiberHomeo z).symm ⟨y,hy⟩⟩
  obtain ⟨a,_,ha⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := f.fiber z)) isOpen_univ.isLocallyClosed
  let w := f.fiberι z a
  have hw : f w = z := (f.fiberHomeo z a).property
  obtain ⟨T,hT,i,hi,he⟩ := closureScheme w
  have hs' : Function.Surjective (i ≫ f) := by
    obtain ⟨x,hx⟩ : w ∈ Set.range i := by rw [he]; exact subset_closure rfl
    exact properOntoOfGeneric _ ⟨x,by rw [Scheme.Hom.comp_apply,hx,hw]⟩
  have h (x : (i ≫ f).fiber z) : i ((i ≫ f).fiberι z x) = w := by
    let t := (i ≫ f).fiberι z x
    have ht : f (i t) = z := ((i ≫ f).fiberHomeo z x).property
    obtain ⟨b,hb⟩ : i t ∈ Set.range (f.fiberι z) := by rw [f.range_fiberι]; exact ht
    have hspec : a ⤳ b := by
      rw [← (f.fiberι z).isEmbedding.isInducing.specializes_iff,hb]
      exact specializes_iff_mem_closure.mpr (he ▸ Set.mem_range_self t)
    have e : b = a := hspec.mem_closed (mem_closedPoints_iff.mp ha) rfl
    exact hb.symm.trans (congrArg (f.fiberι z) e)
  exact ⟨T,hT,i,hi,hs',⟨fun x y => ((i ≫ f).fiberι z).isEmbedding.injective
    (i.isClosedEmbedding.injective ((h x).trans (h y).symm))⟩⟩

theorem dimOfMultisection [IsIntegral T] [IsIntegral Z]
    (b : Z ⟶ Spec (.of k)) [LocallyOfFiniteType b] (q : T ⟶ Z) [LocallyOfFiniteType q]
    (hs : Function.Surjective q) (hd : Subsingleton (q.fiber (genericPoint Z))) :
    topologicalKrullDim T ≤ topologicalKrullDim Z := by
  let t := genericPoint T
  have he : q t = genericPoint Z := genericImage q hs
  have : Subsingleton (q.fiber (q t)) := by rwa [he]
  have h := topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target k (q ≫ b) b q rfl t
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k T (q ≫ b) t,
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Z b (q t)]
  have : Nonempty (q.fiber (q t)) := ⟨q.asFiber t⟩
  refine h.trans ?_
  simpa only [topologicalKrullDim_eq_zero_of_subsingleton,zero_add] using
    (add_le_add (topologicalKrullDimAt_le_topologicalKrullDim (q.asFiber t))
      (le_refl (topologicalKrullDimAt Z (q t))))

theorem flatAtGeneric [IsIntegral Z] (u : U ⟶ Z)
    (h : ∀ x : U, u x = genericPoint Z) : Flat u := by
  refine Flat.of_stalkMap u fun x => ?_
  have hh (z : Z) (hz : z = genericPoint Z)
      (φ : Z.presheaf.stalk z ⟶ U.presheaf.stalk x) : φ.hom.Flat := by
    subst z
    let a : Z.functionField →+* U.presheaf.stalk x := φ.hom
    let := a.toAlgebra
    exact (show Module.Flat Z.functionField (U.presheaf.stalk x) from inferInstance)
  exact hh (u x) (h x) (u.stalkMap x)

def multisectionDiagonal (f : C ⟶ Z) (i : T ⟶ C) : T ⟶ pullback f (i ≫ f) :=
  pullback.lift i (𝟙 T) (by rw [Category.id_comp])

theorem diagonalComponent [IsIntegral C] [IsIntegral Z] [IsIntegral T]
    (f : C ⟶ Z) (i : T ⟶ C) (hi : Function.Surjective (i ≫ f)) :
    ∃ x : (pullback f (i ≫ f) : Scheme.{u}), pullback.fst f (i ≫ f) x = genericPoint C ∧
      x ⤳ multisectionDiagonal f i (genericPoint T) := by
  let t := genericPoint T
  let K := Spec (T.residueField t)
  let u : K ⟶ T := T.fromSpecResidueField t
  let h := u ≫ i ≫ f
  have hu (x : K) : u x = t := Scheme.fromSpecResidueField_apply _ _
  have hh : Flat h := by
    refine flatAtGeneric h fun x => ?_
    change (i ≫ f) (u x) = _
    rw [hu,genericImage (i ≫ f) hi]
  let a : K ⟶ pullback f h := pullback.lift (u ≫ i) (𝟙 K)
    (by rw [Category.id_comp,Category.assoc])
  let b : pullback f h ⟶ pullback f (i ≫ f) :=
    pullback.lift (pullback.fst f h) (pullback.snd f h ≫ u)
      (by rw [Category.assoc]; exact pullback.condition)
  have hb : b ≫ pullback.fst f (i ≫ f) = pullback.fst f h := pullback.lift_fst _ _ _
  have hab : a ≫ b = u ≫ multisectionDiagonal f i := by
    apply pullback.hom_ext
    · simp [a,b,multisectionDiagonal]
    · simp [a,b,multisectionDiagonal]
  let y := genericPoint K
  obtain ⟨w,hw,he⟩ := Flat.generalizingMap (pullback.fst f h)
    (genericPoint_specializes (pullback.fst f h (a y)))
  refine ⟨b w,?_,?_⟩
  · rw [← Scheme.Hom.comp_apply,hb]
    exact he
  · have hb' : b (a y) = multisectionDiagonal f i t := by
      rw [← Scheme.Hom.comp_apply,hab,Scheme.Hom.comp_apply,hu]
    exact hb' ▸ hw.map b.continuous

end BCHM.BPF
end
