module

public import BCHM.Session2.FoundationsLocalization
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.GenericFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
public import Mathlib.Topology.Semicontinuity.Basic

/-! Purity of the closed fibres of a flat family with generic fibre a curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ComponentDegrees
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {C : Variety U.F} {i : C.S ⟶ X.S}

theorem generic_dim [LocallyOfFiniteType π]
    (pb : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (hd : topologicalKrullDim C.S = 1) :
    topologicalKrullDim (π.fiber (genericPoint U.S)) = 1 := by
  let t := IsLocalRing.closedPoint (U.S.presheaf.stalk (genericPoint U.S))
  have h := congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback pb) t
  change C.toSpec.fiberDimension t = π.fiberDimension (U.S.fromSpecStalk (genericPoint U.S) t) at h
  rw [show U.S.fromSpecStalk (genericPoint U.S) t = genericPoint U.S
    from Scheme.fromSpecStalk_closedPoint] at h
  refine h.symm.trans ?_
  let e : C.toSpec.fiber t ≃ₜ C.S := (C.toSpec.fiberHomeo t).trans
    ((Homeomorph.setCongr (show C.toSpec ⁻¹' {t} = Set.univ from Set.eq_univ_of_forall
      (fun x => Subsingleton.elim (C.toSpec x) t))).trans (Homeomorph.Set.univ _))
  exact e.isHomeomorph.topologicalKrullDim_eq.trans hd

private theorem dim_component {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (h : ∀ z, topologicalKrullDimAt Y z = 1) {W : Set Y} (hW : W ∈ irreducibleComponents Y) :
    topologicalKrullDim W = 1 := by
  have hηW : IsGenericPoint hW.1.genericPoint W :=
    hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
  have honly : ∀ V ∈ irreducibleComponents Y, hW.1.genericPoint ∈ V → V = W := by
    intro V hV hηV
    have hWV : W ⊆ V := hηW ▸ closure_minimal (Set.singleton_subset_iff.mpr hηV)
      (isClosed_of_mem_irreducibleComponents V hV)
    exact (hWV.antisymm (hW.2 hV.1 hWV)).symm
  refine Eq.trans ?_ (h hW.1.genericPoint)
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y f]
  exact le_antisymm
    (le_iSup_of_le W (le_iSup_of_le ⟨hW,hηW.mem⟩ le_rfl))
    (iSup_le fun V => iSup_le fun hV => by rw [honly V hV.1 hV.2])

theorem pure [LocallyOfFiniteType π] [IsDominant π]
    (hl : LowerSemicontinuous π.fiberDimension)
    (pb : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (hd : topologicalKrullDim C.S = 1) (y : U.S) :
    topologicalKrullDim (π.fiber y) ≤ 1 ∧
      Set.range (fun x : genericPointsOne (π.fiber y) =>
        closure ({x.val} : Set (π.fiber y))) = irreducibleComponents (π.fiber y) := by
  have he := generic_dim pb hd
  have hy : π.fiberDimension y ≤ π.fiberDimension (genericPoint U.S) := by
    by_contra! h
    exact (lt_irrefl (π.fiberDimension (genericPoint U.S))) ((genericPoint_specializes y).mem_open
      (hl.isOpen_preimage (π.fiberDimension (genericPoint U.S))) h)
  have hloc (z : π.fiber y) : topologicalKrullDimAt (π.fiber y) z = 1 :=
    (topologicalKrullDimAt_fiber_eq_of_le π y hy z).trans he
  have hft : LocallyOfFiniteType (π.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd π (U.S.fromSpecResidueField y)))
  refine ⟨hy.trans he.le,Set.ext fun W => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact (mem_genericPointsOne_iff.mp x.property).1
  intro hW
  obtain ⟨z,hz⟩ := QuasiSober.sober hW.1 (isClosed_of_mem_irreducibleComponents W hW)
  have hz' : z ∈ genericPointsOne (π.fiber y) := by
    rw [mem_genericPointsOne_iff]
    change closure ({z} : Set (π.fiber y)) ∈ irreducibleComponents (π.fiber y) ∧ _
    rw [hz.def]
    exact ⟨hW,@dim_component (U.S.residueField y) _ _ (π.fiberToSpecResidueField y) hft hloc W hW⟩
  exact ⟨⟨z,hz'⟩,hz.def⟩

end BCHM.Foundations.FlatFamily
end
