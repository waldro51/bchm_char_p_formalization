module

public import BCHM.Types.BasePointFree
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U : Variety k}

theorem finiteTypeStructure (X : Variety k) : LocallyOfFiniteType X.toSpec := by
  obtain ⟨n, i, hi, _, he⟩ := X.quasiProjective
  rw [← he]
  infer_instance

theorem pointSubsingleton (h : BPF.PointBase U) : Subsingleton U.S := by
  have : IsLocallyArtinian U.S := IsLocallyArtinian.of_topologicalKrullDim_le_zero
    (show topologicalKrullDim U.S = 0 from h).le
  exact ⟨fun x y => (genericPoint_specializes x).eq.symm.trans
    (genericPoint_specializes y).eq⟩

theorem projectiveOfPoint {π : X.S ⟶ U.S} (hp : ProjectiveOver π)
    (ha : IsAffine U.S) (hu : BPF.PointBase U) : IsHProjective X.toSpec := by
  have := finiteTypeStructure U
  have : QuasiCompact U.toSpec := by infer_instance
  have := isFinite_of_finiteType_of_dimension_zero k U.toSpec hu
  have : IsProper π := isProper_of_isProjectiveMorphism _ hp.1
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨X.quasiProjective, by rw [← hp.2]; infer_instance⟩

theorem dimensionNatural (X : Variety k) : ∃ n : ℕ, topologicalKrullDim X.S = n := by
  have := finiteTypeStructure X
  let x := genericPoint X.S
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  let : FinTrdeg k (X.S.residueField x) := residueField_finTrdeg k X.toSpec x
  have ht : topologicalKrullDim X.S ≠ ⊤ := by
    rw [topologicalKrullDim_eq_trdeg_residueField k X.S X.toSpec x (genericPoint_spec _)]
    exact fun he => (Cardinal.toENat_ne_top.mpr (trdeg_lt_aleph0 k _))
      (WithBot.coe_injective he)
  exact ⟨_, eq_natCast_unbotD_toNat (fun h =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty X.S).mp h).false x) ht⟩

theorem dimensionAt (X : Variety k) (x : X.S) :
    topologicalKrullDim X.S =
      topologicalKrullDim (closure ({x} : Set X.S)) + (Order.coheight x : WithBot ℕ∞) := by
  have := finiteTypeStructure X
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
    topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec x,
    ringKrullDim_stalk_eq_coheight]

theorem dimReduced {T : Scheme.{u}} (C : Closeds T) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme =
      topologicalKrullDim (C : Set T) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  have e : Set.range i = C := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr e)).isHomeomorph.topologicalKrullDim_eq

open Stacks.AlgebraicGeometry.LimitFibreDimensionBound in
theorem dimClosure {π : X.S ⟶ U.S} (hp : ProjectiveOver π) (d : ℕ)
    (h : ∀ y : U.S, topologicalKrullDim (π.fiber y) ≤ d) (x : X.S) :
    topologicalKrullDim (closure ({x} : Set X.S)) ≤
      d + topologicalKrullDim (closure ({π x} : Set U.S)) := by
  have := finiteTypeStructure X
  have := finiteTypeStructure U
  let C := Closeds.closure ({x} : Set X.S)
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  let g := i ≫ π
  let z : I.subscheme := ⟨x, subset_closure (Set.mem_singleton x)⟩
  have : IrreducibleSpace I.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := x)).closure
  have hd := topologicalKrullDim_le_fiber_add_imageClosure k (i ≫ X.toSpec) U.toSpec g
    (by dsimp [g]; rw [Category.assoc, hp.2]) z
  rw [dimReduced] at hd
  refine (dimReduced C).symm.le.trans (hd.trans (add_le_add ?_ ?_))
  · refine (fiberDimensionAt_le_of_isClosedImmersion i π g rfl z).trans ?_
    exact topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le π h (i z)
  · refine (Topology.IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w, rfl⟩
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr (show i w ∈ closure {x} from w.property)).map π.continuous)

theorem imageCodim {π : X.S ⟶ U.S} (hp : ProjectiveOver π) (d : ℕ)
    (hd : topologicalKrullDim X.S = topologicalKrullDim U.S + d)
    (h : ∀ y : U.S, topologicalKrullDim (π.fiber y) ≤ d) (E : Prime X) :
    Order.coheight (π E.val) ≤ 1 := by
  let y := π E.val
  obtain ⟨n, hn⟩ := dimensionNatural U
  have ht : topologicalKrullDim (closure ({y} : Set U.S)) ≠ ⊤ := by
    apply ne_of_lt
    exact Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hn.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _)))
  have hb : topologicalKrullDim (closure ({y} : Set U.S)) ≠ ⊥ := fun he =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨y, subset_closure (Set.mem_singleton _)⟩
  let m := (topologicalKrullDim (closure ({y} : Set U.S))).unbotD 0
  have he : topologicalKrullDim (closure ({y} : Set U.S)) = (m.toNat : WithBot ℕ∞) :=
    eq_natCast_unbotD_toNat hb ht
  have hh : (m.toNat : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) + d ≤
      (m.toNat : WithBot ℕ∞) + 1 + d := by
    rw [← he, ← dimensionAt U y, ← hd, dimensionAt X E.val, E.property, WithBot.coe_one,
      add_right_comm, add_comm _ (d : WithBot ℕ∞)]
    exact add_le_add (dimClosure hp d h E.val) le_rfl
  have hh' : (m.toNat : ℕ∞) + Order.coheight y + d ≤ (m.toNat : ℕ∞) + 1 + d := by
    exact_mod_cast hh
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp hh')

end BCHM.Session4
end
end
