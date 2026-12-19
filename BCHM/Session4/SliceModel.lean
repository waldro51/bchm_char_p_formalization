module

public import BCHM.Session4.Slice
public import BCHM.Session4.ExDimension
public import BCHM.Session4.SliceDegree
public import BCHM.Session5.TrivialClosed
public import BCHM.Session5.MovNef
public import BCHM.Session1.Linear
public import BCHM.Applications
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Slice
open Session1 NV
variable {k : Type u} [Field k] {X Y W U : Variety k} {π : X.S ⟶ U.S}

theorem lowerDim {a b : X.S} (hne : a ≠ b) : 1 ≤ topologicalKrullDim X.S := by
  obtain ⟨d,hd⟩ := dimensionNatural X
  cases d with
  | zero =>
    have := pointSubsingleton (U := X) (by rw [BPF.PointBase,hd,Nat.cast_zero])
    exact (hne (Subsingleton.elim _ _)).elim
  | succ d => rw [hd]; exact_mod_cast Nat.succ_pos d

theorem curveDim (C : Curve X) :
    topologicalKrullDim (closure ({C.f (genericPoint C.T.S)} : Set X.S)) = 1 := by
  have := X.quasiProjective.isSeparated
  have hp : ProjectiveOver C.f :=
    ⟨IsProjectiveMorphism.of_comp _ X.toSpec (by rw [C.overK]; exact C.proper),C.overK⟩
  obtain ⟨V,j,q,hj,hij,he,hs⟩ := NV.closedImage hp
  have hd : topologicalKrullDim V.S = 1 := by
    have := isProper_of_isProjectiveMorphism _ (projectiveOnImage hj he hp).1
    obtain ⟨u,v,hu⟩ := C.nonconstant
    rw [← he] at hu
    exact le_antisymm ((Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      q q.continuous hs (Or.inl q.isClosedMap.specializingMap)).trans C.dim.le)
      (lowerDim (a := q u) (b := q v) (fun h => hu (congrArg j h)))
  have hr : Set.range j = closure ({C.f (genericPoint C.T.S)} : Set X.S) := by
    rw [← he]
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_range_self (q _))) j.isClosedEmbedding.isClosed_range)
    rintro _ ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := hs x
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes u).map (q ≫ j).continuous)
  exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).isHomeomorph.topologicalKrullDim_eq.symm.trans hd

/-- Normalize the surface given by the immediate generization, then take
its Stein factor over the original base. Both selected fibres are retained. -/
theorem model [IsAlgClosed k] (hπ : ProjectiveOver π) [Flat π]
    (C : Curve X) (hc : C.Vertical π) {z : U.S} (hz : IsClosed ({z} : Set U.S))
    (hne : π (C.f (genericPoint C.T.S)) ≠ z) :
    ∃ (W Y : Variety k) (a : W.S ⟶ X.S) (f : W.S ⟶ Y.S) (q : Y.S ⟶ U.S),
      IsNormal W.S ∧ ProjectiveOver a ∧ Contraction f ∧ AlgebraicGeometry.IsFinite q ∧
      a ≫ π = f ≫ q ∧ topologicalKrullDim W.S = 2 ∧ topologicalKrullDim Y.S = 1 ∧
      C.f (genericPoint C.T.S) ∈ Set.range a ∧ z ∈ Set.range q := by
  let x := C.f (genericPoint C.T.S)
  have hx : IsClosed ({π x} : Set U.S) := by
    have := C.T.compact
    obtain ⟨t,_,ht⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C.T.S))
    rw [show π x = π (C.f t) from hc _ _]
    exact NR.closedImage π hπ.2 _ (NR.closedImage C.f C.overK t ht)
  obtain ⟨w,hstep,hw,hd⟩ := horizontalStep (π := π) hx hz hne
  obtain ⟨T,j,hj,hi,he⟩ := NV.pointClosure w
  obtain ⟨W,n,hw',_⟩ := Resolution.normalization T
  have := isProper_of_isProjectiveMorphism n.f n.projective.1
  let a := n.f ≫ j
  have ha : ProjectiveOver a := ⟨IsProjectiveMorphism.comp n.projective.1 hj.1,
    by rw [show a = n.f ≫ j from rfl,Category.assoc,hj.2,n.projective.2]⟩
  have hr : Set.range a = closure {w} := by
    rw [show a = n.f ≫ j from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      (Resolution.surjective n).range_eq,Set.image_univ,he]
  have hW : topologicalKrullDim W.S = 2 := by
    rw [dimensionOfModification n,
      (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq,dimStep hstep]
    change topologicalKrullDim (closure ({C.f (genericPoint C.T.S)} : Set X.S)) + 1 = 2
    rw [curveDim]; norm_num
  have hp : ProjectiveOver (a ≫ π) :=
    ⟨IsProjectiveMorphism.comp ha.1 hπ.1,by rw [Category.assoc,hπ.2,ha.2]⟩
  obtain ⟨Y,f,q,hf,hq,hfin,heq⟩ := Applications.projectiveStein _ hp hw'
  have hq' : Set.range q = closure {π w} := by
    have ee : Set.range q = Set.range (a ≫ π) := by
      rw [← heq,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,hf.2.2.1.range_eq,Set.image_univ]
    have := isProper_of_isProjectiveMorphism _ hp.1
    rw [ee]
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (a ≫ π).isClosedMap.isClosed_range)
    · rintro _ ⟨t,rfl⟩
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr
        (hr.le (Set.mem_range_self t))).map π.continuous)
    · obtain ⟨t,ht⟩ := hr.ge (subset_closure (Set.mem_singleton w))
      exact ⟨t,congrArg π ht⟩
  have hx' : x ∈ Set.range a := hr.ge hstep.1.mem_closure
  have hz' : z ∈ Set.range q := hq'.ge hw.mem_closure
  refine ⟨W,Y,a,f,q,hw',ha,hf,hfin,heq.symm,hW,le_antisymm ?_ ?_,hx',hz'⟩
  · have h := dimClosure hq 0 (fun y => by
      rw [Nat.cast_zero]; exact topologicalKrullDim_zero_of_discreteTopology _) (genericPoint Y.S)
    rw [genericPoint_closure,topologicalKrullDim_univ,Nat.cast_zero,zero_add] at h
    exact h.trans ((Topology.IsEmbedding.inclusion (closure_minimal
      (Set.singleton_subset_iff.mpr (hq'.le (Set.mem_range_self _)))
        isClosed_closure)).isInducing.topologicalKrullDim_le.trans hd)
  · obtain ⟨u,hu⟩ := hx'
    obtain ⟨v,hv⟩ := hz'
    apply lowerDim (a := f u) (b := v)
    intro e
    apply hne
    change π x = z
    rw [← hu,← Scheme.Hom.comp_apply,← heq,Scheme.Hom.comp_apply,e,hv]

end BCHM.Session4.Slice
end
end
