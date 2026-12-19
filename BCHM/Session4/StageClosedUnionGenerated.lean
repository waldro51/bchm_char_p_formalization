module

public import BCHM.Session4.StageBranchGeneration

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BPF
open Scheme.IdealSheafData
variable {X Y T R : Scheme.{u}}
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace PatchSection
variable {P : Line X} {Q : Line Y} {i : R ⟶ X} {g : R ⟶ Y} {p n : ℕ}

theorem NonzeroAt.generization {s : PatchSection P i n} {x y : R}
    (h : s.NonzeroAt y) (hs : x ⤳ y) : s.NonzeroAt x := by
  obtain ⟨j,hj,hu⟩ := h
  have hy' : y ∈ R.basicOpen (s.coeff j) :=
    (R.mem_basicOpen (s.coeff j) y ⟨trivial,hj⟩).mpr hu
  have hx' := hs.mem_open (R.basicOpen (s.coeff j)).isOpen hy'
  have hx := R.basicOpen_le (s.coeff j) hx'
  exact ⟨j,hx.2,(R.mem_basicOpen _ _ hx).mp hx'⟩

theorem closedUnionGenerated [IsLocallyNoetherian X] [CompactSpace X]
    [IsLocallyNoetherian Y] [CompactSpace Y]
    [IsReduced R] [IsProper i] [IsProper g]
    (hp : p.Prime) (hx : IsInCharacteristic X p) (hy : IsInCharacteristic Y p)
    (A B : Closeds X) (hi : Set.range i = (B : Set X)) (hci : ConnectedOver i Set.univ)
    (hQ : Q.Extendible)
    (C : BranchComparison (P.pull i) (Q.pull g))
    (E : BranchComparison (Q.pull g) (P.pull i))
    (hCE : ∀ j l y hj hl, C.ratio j l y hj hl * E.ratio l j y hl hj = 1)
    (hc : ConnectedOver g (i ⁻¹' (A : Set X)))
    (hn : 0 < n) (hgen : Generates P (vanishingIdeal A).subschemeι n ⊤) :
    ∃ m : ℕ, 0 < m ∧ Generates P (vanishingIdeal (A ⊔ B)).subschemeι m ⊤ := by
  rw [vanishingIdeal_sup]
  let I := vanishingIdeal A
  let J := vanishingIdeal B
  have hI : Set.range I.subschemeι = (A : Set X) := range_subschemeι_vanishingIdeal _
  have hJ : Set.range J.subschemeι = (B : Set X) := range_subschemeι_vanishingIdeal _
  obtain ⟨d,hd⟩ := liftReduced J.subschemeι i (by rw [hi,hJ])
  have : IsProper (d ≫ J.subschemeι) := by rw [hd]; infer_instance
  have := IsProper.of_comp d J.subschemeι
  have hsur : Function.Surjective d := by
    intro y
    obtain ⟨x,h⟩ := (show Set.range J.subschemeι ⊆ Set.range i by rw [hJ,hi])
      (Set.mem_range_self y)
    refine ⟨x,J.subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hd,h]
  have hconn : ConnectedOver d Set.univ := by
    have hsq : IsPullback (𝟙 R) d i J.subschemeι :=
      IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp,hd]⟩
    exact hci.baseChange hsq
  let F : Closeds R := ⟨i ⁻¹' (A : Set X), A.isClosed.preimage i.continuous⟩
  let H := vanishingIdeal F
  let a := H.subschemeι
  have ha : Set.range a = i ⁻¹' (A : Set X) := range_subschemeι_vanishingIdeal _
  have hcn : ConnectedOver g (Set.range a) := by rwa [ha]
  have hrange : Set.range (a ≫ i) = (A : Set X) ∩ B := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,ha,Set.image_preimage_eq_inter_range,hi]
  obtain ⟨j,hj⟩ := liftReduced I.subschemeι (a ≫ i) (by rw [hrange,hI]; exact Set.inter_subset_left)
  have hB : Set.range (I ⊔ J).subschemeι = (A : Set X) ∩ B := by
    rw [range_subschemeι,support_sup]
    change (I.support : Set X) ∩ J.support = _
    rw [← range_subschemeι,← range_subschemeι,hI,hJ]
  obtain ⟨b,hb⟩ := liftReduced (I ⊔ J).subschemeι (a ≫ i) (by rw [hB,hrange])
  have hbs : Function.Surjective b := by
    intro y
    obtain ⟨x,h⟩ := (show Set.range (I ⊔ J).subschemeι ⊆ Set.range (a ≫ i) by rw [hB,hrange])
      (Set.mem_range_self y)
    refine ⟨x,(I ⊔ J).subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hb,h]
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace R := QuasiCompact.compactSpace_of_compactSpace i
  have : IsLocallyNoetherian H.subscheme := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace H.subscheme := QuasiCompact.compactSpace_of_compactSpace a
  have : AlgebraicGeometry.IsNoetherian H.subscheme := ⟨⟩
  have : CompactSpace (I ⊓ J).subscheme := QuasiCompact.compactSpace_of_compactSpace (I ⊓ J).subschemeι
  refine uniformPullGenerators (I ⊓ J).subschemeι P ⊤ isCompact_univ ?_
  intro x _
  have hx' : (I ⊓ J).subschemeι x ∈ (A : Set X) ∪ B := by
    have hv : Set.range (I ⊓ J).subschemeι = (A : Set X) ∪ B := by
      unfold I J
      rw [← vanishingIdeal_sup,range_subschemeι_vanishingIdeal]
      rfl
    exact hv.le (Set.mem_range_self x)
  rcases hx' with hx'|hx'
  · obtain ⟨y,h⟩ := hI.ge hx'
    have he : inclusion (inf_le_left : I ⊓ J ≤ I) y = x := by
      apply (I ⊓ J).subschemeι.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply,inclusion_subschemeι,h]
    obtain ⟨s,hs⟩ := ofGenerator (P := P) (f := I.subschemeι) (n := n) (hgen y trivial)
    obtain ⟨r,v,hr,hv,_⟩ := moveExtend C E hCE a (s.pull j hj)
      (branchExtension hp hy hQ a hcn hn)
    obtain ⟨m,z,hz⟩ := ontoUnion hp hx d hd hsur hconn a j hj b hb hbs
      (s.power r) v (by rw [pull_power,hv])
    have hzn := hz (Nat.mul_pos hn hr)
    exact ⟨m,hzn.1,generator (he ▸ hzn.2.1 y (hs.power r))⟩
  · obtain ⟨y,h⟩ := hi.ge hx'
    have he : inclusion (inf_le_right : I ⊓ J ≤ J) (d y) = x := by
      apply (I ⊓ J).subschemeι.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply,inclusion_subschemeι,← Scheme.Hom.comp_apply,hd,h]
    obtain ⟨w,hw,hwc⟩ := isClosed_closure.exists_closed_singleton
      (show (closure {y}).Nonempty from ⟨y,subset_closure rfl⟩)
    obtain ⟨m,s,t,hm,hst,ht⟩ := newGenerator hp hy hQ C E hCE a hcn j hj hn hgen w hwc
    obtain ⟨r,z,hz⟩ := ontoUnion hp hx d hd hsur hconn a j hj b hb hbs s t hst
    have hzn := hz hm
    have hty := ht.generization (specializes_iff_mem_closure.mpr hw)
    exact ⟨r,hzn.1,generator (he ▸ hzn.2.2 y hty)⟩

end PatchSection
end BCHM.BPF
end
