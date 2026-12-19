module

public import BCHM.Session5.Avoid
public import BCHM.Session5.MovDegrees
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Very general closed points and dominant morphisms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open scoped Classical Cardinal Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}

theorem VeryGeneral.pull {P : Y.S → Prop} (hp : VeryGeneral Y P)
    (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec) (hd : DenseRange f) :
    VeryGeneral X fun x => P (f x) := by
  obtain ⟨Z,hZ,h⟩ := hp
  refine ⟨fun i => f ⁻¹' Z i,fun i => ⟨(hZ i).1.preimage f.continuous,?_⟩,
    fun x hx hu => h _ (NR.closedImage f hf x hx) hu⟩
  intro e
  have hsub : Set.range f ⊆ Z i := by rintro _ ⟨x,rfl⟩; exact e.ge (Set.mem_univ x)
  exact (hZ i).2 (Set.eq_univ_of_forall fun x => closure_minimal hsub (hZ i).1 (hd x))

/-- Constructible conditions are constant on some neighbourhood of the
generic point. This also applies to complements of projection images. -/
theorem genericNeighbourhood {U : Set Y.S} (hU : IsConstructible U) :
    U ∈ 𝓝 (genericPoint Y.S) ∨ Uᶜ ∈ 𝓝 (genericPoint Y.S) := by
  induction hU using IsConstructible.empty_union_induction with
  | open_retrocompact O ho _ =>
    by_cases hn : O.Nonempty
    · obtain ⟨x,hx⟩ := hn
      exact Or.inl (ho.mem_nhds ((genericPoint_specializes x).mem_open ho hx))
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  | union U _ V _ hu hv =>
    rcases hu with hu|hu
    · exact Or.inl (mem_of_superset hu Set.subset_union_left)
    rcases hv with hv|hv
    · exact Or.inl (mem_of_superset hv Set.subset_union_right)
    · exact Or.inr (by rw [Set.compl_union]; exact inter_mem hu hv)
  | compl U _ h => simpa only [compl_compl] using h.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Pick a point closed in the generic fibre, avoiding all the specified
sets. Its closure is a multisection and has only one point in this fibre. -/
private theorem genericMultisection [Uncountable k] (f : X.S ⟶ Y.S)
    [LocallyOfFiniteType f] (hd : DenseRange f) (D : ℕ → Set X.S)
    (hD : ∀ i, IsClosed (D i) ∧ D i ≠ Set.univ) :
    ∃ w : X.S, f w = genericPoint Y.S ∧ ∀ x ∈ closure ({w} : Set X.S),
      f x = genericPoint Y.S → ∀ i, x ∉ D i := by
  let η := genericPoint Y.S
  let K := Y.S.residueField η
  let σ : k →+* K :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop ≫ Y.S.Γevaluation η).hom
  have : Uncountable K := Cardinal.aleph0_lt_mk_iff.mp
    ((Cardinal.aleph0_lt_mk (α := k)).trans_le (Cardinal.mk_le_of_injective σ.injective))
  have hη : f (genericPoint X.S) = η := by
    apply Inseparable.eq
    apply Specializes.antisymm _ (genericPoint_specializes _)
    apply specializes_iff_mem_closure.mpr
    exact closure_minimal (s := Set.range f) (by
      rintro _ ⟨x,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous))
      isClosed_closure (hd η)
  obtain ⟨a,ha⟩ := show genericPoint X.S ∈ Set.range (f.fiberι η) from
    (f.range_fiberι η).symm ▸ (show genericPoint X.S ∈ f ⁻¹' {η} from hη)
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({a} : Set (f.fiber η)))
  let j := I.subschemeι
  have hj : Set.range j = closure {a} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (hj.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : LocallyOfFiniteType (f.fiberToSpecResidueField η) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  let q := j ≫ f.fiberToSpecResidueField η
  let m := j ≫ f.fiberι η
  have hm (i : ℕ) : IsClosed (m ⁻¹' D i) ∧ m ⁻¹' D i ≠ Set.univ := by
    refine ⟨(hD i).1.preimage m.continuous,fun e => ?_⟩
    obtain ⟨x,hx⟩ := show a ∈ Set.range j from hj.symm ▸ subset_closure (Set.mem_singleton a)
    have h : m x ∈ D i := e.ge (Set.mem_univ x)
    change f.fiberι η (j x) ∈ D i at h
    rw [hx,ha] at h
    exact (hD i).2 (Set.eq_univ_of_forall fun y =>
      (genericPoint_specializes y).mem_closed (hD i).1 h)
  obtain ⟨b,_,hb,h⟩ := NR.avoidClosedScheme (k := K) q _ hm ⊤ Set.univ_nonempty
  refine ⟨m b,(f.fiberHomeo η (j b)).property,?_⟩
  intro x hx he
  obtain ⟨c,rfl⟩ := show x ∈ Set.range (f.fiberι η) from
    (f.range_fiberι η).symm ▸ (show x ∈ f ⁻¹' {η} from he)
  have hc : j b ⤳ c :=
    (f.fiberι η).isEmbedding.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hx)
  have hcl : IsClosed ({j b} : Set (f.fiber η)) := by
    rw [← Set.image_singleton]
    exact j.isClosedMap _ hb
  have e : c = j b := hc.mem_closed hcl (Set.mem_singleton _)
  rw [e]
  exact h

/-- A dominant morphism of varieties over an uncountable field carries
a very general set onto a set containing very general closed points. -/
theorem VeryGeneral.push [Uncountable k] {P : X.S → Prop} (hp : VeryGeneral X P)
    (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec) (hd : DenseRange f) :
    VeryGeneral Y fun y => ∃ x : X.S, IsClosed ({x} : Set X.S) ∧ f x = y ∧ P x := by
  have := X.compact
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  have := NR.varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have : LocallyOfFiniteType (f ≫ Y.toSpec) := hf.symm ▸ NR.varietyFiniteType X
  have := locallyOfFiniteType_of_comp f Y.toSpec
  obtain ⟨D,hD,h⟩ := hp
  obtain ⟨w,hw,he⟩ := genericMultisection f hd D hD
  let R := closure ({w} : Set X.S)
  let V (i : ℕ) := f '' R \ f '' (R ∩ D i)
  have hc {S : Set X.S} (hs : IsClosed S) : IsConstructible (f '' S) := by
    apply f.isConstructible_image
    exact ((NoetherianSpace.isCompact Sᶜ).isConstructible hs.isOpen_compl).of_compl
  have hv (i : ℕ) : genericPoint Y.S ∈ interior (V i) := by
    have hm : genericPoint Y.S ∈ V i := by
      refine ⟨⟨w,subset_closure (Set.mem_singleton _),hw⟩,?_⟩
      rintro ⟨x,⟨hx,hx'⟩,e⟩
      exact he x hx e i hx'
    have hv' : IsConstructible (V i) := (hc isClosed_closure).sdiff
      (hc (isClosed_closure.inter (hD i).1))
    exact mem_interior_iff_mem_nhds.mpr ((genericNeighbourhood hv').resolve_right
      fun h => mem_of_mem_nhds h hm)
  refine ⟨fun i => (interior (V i))ᶜ,fun i => ⟨isOpen_interior.isClosed_compl,
    fun e => e.ge (Set.mem_univ _) (hv i)⟩,?_⟩
  intro y hy hu
  have hm (i : ℕ) : y ∈ V i := interior_subset (not_not.mp (hu i))
  obtain ⟨a,ha,he⟩ := (hm 0).1
  obtain ⟨x,⟨hx,hxy⟩,hc⟩ := nonempty_inter_closedPoints
    (Z := R ∩ f ⁻¹' {y}) ⟨a,ha,he⟩ (isClosed_closure.inter (hy.preimage f.continuous)).isLocallyClosed
  exact ⟨x,hc,hxy,h _ hc (fun i hi => (hm i).2 ⟨x,⟨hx,hi⟩,hxy⟩)⟩

end BCHM.NV
