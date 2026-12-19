module

public import BCHM.Foundations
public import BCHM.Session5.MovLifts
public import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-! Choosing a complete multisection with generic point in a prescribed open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {ζ : Z.S ⟶ U.S}

/-- The closure of a point of a variety, with its reduced structure. -/
theorem pointClosure (x : W.S) : ∃ (R : Variety k) (j : R.S ⟶ W.S),
    ProjectiveOver j ∧ IsClosedImmersion j ∧ Set.range j = closure {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set W.S))
  let i := I.subschemeι
  have e : Set.range i = closure {x} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi := Resolution.finiteProjective (X := W) i
  let R : Variety k := ⟨I.subscheme, i ≫ W.toSpec, Resolution.quasiProjective_comp i hi⟩
  exact ⟨R,i,⟨hi,rfl⟩,inferInstance,e⟩

/-- A closed point of the generic fibre in the specified open gives a
closed multisection. Over a dense open of the base the entire multisection
lies in the specified open. -/
theorem denseMultisection {f : W.S ⟶ Z.S} (hp : ProjectiveOver f)
    (hs : Function.Surjective f) (O : W.S.Opens) (ho : (O : Set W.S).Nonempty) :
    ∃ (R : Variety k) (j : R.S ⟶ W.S) (V : Z.S.Opens),
      ProjectiveOver j ∧ Function.Surjective (j ≫ f) ∧ (V : Set Z.S).Nonempty ∧
      ∀ y : R.S, f (j y) ∈ V → j y ∈ O := by
  let η := genericPoint Z.S
  have := isProper_of_isProjectiveMorphism f hp.1
  have hη : f (genericPoint W.S) = η := by
    obtain ⟨x,hx⟩ := hs η
    exact ((show f (genericPoint W.S) ⤳ η from
      hx ▸ (genericPoint_specializes x).map f.continuous).antisymm (genericPoint_specializes _)).eq
  have hu : ((f.fiberι η ⁻¹ᵁ O) : Set (f.fiber η)).Nonempty := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := show genericPoint W.S ∈ Set.range (f.fiberι η) from
      (f.range_fiberι η).symm ▸ (show genericPoint W.S ∈ f ⁻¹' {η} from hη)
    exact ⟨y,show f.fiberι η y ∈ O from hy.symm ▸
      (genericPoint_specializes x).mem_open O.isOpen hx⟩
  obtain ⟨a,ha,hc⟩ := nonempty_inter_closedPoints hu (f.fiberι η ⁻¹ᵁ O).isOpen.isLocallyClosed
  let w := f.fiberι η a
  have hw : f w = η := (f.fiberHomeo η a).property
  obtain ⟨R,j,hj,-,e⟩ := pointClosure w
  have hproj : IsProjectiveMorphism (j ≫ f) := IsProjectiveMorphism.comp hj.1 hp.1
  have := isProper_of_isProjectiveMorphism (j ≫ f) hproj
  have hsur : Function.Surjective (j ≫ f) := by
    obtain ⟨y,hy⟩ := show w ∈ Set.range j from e.symm ▸ subset_closure (Set.mem_singleton w)
    intro z
    have hc := (j ≫ f).isClosedMap _ isClosed_univ
    rw [Set.image_univ] at hc
    exact (genericPoint_specializes z).mem_closed hc ⟨y, by rw [Scheme.Hom.comp_apply,hy,hw]⟩
  let E := (j ≫ f) '' (j ⁻¹' (O : Set W.S)ᶜ)
  have hE : IsClosed E := (j ≫ f).isClosedMap _ (O.isOpen.isClosed_compl.preimage j.continuous)
  refine ⟨R,j,⟨Eᶜ,hE.isOpen_compl⟩,hj,hsur,⟨η,?_⟩,fun y hy => ?_⟩
  · rintro ⟨y,hy,hf⟩
    obtain ⟨b,hb⟩ := show j y ∈ Set.range (f.fiberι η) from
      (f.range_fiberι η).symm ▸ (show j y ∈ f ⁻¹' {η} from hf)
    have hs' : a ⤳ b := by
      rw [← (f.fiberι η).isEmbedding.isInducing.specializes_iff, hb]
      exact specializes_iff_mem_closure.mpr (e ▸ Set.mem_range_self y)
    have he : b = a := hs'.mem_closed (mem_closedPoints_iff.mp hc) (Set.mem_singleton _)
    rw [he] at hb
    exact hy (show j y ∈ O from hb ▸ ha)
  · by_contra h
    exact hy ⟨y,h,rfl⟩

theorem curvesOverOpen [IsAlgClosed k] {f : W.S ⟶ Z.S} (hp : ProjectiveOver f)
    (hs : Function.Surjective f) (O : W.S.Opens) (ho : (O : Set W.S).Nonempty)
    (ζ : Z.S ⟶ U.S) :
    ∃ V : Z.S.Opens, (V : Set Z.S).Nonempty ∧ ∀ C : Curve Z, C.Vertical ζ →
      C.f (genericPoint C.T.S) ∈ V →
      ∃ (A : Curve W) (g : A.T.S ⟶ C.T.S), AlgebraicGeometry.IsFinite g ∧
        Function.Surjective g ∧ g ≫ C.f = A.f ≫ f ∧ A.Vertical (f ≫ ζ) ∧
        A.f (genericPoint A.T.S) ∈ O := by
  obtain ⟨R,j,V,hj,hf,hv,hu⟩ := denseMultisection hp hs O ho
  have h : ProjectiveOver (j ≫ f) := ⟨IsProjectiveMorphism.comp hj.1 hp.1,
    by rw [Category.assoc, hp.2, hj.2]⟩
  refine ⟨V,hv,fun C hc hm => ?_⟩
  obtain ⟨B,g,hg,hs',he,hb⟩ := Foundations.liftCurve ζ (j ≫ f) h hf C hc
  have hn : ∃ x y, (B.f ≫ j) x ≠ (B.f ≫ j) y := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    obtain ⟨x,rfl⟩ := hs' x
    obtain ⟨y,rfl⟩ := hs' y
    change (g ≫ C.f) x ≠ (g ≫ C.f) y at hxy
    rw [he, ← Category.assoc] at hxy
    exact ⟨x,y,fun e => hxy (congrArg f e)⟩
  let A : Curve W := ⟨B.T,B.normal,B.dim,B.proper,B.f ≫ j,by rw [Category.assoc,hj.2,B.overK],hn⟩
  refine ⟨A,g,hg,hs',he.trans (Category.assoc _ _ _).symm,hb,hu _ ?_⟩
  change (B.f ≫ j ≫ f) (genericPoint B.T.S) ∈ V
  rw [← he]
  obtain ⟨x,hx⟩ := hs' (genericPoint C.T.S)
  exact ((genericPoint_specializes x).map (g ≫ C.f).continuous).mem_open V.isOpen
    (show C.f (g x) ∈ V from hx.symm ▸ hm)

end BCHM.NV
