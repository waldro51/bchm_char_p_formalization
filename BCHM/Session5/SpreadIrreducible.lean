module

public import BCHM.Session5.SpreadComponents
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Passing from very general irreducibility to one open stratum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Filter Topology
open scoped Classical
universe u
namespace BCHM.NR.Spread
open NV
variable {k : Type u} [Field k] {X Y B W : Variety k}

theorem flatSmall {f : X.S ⟶ Y.S} {U V : Y.S.Opens}
    (h : Flat (f ∣_ V)) (hle : U ≤ V) : Flat (f ∣_ U) := by
  have hs : IsPullback (f ∣_ U) (X.S.homOfLE (f.preimage_mono hle))
      (Y.S.homOfLE hle) (f ∣_ V) := by
    refine .of_bot ?_ ?_ (isPullback_morphismRestrict f V)
    · rw [Scheme.homOfLE_ι,Scheme.homOfLE_ι]
      exact isPullback_morphismRestrict _ _
    · apply (cancel_mono V.ι).mp
      rw [Category.assoc,Category.assoc,Scheme.homOfLE_ι,morphismRestrict_ι,
        morphismRestrict_ι,← Category.assoc,Scheme.homOfLE_ι]
  exact MorphismProperty.of_isPullback hs.flip h

theorem genericOverFinite (g : B.S ⟶ Y.S) [AlgebraicGeometry.IsFinite g] {b : B.S}
    (h : g b = genericPoint Y.S) : b = genericPoint B.S := by
  let η := genericPoint B.S
  have he : g η = g b :=
    (((genericPoint_specializes b).map g.continuous).antisymm
      (show g b ⤳ g η by rw [h]; exact genericPoint_specializes _)).eq
  have : DiscreteTopology (g ⁻¹' {g b}) :=
    isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton _)
  have h' : (⟨η,he⟩ : g ⁻¹' {g b}) ⤳ ⟨b,rfl⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes b)
  exact congrArg Subtype.val (show (⟨b,rfl⟩ : g ⁻¹' {g b}) = ⟨η,he⟩ from
    h'.mem_closed isClosed_singleton (Set.mem_singleton _))

theorem openOfGeneral [IsAlgClosed k] [Uncountable k] {S : Set Y.S} (hs : IsConstructible S)
    (h : VeryGeneral Y fun y => y ∈ S) : genericPoint Y.S ∈ interior S := by
  apply mem_interior_iff_mem_nhds.mpr
  apply (genericNeighbourhood hs).resolve_right
  intro hc
  obtain ⟨D,hD,h⟩ := h
  obtain ⟨y,hy,hyc,ho⟩ := avoidClosed D hD ⟨_,isOpen_interior (s := Sᶜ)⟩
    ⟨_,mem_interior_iff_mem_nhds.mpr hc⟩
  exact interior_subset hy (h _ hyc ho)

theorem spread [IsAlgClosed k] [Uncountable k] {q : X.S ⟶ Y.S} (hq : ProjectiveOver q)
    {g : B.S ⟶ Y.S} (hg : ProjectiveOver g) [AlgebraicGeometry.IsFinite g]
    (a : Modification W X) (p : W.S ⟶ B.S) (he : a.f ≫ q = p ≫ g)
    (O : B.S.Opens) (ho : genericPoint B.S ∈ O)
    (hi : ∀ b ∈ O, IsIrreducible (p ⁻¹' {b}))
    (hv : VeryGeneral Y fun y => IsIrreducible (q ⁻¹' {y})) :
    ∃ V : Y.S.Opens, genericPoint Y.S ∈ V ∧ ∀ y ∈ V, IsIrreducible (q ⁻¹' {y}) := by
  have := B.compact
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian B.S := {}
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  let S := {b : B.S | pullback.snd q g ⁻¹' {b} ⊆ Set.range (pullback.lift a.f p he)}
  have hc : IsConstructible (g '' S) := g.isConstructible_image (constructible hq hg a p he)
  have hm : genericPoint Y.S ∈ interior (g '' S) := by
    apply openOfGeneral hc
    obtain ⟨D,hD,h⟩ := hv
    refine ⟨D,hD,fun y hy hy' => ?_⟩
    obtain ⟨b,hb,hb'⟩ := contains hg a p he hy (h _ hy hy')
    exact ⟨b,hb',hb⟩
  let V : Y.S.Opens := ⟨_,isOpen_interior (s := g '' S)⟩ ⊓
    ⟨_,(g.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V,⟨hm,?_⟩,fun y hy => ?_⟩
  · rintro ⟨b,hb,e⟩
    exact hb (show b ∈ O from (genericOverFinite g e).symm ▸ ho)
  obtain ⟨b,hb,rfl⟩ := interior_subset hy.1
  have hbo : b ∈ O := by_contra fun h => hy.2 ⟨b,h,rfl⟩
  rw [← inverseImage a p he hb]
  exact (hi b hbo).image _ a.f.continuous.continuousOn

end BCHM.NR.Spread
end
