module

public import BCHM.Types.NefReduction
import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Inseparable

/-! The second projection embeds the slice of the fibre square at a
closed first coordinate. Thus it reflects specialization from the
generic point of the reduced fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] {W Y : Variety k}

theorem chainSquare (g : W.S ⟶ Y.S) (hg : g ≫ Y.toSpec = W.toSpec)
    {y : Y.S} (F : NormalizedFibre g y) (w : W.S) (hw : IsClosed ({w} : Set W.S))
    (he : g w = y) (p : (pullback g g : Scheme.{u})) (hp : pullback.fst g g p = w) :
    ∃ p' : (pullback g g : Scheme.{u}), p' ⤳ p ∧ pullback.fst g g p' = w ∧
      pullback.snd g g p' = F.i (genericPoint F.R.S) := by
  have := varietyFiniteType W
  let s := pointOfClosedPoint W.toSpec w hw
  let a := pullback.fst g g
  let b := pullback.snd g g
  let i := pullback.snd s a
  have hs : (s ≫ g) ≫ Y.toSpec = 𝟙 _ := by
    rw [Category.assoc,hg,pointOfClosedPoint_comp]
  have hclosed := isClosedImmersion_of_comp_eq_id Y.toSpec (s ≫ g) hs
  have H := (IsPullback.of_hasPullback s a).paste_vert (IsPullback.of_hasPullback g g)
  have : IsClosedImmersion (i ≫ b) := MorphismProperty.of_isPullback H hclosed
  have lift (q : (pullback g g : Scheme.{u})) (hq : a q = w) : q ∈ Set.range i := by
    obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := s) (g := a) (genericPoint _) q ((pointOfClosedPoint_apply _ _ _ _).trans hq.symm)
    exact ⟨z,hz⟩
  have hbp : g (b p) = y := by
    change g (pullback.snd g g p) = y
    rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,hp,he]
  obtain ⟨z,hz⟩ := F.image.ge (show b p ∈ g ⁻¹' {y} from hbp)
  have hη : g (F.i (genericPoint F.R.S)) = y := F.image.le (Set.mem_range_self _)
  obtain ⟨q,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := g)
    w (F.i (genericPoint F.R.S)) (he.trans hη.symm)
  refine ⟨q,?_,h₁,h₂⟩
  obtain ⟨r,hr⟩ := lift q h₁
  obtain ⟨t,ht⟩ := lift p hp
  have hrt : r ⤳ t := by
    apply (i ≫ b).isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hr,ht,
      show b q = _ from h₂,← hz]
    exact (genericPoint_specializes z).map F.i.continuous
  rw [← hr,← ht]
  exact hrt.map i.continuous

end BCHM.NR.Links
end
