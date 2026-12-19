module

public import BCHM.Session5.Universal
public import BCHM.Session5.MovGeneral
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! An irreducible fibre is covered by a single Stein fibre after
normalization. Coverage is a constructible condition on the finite base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Filter Topology
open scoped Classical
universe u
namespace BCHM.NR.Spread
open NV
variable {k : Type u} [Field k] {X Y B W : Variety k}

theorem closedOverFinite {g : B.S ⟶ Y.S} [AlgebraicGeometry.IsFinite g] (b : B.S)
    (hb : IsClosed ({g b} : Set Y.S)) : IsClosed ({b} : Set B.S) := by
  have : DiscreteTopology (g ⁻¹' {g b}) :=
    isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton _)
  have h := (hb.preimage g.continuous).isClosedEmbedding_subtypeVal.isClosedMap
    {⟨b,rfl⟩} isClosed_singleton
  simpa only [Set.image_singleton] using h

theorem contains [IsAlgClosed k] {q : X.S ⟶ Y.S} {g : B.S ⟶ Y.S}
    (hg : ProjectiveOver g) [AlgebraicGeometry.IsFinite g]
    (a : Modification W X) (p : W.S ⟶ B.S) (he : a.f ≫ q = p ≫ g)
    {y : Y.S} (hy : IsClosed ({y} : Set Y.S)) (hi : IsIrreducible (q ⁻¹' {y})) :
    ∃ b : B.S, g b = y ∧
      pullback.snd q g ⁻¹' {b} ⊆ Set.range (pullback.lift a.f p he) := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  obtain ⟨x,hx⟩ := QuasiSober.sober hi (hy.preimage q.continuous)
  obtain ⟨w,rfl⟩ := Resolution.surjective a x
  have eq (t : W.S) : q (a.f t) = g (p t) :=
    congrArg (fun u : W.S ⟶ Y.S => u t) he
  have hy' : g (p w) = y :=
    (eq _).symm.trans (show q (a.f w) = y from hx.def.le (subset_closure (Set.mem_singleton _)))
  have hb := closedOverFinite (g := g) (p w) (hy'.symm ▸ hy)
  refine ⟨p w,hy',fun u hu => ?_⟩
  change pullback.snd q g u = p w at hu
  have hu' : pullback.fst q g u ∈ q ⁻¹' {y} := by
    have e : q (pullback.fst q g u) = g (pullback.snd q g u) :=
      congrArg (fun l : pullback q g ⟶ Y.S => l u) pullback.condition
    exact e.trans ((congrArg g hu).trans hy')
  obtain ⟨t,ht,ht'⟩ := (hx.specializes hu').mem_closed
    (a.f.isClosedMap _ (hb.preimage p.continuous)) ⟨w,rfl,rfl⟩
  let l := pullback.lift a.f p he
  have el : pullback.fst q g (l t) = a.f t :=
    congrArg (fun m : W.S ⟶ X.S => m t) (pullback.lift_fst _ _ he)
  have er : pullback.snd q g (l t) = p t :=
    congrArg (fun m : W.S ⟶ B.S => m t) (pullback.lift_snd _ _ he)
  exact ⟨t,injectiveOverClosed q g hg.2 (p w) hb (er.trans ht) hu (el.trans ht')⟩

theorem inverseImage {q : X.S ⟶ Y.S} {g : B.S ⟶ Y.S}
    (a : Modification W X) (p : W.S ⟶ B.S) (he : a.f ≫ q = p ≫ g)
    {b : B.S} (hb : pullback.snd q g ⁻¹' {b} ⊆ Set.range (pullback.lift a.f p he)) :
    a.f '' (p ⁻¹' {b}) = q ⁻¹' {g b} := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (congrArg (fun l : W.S ⟶ Y.S => l t) he).trans (congrArg g ht)
  · intro hx
    obtain ⟨u,hl,hr⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := g) x b hx
    obtain ⟨t,rfl⟩ := hb hr
    exact ⟨t,(congrArg (fun m : W.S ⟶ B.S => m t) (pullback.lift_snd _ _ he)).symm.trans hr,
      (congrArg (fun m : W.S ⟶ X.S => m t) (pullback.lift_fst _ _ he)).symm.trans hl⟩

theorem constructible {q : X.S ⟶ Y.S} (hq : ProjectiveOver q) {g : B.S ⟶ Y.S}
    (hg : ProjectiveOver g) (a : Modification W X) (p : W.S ⟶ B.S)
    (he : a.f ≫ q = p ≫ g) :
    IsConstructible {b : B.S | pullback.snd q g ⁻¹' {b} ⊆ Set.range (pullback.lift a.f p he)} := by
  have := isProper_of_isProjectiveMorphism _ hq.1
  have := isProper_of_isProjectiveMorphism _ hg.1
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have := B.compact
  have : AlgebraicGeometry.IsNoetherian B.S := {}
  let s := pullback.snd q g
  let l := pullback.lift a.f p he
  have : IsProper (l ≫ pullback.fst q g) := by rw [pullback.lift_fst]; infer_instance
  have := IsProper.of_comp l (pullback.fst q g)
  have := QuasiCompact.compactSpace_of_compactSpace s
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have : AlgebraicGeometry.IsNoetherian (pullback q g : Scheme.{u}) := {}
  have hc : IsConstructible (s '' (Set.range l)ᶜ) :=
    s.isConstructible_image ((NoetherianSpace.isCompact _).isConstructible
      l.isClosedMap.isClosed_range.isOpen_compl)
  have eq : {b : B.S | s ⁻¹' {b} ⊆ Set.range l} = (s '' (Set.range l)ᶜ)ᶜ := by
    ext b
    exact ⟨fun h ⟨x,hx,e⟩ => hx (h e),fun h _ e => not_not.mp fun hx => h ⟨_,hx,e⟩⟩
  exact eq.symm ▸ hc.compl

end BCHM.NR.Spread
end
