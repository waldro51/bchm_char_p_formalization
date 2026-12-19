module

public import BCHM.Session5.NullResolutionFibre
import BCHM.Session5.MovLifts
import BCHM.Session5.MovClosed
import BCHM.Session5.MovStrict
import BCHM.Session5.GraphOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Curves contracted by the quotient lift to the chosen normalized
fibre. At points of the two isomorphism loci these lifts preserve each
marked endpoint. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.NullResolution
variable {k : Type u} [Field k] {X Y W U : Variety k}
variable {π : X.S ⟶ U.S}

lemma constantLift (hπ : ProjectiveOver π) (Q : MapGraph π) (c : Modification W X)
    {g : W.S ⟶ Q.Y.S} (hc : Resolves Q c g) (C : Curve X) (hC : Contracted Q C)
    (u : C.T.S ⟶ W.S) (hu : u ≫ c.f = C.f) (s t : C.T.S) :
    g (u s) = g (u t) := by
  obtain ⟨r,⟨hr,D,hD,hi⟩,hconst⟩ := hC
  let η := genericPoint C.T.S
  have hk : (r ≫ Q.b) ≫ Q.Y.toSpec = C.T.toSpec := by
    rw [← Q.projective.2,Category.assoc,← Category.assoc Q.b,Q.compatible,
      Category.assoc,hπ.2,← Category.assoc,hr,C.overK]
  have := Q.Y.quasiProjective.isSeparated
  have hp : IsProjectiveMorphism (r ≫ Q.b) :=
    IsProjectiveMorphism.of_comp _ Q.Y.toSpec (by rw [hk];exact C.proper)
  have := isProper_of_isProjectiveMorphism _ hp
  have hη : (u ≫ g) η ∈ Set.range (r ≫ Q.b) := by
    obtain ⟨T,b,d,hb,hd⟩ := hc
    obtain ⟨z,hz⟩ := Resolution.surjective b (u η)
    have h : Q.a.f (d.f z) = Q.a.f (r η) := by
      change (d.f ≫ Q.a.f) z = (r ≫ Q.a.f) η
      rw [← hb,hr,Scheme.Hom.comp_apply,hz,← Scheme.Hom.comp_apply,hu]
    have hr' : Q.a.f (r η) ∈ D := by
      rw [← Scheme.Hom.comp_apply,hr]
      exact hD
    have e := graphPointUnique Q D hr' h
    refine ⟨η,?_⟩
    rw [Scheme.Hom.comp_apply,← e,← Scheme.Hom.comp_apply,← hd,
      Scheme.Hom.comp_apply,hz,Scheme.Hom.comp_apply]
  have h (z : C.T.S) : (u ≫ g) z ∈ Set.range (r ≫ Q.b) :=
    ((genericPoint_specializes z).map (u ≫ g).continuous).mem_closed
      (r ≫ Q.b).isClosedMap.isClosed_range hη
  obtain ⟨p,hp⟩ := h s
  obtain ⟨q,hq⟩ := h t
  exact hp.symm.trans ((hconst p q).trans hq)

lemma liftAt (a : Modification W X) (C : Curve X) (x : W.S)
    (hx : Meets C (a.f x)) (ha : IsoAt a.f (a.f x)) :
    ∃ u : C.T.S ⟶ W.S, u ≫ a.f = C.f := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨O,ho,hi⟩ := ha
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  exact liftCurveOverOpen C a.f O
    (((genericPoint_specializes t).map C.f.continuous).mem_open O.isOpen (ht.symm ▸ ho))

lemma endpoint (a : Modification W X) {C : Curve X} {x : W.S}
    (hx : Meets C (a.f x)) (ha : IsoAt a.f (a.f x))
    {u : C.T.S ⟶ W.S} (hu : u ≫ a.f = C.f) : x ∈ Set.range u := by
  obtain ⟨t,ht⟩ := hx
  exact ⟨t,NR.pointUnique ha (show (u ≫ a.f) t = a.f x by rw [hu,ht])⟩

theorem liftCurve (hπ : ProjectiveOver π) (Q : MapGraph π) (c : Modification W X)
    {g : W.S ⟶ Q.Y.S} (hc : Resolves Q c g) {v : Q.Y.S} (F : NormalizedFibre g v)
    (C : Curve X) (hC : Contracted Q C) (x y : F.F.S)
    (hx : Meets C ((F.a.f ≫ F.i ≫ c.f) x)) (hy : Meets C ((F.a.f ≫ F.i ≫ c.f) y))
    (hcx : IsoAt c.f ((F.a.f ≫ F.i ≫ c.f) x)) (hcy : IsoAt c.f ((F.a.f ≫ F.i ≫ c.f) y))
    (hax : IsoAt F.a.f (F.a.f x)) (hay : IsoAt F.a.f (F.a.f y)) :
    ∃ h : C.T.S ⟶ F.F.S, h ≫ F.a.f ≫ F.i ≫ c.f = C.f ∧ x ∈ Set.range h ∧ y ∈ Set.range h := by
  obtain ⟨u,hu⟩ := liftAt c C (F.i (F.a.f x)) hx hcx
  obtain ⟨s,hs⟩ := endpoint c (x := F.i (F.a.f x)) hx hcx hu
  obtain ⟨t,ht⟩ := endpoint c (x := F.i (F.a.f y)) hy hcy hu
  have hi := F.closed
  have hsub : Set.range u ⊆ Set.range F.i := by
    rw [F.image]
    rintro _ ⟨z,rfl⟩
    change g (u z) = v
    rw [constantLift hπ Q c hc C hC u hu z s,hs]
    exact F.image.le (Set.mem_range_self _)
  obtain ⟨p,hp⟩ := closedFactor F.i hsub
  have hk : p ≫ F.R.toSpec = C.T.toSpec := by
    rw [← F.overK,← Category.assoc,hp,← c.projective.2,← Category.assoc,hu,C.overK]
  have hn : ∃ r s, p r ≠ p s := by
    obtain ⟨r,s,h⟩ := C.nonconstant
    rw [← hu,← hp] at h
    exact ⟨r,s,fun e => h (congrArg (F.i ≫ c.f) e)⟩
  let A : Curve F.R := ⟨C.T,C.normal,C.dim,C.proper,p,hk,hn⟩
  have hxx : Meets A (F.a.f x) := by
    refine ⟨s,F.i.isClosedEmbedding.injective ?_⟩
    change (p ≫ F.i) s = _
    rwa [hp]
  have hyy : Meets A (F.a.f y) := by
    refine ⟨t,F.i.isClosedEmbedding.injective ?_⟩
    change (p ≫ F.i) t = _
    rwa [hp]
  obtain ⟨h,he⟩ := liftAt F.a A x hxx hax
  refine ⟨h,?_,endpoint F.a hxx hax he,endpoint F.a hyy hay he⟩
  change h ≫ F.a.f = p at he
  rw [← Category.assoc,he,← Category.assoc,hp,hu]

end BCHM.NV.NullResolution
end
