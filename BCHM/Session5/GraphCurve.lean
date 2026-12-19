module

public import BCHM.Session5.MovStrict
public import BCHM.Types.NefReduction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Positive-dimensional fibres of a graph projection supply a curve
of distinct parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Parameters
open NV
variable {k : Type u} [Field k] {X Y : Variety k}

theorem component (f : X.S ⟶ Y.S) (hf : ProjectiveOver f)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hbad : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X.S, IsClosed Z ∧ IsIrreducible Z ∧ Z ⊆ f ⁻¹' {f x} ∧ x ∈ Z ∧
      ∃ z ∈ Z, IsClosed ({z} : Set X.S) ∧ z ≠ x := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have := isProper_of_isProjectiveMorphism f hf.1
  obtain ⟨S,hs,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    ((NR.closedImage f hf.2 x hx).preimage f.continuous)
  let T := {s ∈ S | x ∉ s}
  have ht : T.Finite := hs.subset (fun _ h => h.1)
  have hcl : IsClosed (⋃ s ∈ T, s) := ht.isClosed_biUnion fun s hs => hc s hs.1
  let O := (⋃ s ∈ T, s)ᶜ
  have ho : x ∈ O := fun h => by
    obtain ⟨s,hs,hx'⟩ := Set.mem_iUnion₂.mp h
    exact hs.2 hx'
  have hne : ∃ z ∈ O, f z = f x ∧ z ≠ x := by
    by_contra! h
    apply hbad
    apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
    have hset : (f.fiberι (f x)) ⁻¹' O = {f.asFiber x} := by
      ext t
      constructor
      · intro ht
        apply (f.fiberHomeo (f x)).injective
        apply Subtype.ext
        rw [Scheme.Hom.fiberHomeo_apply,Scheme.Hom.fiberHomeo_apply,Scheme.Hom.fiberι_asFiber]
        exact h _ ht ((f.range_fiberι _).le (Set.mem_range_self t))
      · rintro rfl
        exact show f.fiberι _ _ ∈ O by rw [Scheme.Hom.fiberι_asFiber]; exact ho
    rw [← hset]
    exact hcl.isOpen_compl.preimage (f.fiberι _).continuous
  obtain ⟨z,hz,hz',hne'⟩ := hne
  obtain ⟨s,hs,hm⟩ := Set.mem_sUnion.mp (he.le hz')
  have hx' : x ∈ s := by
    by_contra h
    exact hz (Set.mem_iUnion₂.mpr ⟨s,⟨hs,h⟩,hm⟩)
  obtain ⟨w,⟨hw,hw'⟩,hcl'⟩ := nonempty_inter_closedPoints
    (Z := s ∩ ({x} : Set X.S)ᶜ) ⟨z,hm,hne'⟩
    ((hc s hs).isLocallyClosed.inter hx.isOpen_compl.isLocallyClosed)
  exact ⟨s,hc _ hs,hi _ hs,fun _ h => he.ge (Set.mem_sUnion.mpr ⟨_,hs,h⟩),
    hx',w,hw,hcl',hw'⟩

theorem joint [IsAlgClosed k] (G : Graph X) {x y : G.Γ.S}
    (hx : IsClosed ({x} : Set G.Γ.S)) (hy : IsClosed ({y} : Set G.Γ.S))
    (hp : G.p.f x = G.p.f y) (hq : G.q x = G.q y) : x = y := by
  have := varietyFiniteType X
  have := varietyFiniteType G.Γ
  have := varietyFiniteType G.Y
  let a := pointOfClosedPoint G.Γ.toSpec x hx
  let b := pointOfClosedPoint G.Γ.toSpec y hy
  have ha : a ≫ G.Γ.toSpec = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hb : b ≫ G.Γ.toSpec = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have he {W : Variety k} (f : G.Γ.S ⟶ W.S) [LocallyOfFiniteType W.toSpec]
      (hf : ProjectiveOver f) (h : f x = f y) : a ≫ f = b ≫ f := by
    apply ext_of_apply_closedPoint_eq W.toSpec
    · rw [Category.assoc,hf.2,ha]
    · rw [Category.assoc,hf.2,hb]
    · exact (congrArg f (pointOfClosedPoint_apply G.Γ.toSpec x hx (IsLocalRing.closedPoint k))).trans
        (h.trans (congrArg f (pointOfClosedPoint_apply G.Γ.toSpec y hy
          (IsLocalRing.closedPoint k))).symm)
  obtain ⟨e,hi⟩ := G.graph
  have hab : a = b := by
    apply (cancel_mono (pullback.lift G.p.f G.q e)).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc,pullback.lift_fst] using he G.p.f G.p.projective hp
    · simpa only [Category.assoc,pullback.lift_snd] using he G.q G.proj hq
  exact (pointOfClosedPoint_apply G.Γ.toSpec x hx (genericPoint _)).symm.trans
    ((congrArg (fun f : Spec (.of k) ⟶ G.Γ.S => f (genericPoint _)) hab).trans
      (pointOfClosedPoint_apply _ _ _ _))

theorem contracted [IsAlgClosed k] (G : Graph X) (z : G.Γ.S)
    (hz : IsClosed ({z} : Set G.Γ.S)) (hbad : ¬ G.p.f.QuasiFiniteAt z) :
    ∃ A : Curve G.Γ, Meets A z ∧ A.Vertical G.p.f ∧ ¬ A.Vertical G.q := by
  obtain ⟨Z,hc,hi,hs,hz',v,hv,hcv,hne⟩ := component _ G.p.projective z hz hbad
  obtain ⟨η,hη⟩ := QuasiSober.sober hi hc
  obtain ⟨T,j,hp,hj,hr⟩ := pointClosure η
  have hr' := hr.trans hη.def
  obtain ⟨u,hu⟩ := hr'.ge hz'
  obtain ⟨w,hw⟩ := hr'.ge hv
  have hconst (x : T.S) : G.p.f (j x) = G.p.f z := hs (hr'.le (Set.mem_range_self _))
  have hproj : ProjectiveOver (j ≫ G.p.f) := ⟨IsProjectiveMorphism.comp hp.1 G.p.projective.1,
    by rw [Category.assoc,G.p.projective.2,hp.2]⟩
  have ht := projectiveOverPoint _ hproj _ (NR.closedImage _ G.p.projective.2 z hz) hconst
  have hcu := j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    (show IsClosed (j '' {u}) by rw [Set.image_singleton,hu]; exact hz)
  have hcw := j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    (show IsClosed (j '' {w}) by rw [Set.image_singleton,hw]; exact hcv)
  obtain ⟨C,⟨s,hs'⟩,⟨t,ht'⟩⟩ := throughPair T ht hcu hcw
    (fun e => hne (hw.symm.trans ((congrArg j e.symm).trans hu)))
  have es : (C.f ≫ j) s = z := (congrArg j hs').trans hu
  have et : (C.f ≫ j) t = v := (congrArg j ht').trans hw
  let A : Curve G.Γ := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,by rw [Category.assoc,hp.2,C.overK],
    ⟨t,s,by rw [et,es]; exact hne⟩⟩
  refine ⟨A,⟨s,es⟩,fun a b => (hconst (C.f a)).trans (hconst (C.f b)).symm,fun h => ?_⟩
  apply hne
  apply joint G hcv hz (hs hv)
  rw [← et,← es]
  exact h t s

end BCHM.NR.Parameters
end
