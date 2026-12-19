module

public import BCHM.Session5.ParameterSweep
public import BCHM.Session5.GraphOpen
public import BCHM.Session5.MovStrict
public import BCHM.Session5.MovCovers
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A curve in the exceptional fibre becomes a null multisection after
normalizing the restricted family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Parameters
open NV Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X T B : Variety k}

theorem nefPull (hn : IsNormal X.S) (ht : IsNormal T.S)
    {g : T.S ⟶ X.S} (hk : g ≫ X.toSpec = T.toSpec) {L : Divisor X} (hl : AbsNef L) :
    ∃ N : Divisor T, Restricts g L N ∧ AbsNef N := by
  obtain ⟨r,c,A,hA,hL⟩ := hl.1
  choose D hD using fun i => restrictCartier_exists hn g (hA i)
  let N := ∑ i, c i • D i
  have hr : Restricts g L N := ⟨r,c,A,D,hD,hL,rfl⟩
  refine ⟨N,hr,⟨r,c,D,fun i => (hD i).2.1,rfl⟩,fun C => ?_⟩
  change 0 ≤ mapDeg C C.f N
  rw [mapDegRestriction ht ht hn C C.overK hk hr]
  by_cases h : ∃ a b, (C.f ≫ g) a ≠ (C.f ≫ g) b
  · exact hl.2 ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ g,by rw [Category.assoc,hk,C.overK],h⟩
  push Not at h
  unfold mapDeg
  rw [mapDegConst ht C h hl.1,csInf_singleton]

theorem testData (hn : IsNormal X.S) (G : Graph X) {L : Divisor X}
    (hl : AbsNef L) {V : G.Y.S.Opens} (hg : G.Good L V)
    {w : G.Γ.S} (hw : IsClosed ({w} : Set G.Γ.S)) (hv : G.q w ∈ V)
    (A : Curve G.Γ) (ha : A.Vertical G.p.f)
    {b : T.S ⟶ G.Γ.S} {f : T.S ⟶ B.S} {j : B.S ⟶ G.Y.S}
    (ht : IsNormal T.S) (hb : ProjectiveOver b) [IsClosedImmersion j]
    (he : b ≫ G.q = f ≫ j) (hw' : w ∈ Set.range b)
    (hA : Set.range (A.f ≫ G.q) = Set.range j)
    (M : Curve T) (m : M.T.S ⟶ A.T.S) (hm : Function.Surjective m) (em : m ≫ A.f = M.f ≫ b)
    {N : Divisor T} (hr : Restricts (b ≫ G.p.f) L N) :
    Function.Surjective (M.f ≫ f) ∧ degree M N = 0 ∧
      ∃ y : B.S, IsClosed ({y} : Set B.S) ∧
        ∀ C : Curve T, Set.range C.f ⊆ f ⁻¹' {y} → degree C N = 0 := by
  have hk : (b ≫ G.p.f) ≫ X.toSpec = T.toSpec := by rw [Category.assoc,G.p.projective.2,hb.2]
  obtain ⟨t,rfl⟩ := hw'
  refine ⟨fun y => ?_,?_,f t,?_,fun C hC => ?_⟩
  · obtain ⟨a,h⟩ := hA.ge (Set.mem_range_self y)
    obtain ⟨u,rfl⟩ := hm a
    refine ⟨u,j.isClosedEmbedding.injective ?_⟩
    change (M.f ≫ f ≫ j) u = j y
    rw [← he,← Category.assoc,← em,Category.assoc]
    exact h
  · have hc (u v) : (M.f ≫ b ≫ G.p.f) u = (M.f ≫ b ≫ G.p.f) v := by
      rw [← Category.assoc,← em,Category.assoc]
      exact ha _ _
    change mapDeg M M.f N = _
    rw [mapDegRestriction ht ht hn M M.overK hk hr,mapDeg,mapDegConst ht M hc hl.1,
      csInf_singleton]
  · apply j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    have et : G.q (b t) = j (f t) := congrArg (fun p : T.S ⟶ G.Y.S => p t) he
    rw [Set.image_singleton,← et]
    exact NR.closedImage G.q G.proj.2 _ hw
  · change mapDeg C C.f N = _
    rw [mapDegRestriction ht ht hn C C.overK hk hr]
    by_cases h : ∃ u v, (C.f ≫ b ≫ G.p.f) u ≠ (C.f ≫ b ≫ G.p.f) v
    · let D : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ b ≫ G.p.f,
        by rw [Category.assoc,hk,C.overK],h⟩
      apply (hg.2.2 _ hv (NR.closedImage G.q G.proj.2 _ hw)).2 D
      rintro _ ⟨u,rfl⟩
      refine ⟨b (C.f u),?_,rfl⟩
      change (b ≫ G.q) (C.f u) = (b ≫ G.q) t
      rw [he]
      exact congrArg j (show f (C.f u) = f t from hC (Set.mem_range_self u))
    push Not at h
    unfold mapDeg
    rw [mapDegConst ht C h hl.1,csInf_singleton]

theorem cross (hn : IsNormal X.S) (G : Graph X) {w : G.Γ.S}
    (hw : IsClosed ({w} : Set G.Γ.S)) (hi : IsoAt G.p.f (G.p.f w))
    {b : T.S ⟶ G.Γ.S} {f : T.S ⟶ B.S} {j : B.S ⟶ G.Y.S}
    (ht : IsNormal T.S) (hp : IsHProjective T.toSpec) (hb : ProjectiveOver b)
    [IsClosedImmersion j] (he : b ≫ G.q = f ≫ j) (hd : topologicalKrullDim B.S = 1)
    (hw' : w ∈ Set.range b) (hs : Function.Surjective f)
    {L : Divisor X} {N : Divisor T} (hr : Restricts (b ≫ G.p.f) L N)
    (hz : AbsTrivial N) :
    ∃ C : Curve X, Meets C (G.p.f w) ∧ degree C L = 0 ∧
      ¬ Set.range C.f ⊆ G.fibre (G.q w) := by
  have := isProper_of_isProjectiveMorphism _ hp
  have := T.compact
  have := LocallyOfFiniteType.jacobsonSpace T.toSpec
  obtain ⟨s,hs'⟩ := hw'
  obtain ⟨u,hu,hcu⟩ := (hw.preimage b.continuous).exists_closed_singleton ⟨s,hs'⟩
  change b u = w at hu
  have hy := NR.closedImage G.q G.proj.2 w hw
  have hn' : ((b ≫ G.q) ⁻¹' ({G.q w} : Set G.Y.S))ᶜ.Nonempty := by
    by_contra h
    have hh (t : T.S) : (b ≫ G.q) t = G.q w := by by_contra h'; exact h ⟨t,h'⟩
    rw [he] at hh
    have : Subsingleton B.S := by
      constructor
      intro x y
      obtain ⟨p,rfl⟩ := hs x
      obtain ⟨q,rfl⟩ := hs y
      exact j.isClosedEmbedding.injective ((hh p).trans (hh q).symm)
    exact one_pos.not_ge (hd ▸ topologicalKrullDim_zero_of_discreteTopology B.S)
  obtain ⟨v,hv,hcv⟩ := nonempty_inter_closedPoints hn'
    (hy.preimage (b ≫ G.q).continuous).isOpen_compl.isLocallyClosed
  have hne : G.q (b v) ≠ G.q w := hv
  obtain ⟨C,⟨x,hx⟩,⟨y,hy'⟩⟩ := throughPair T hp hcu hcv
    (fun e => hne (congrArg G.q (e ▸ hu)))
  let a := C.f ≫ b
  have hax : a x = w := (congrArg b hx).trans hu
  have hay : G.q (a y) ≠ G.q w := by change G.q (b (C.f y)) ≠ _; rwa [hy']
  have hnc : (C.f ≫ b ≫ G.p.f) y ≠ (C.f ≫ b ≫ G.p.f) x := by
    change G.p.f (a y) ≠ G.p.f (a x)
    rw [hax]
    exact fun h => hay (congrArg G.q (pointUnique hi h))
  have hk : (b ≫ G.p.f) ≫ X.toSpec = T.toSpec := by rw [Category.assoc,G.p.projective.2,hb.2]
  let D : Curve X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ b ≫ G.p.f,
    by rw [Category.assoc,hk,C.overK],⟨y,x,hnc⟩⟩
  refine ⟨D,⟨x,congrArg G.p.f hax⟩,(mapDegRestriction ht ht hn C C.overK hk hr).symm.trans
    (hz.2 C),fun h => ?_⟩
  obtain ⟨O,ho,hiso⟩ := hi
  let η := genericPoint C.T.S
  have hη : G.p.f (a η) ∈ O := ((genericPoint_specializes x).map D.f.continuous).mem_open
    O.isOpen (show G.p.f (a x) ∈ O from hax.symm ▸ ho)
  obtain ⟨z,hz',he'⟩ := h (Set.mem_range_self η)
  have eq : z = a η := pointUnique ⟨O,hη,hiso⟩ he'
  apply hay
  exact ((genericPoint_specializes y).map (a ≫ G.q).continuous).mem_closed hy
    (show G.q (a η) = G.q w from eq ▸ hz')

end BCHM.NR.Parameters
end
