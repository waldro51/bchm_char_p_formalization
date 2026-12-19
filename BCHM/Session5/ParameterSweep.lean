module

public import BCHM.Session5.GoodInverse
public import BCHM.Session5.MovClosed
public import BCHM.Session5.MovMulti
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Restrict the graph to the image of a curve of parameters, retaining
the whole fibre over each point of the good open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Parameters
open NV
variable {k : Type u} [Field k] {X Y : Variety k}

theorem imageCurve (C : Curve X) (f : C.T.S ⟶ Y.S) (hp : ProjectiveOver f)
    (hs : Function.Surjective f) (hn : ∃ a b, f a ≠ f b) :
    topologicalKrullDim Y.S = 1 := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  refine le_antisymm ((Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
    f f.continuous hs (Or.inl f.isClosedMap.specializingMap)).trans C.dim.le) ?_
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.one_le_krullDim_iff]
  by_contra! h
  have he (z : Y.S) : z = genericPoint Y.S := by
    have hh : z ≤ genericPoint Y.S := Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
    have h' : genericPoint Y.S ≤ z := not_not.mp (fun hn => h z _ ⟨hh,hn⟩)
    exact ((Scheme.le_iff_specializes.mp h').antisymm (genericPoint_specializes z)).eq
  obtain ⟨u,v,hne⟩ := hn
  exact hne ((he _).trans (he _).symm)

theorem familyFinite (G : Graph X) {L : Divisor X} {V : G.Y.S.Opens} (hg : G.Good L V)
    {w : G.Γ.S} (hv : G.q w ∈ V) (A : Curve G.Γ)
    (hw : G.q w ∈ Set.range (A.f ≫ G.q)) (ha : ¬ A.Vertical G.q) :
    ∃ (T B : Variety k) (b : T.S ⟶ G.Γ.S) (f : T.S ⟶ B.S) (j : B.S ⟶ G.Y.S),
      IsNormal T.S ∧ IsHProjective T.toSpec ∧ ProjectiveOver b ∧ AlgebraicGeometry.IsFinite b ∧ ProjectiveOver f ∧
      IsClosedImmersion j ∧ b ≫ G.q = f ≫ j ∧
      topologicalKrullDim B.S = 1 ∧ w ∈ Set.range b ∧ Set.range A.f ⊆ Set.range b ∧
      Set.range (A.f ≫ G.q) = Set.range j ∧
      ∀ z, G.q z ∈ Set.range j → G.q z ∈ V → z ∈ Set.range b := by
  let a := A.f ≫ G.q
  have ha' : ∃ u v, a u ≠ a v := by by_contra! h; exact ha h
  have hk : a ≫ G.Y.toSpec = A.T.toSpec := by rw [Category.assoc,G.proj.2,A.overK]
  have := G.Y.quasiProjective.isSeparated
  have hp : ProjectiveOver a :=
    ⟨IsProjectiveMorphism.of_comp a G.Y.toSpec (by rw [hk]; exact A.proper),hk⟩
  obtain ⟨B,j,r,hj,hij,he,hs⟩ := NV.closedImage hp
  have hr : Set.range a = Set.range j := by
    rw [← he,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,hs.range_eq,Set.image_univ]
  have hd : topologicalKrullDim B.S = 1 := by
    obtain ⟨u,v,hne⟩ := ha'
    rw [← he] at hne
    exact imageCurve A r (projectiveOnImage hj he hp) hs ⟨u,v,fun h => hne (congrArg j h)⟩
  have hcl := j.isClosedEmbedding.isClosed_range
  have hirr : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ j.continuous.continuousOn
  let S := G.q ⁻¹' (Set.range j ∩ (V : Set G.Y.S))
  have hS : IsIrreducible S := irreducible G hg hcl hirr (hr.le hw) hv
  obtain ⟨x,hx⟩ := QuasiSober.sober hS.closure isClosed_closure
  obtain ⟨R,i,hi,hi',hi''⟩ := pointClosure x
  obtain ⟨T,c,ht,hfin⟩ := Resolution.normalization R
  let b := c.f ≫ i
  have hb : ProjectiveOver b := ⟨IsProjectiveMorphism.comp c.projective.1 hi.1,
    by rw [Category.assoc,hi.2,c.projective.2]⟩
  have hrb : Set.range b = closure S := by
    rw [show b = c.f ≫ i from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      (Resolution.surjective c).range_eq,Set.image_univ,hi'',hx.def]
  have hbq : ProjectiveOver (b ≫ G.q) := ⟨IsProjectiveMorphism.comp hb.1 G.proj.1,
    by rw [Category.assoc,G.proj.2,hb.2]⟩
  obtain ⟨f,hf⟩ := closedFactor (π := b ≫ G.q) j (by
    rintro _ ⟨u,rfl⟩
    exact closure_minimal (show S ⊆ G.q ⁻¹' Set.range j from fun _ h => h.1)
      (hcl.preimage G.q.continuous) (hrb.le (Set.mem_range_self u)))
  have ht' : IsHProjective T.toSpec := by
    rw [← hbq.2]
    exact IsProjectiveMorphism.comp hbq.1 G.projective
  refine ⟨T,B,b,f,j,ht,ht',hb,show AlgebraicGeometry.IsFinite (c.f ≫ i) from inferInstance,
    projectiveOnImage hj hf hbq,hij,hf.symm,hd,
    hrb.ge (subset_closure ⟨hr.le hw,hv⟩),?_,hr,fun z hz hz' =>
      hrb.ge (subset_closure ⟨hz,hz'⟩)⟩
  obtain ⟨t,ht⟩ := hw
  have hη : a (genericPoint A.T.S) ∈ V :=
    ((genericPoint_specializes t).map a.continuous).mem_open V.isOpen (ht.symm ▸ hv)
  rintro _ ⟨u,rfl⟩
  exact hrb.ge (((genericPoint_specializes u).map A.f.continuous).mem_closed isClosed_closure
    (subset_closure (show A.f (genericPoint A.T.S) ∈ S from
      ⟨hr.le (Set.mem_range_self _),hη⟩)))

theorem family (G : Graph X) {L : Divisor X} {V : G.Y.S.Opens} (hg : G.Good L V)
    {w : G.Γ.S} (hv : G.q w ∈ V) (A : Curve G.Γ)
    (hw : G.q w ∈ Set.range (A.f ≫ G.q)) (ha : ¬ A.Vertical G.q) :
    ∃ (T B : Variety k) (b : T.S ⟶ G.Γ.S) (f : T.S ⟶ B.S) (j : B.S ⟶ G.Y.S),
      IsNormal T.S ∧ IsHProjective T.toSpec ∧ ProjectiveOver b ∧ ProjectiveOver f ∧
      IsClosedImmersion j ∧ b ≫ G.q = f ≫ j ∧
      topologicalKrullDim B.S = 1 ∧ w ∈ Set.range b ∧ Set.range A.f ⊆ Set.range b ∧
      Set.range (A.f ≫ G.q) = Set.range j ∧
      ∀ z, G.q z ∈ Set.range j → G.q z ∈ V → z ∈ Set.range b := by
  obtain ⟨T,B,b,f,j,ht,hp,hb,_,hf,hj,he⟩ := familyFinite G hg hv A hw ha
  exact ⟨T,B,b,f,j,ht,hp,hb,hf,hj,he⟩

end BCHM.NR.Parameters
end
