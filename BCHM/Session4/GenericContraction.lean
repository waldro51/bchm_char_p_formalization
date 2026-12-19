module

public import BCHM.Session4.MultisectionComponent
public import BCHM.Session4.FlatMain
public import BCHM.Session4.StageFlatDimension
public import BCHM.Session4.Stein
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! Descent from a generic contraction of smaller dimension. Choose
a multisection and flatten the component containing its diagonal.
Taking the Stein factor after normalization keeps that diagonal
dominant over the new base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective Order
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] {d : ℕ} {C Z M D B U : Variety k}

theorem normalizedMultisection (f : C.S ⟶ Z.S) (hf : ProjectiveOver f)
    (hs : Function.Surjective f) :
    ∃ (M : Variety k) (i : M.S ⟶ C.S), IsNormal M.S ∧ ProjectiveOver i ∧
      Function.Surjective (i ≫ f) ∧ topologicalKrullDim M.S ≤ topologicalKrullDim Z.S := by
  have := isProper_of_isProjectiveMorphism _ hf.1
  have := finiteTypeStructure Z
  obtain ⟨R,hR,j,hj,hq,hd⟩ := closedMultisection f hs
  have hp := Resolution.finiteProjective (X := C) j
  have := LocallyOfFiniteType.isLocallyNoetherian j
  let N : Variety k := ⟨R,j ≫ C.toSpec,Resolution.quasiProjective_comp (X := C) j hp⟩
  obtain ⟨M,a,hm,_⟩ := Resolution.normalization N
  refine ⟨M,a.f ≫ j,hm,⟨IsProjectiveMorphism.comp a.projective.1 hp,?_⟩,?_,?_⟩
  · rw [Category.assoc]
    exact a.projective.2
  · rw [Category.assoc]
    exact hq.comp (Resolution.surjective a)
  · rw [dimensionOfModification a]
    exact dimOfMultisection Z.toSpec (j ≫ f) hq hd

/-- Flatten only after taking the diagonal component. The normalization
is finite and the dimension bound excludes exceptional prime images. -/
theorem flattenPrimeCover [IsAlgClosed k] (m : D.S ⟶ M.S)
    (hm : ProjectiveOver m) (hM : IsNormal M.S) (hs : Function.Surjective m) :
    ∃ (B U : Variety k) (β : Modification B M) (e : U.S ⟶ D.S) (p : U.S ⟶ B.S)
      (V : M.S.Opens),
      IsProper e ∧ Function.Surjective e ∧ IsNormal U.S ∧ IsProper p ∧ Function.Surjective p ∧
      p ≫ β.f = e ≫ m ∧ genericPoint M.S ∈ V ∧ IsIso (β.f ∣_ V) ∧
      ∀ x : U.S, coheight x = 1 → coheight (p x) ≤ 1 := by
  have := isProper_of_isProjectiveMorphism _ hm.1
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf m
  have hη : genericPoint M.S ∈ V :=
    (genericPoint_specializes hV.nonempty.choose).mem_open V.isOpen hV.nonempty.choose_spec
  have hf : Flat (m ∣_ V) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using hflat
  obtain ⟨B,R,U,β,a,g,c,n,_,hiso,_,⟨hcomp,_⟩,hg,_,hu,_,hd,hfib⟩ :=
    Applications.flatMainTransform m hm hM hs V hη hf
  let p := c.f ≫ g
  let e := c.f ≫ a.f
  have he : p ≫ β.f = e ≫ m := by
    unfold p e
    rw [Category.assoc,Category.assoc,hcomp]
  have hp : ProjectiveOver p := ⟨IsProjectiveMorphism.comp c.projective.1 hg.1,by
    unfold p
    rw [Category.assoc,hg.2,c.projective.2]⟩
  have := isProper_of_isProjectiveMorphism _ hp.1
  have he' : IsProper e := isProper_of_isProjectiveMorphism _
    (IsProjectiveMorphism.comp c.projective.1 a.projective.1)
  have hsur : Function.Surjective e := (Resolution.surjective a).comp (Resolution.surjective c)
  have hp' : Function.Surjective p := by
    obtain ⟨x,hx⟩ := hs (genericPoint M.S)
    obtain ⟨u,rfl⟩ := hsur x
    refine properOntoOfGeneric p ⟨u,?_⟩
    refine uniqueAboveGeneric (𝟙 B.S) (fun b => ⟨b,rfl⟩) β.f
      (Resolution.surjective β) V hη hiso _ ?_
    rw [Category.id_comp,← Scheme.Hom.comp_apply,he]
    exact hx
  have hd' : topologicalKrullDim U.S = topologicalKrullDim B.S + n := by
    rw [dimensionOfModification c,dimensionOfModification a,dimensionOfModification β,hd]
  have hbound := fibreDimensionOfEquidimensional p hp n hfib
  exact ⟨B,U,β,e,p,V,he',hsur,hu,inferInstance,hp',he,hη,hiso,fun x hx =>
    imageCodim hp n hd' hbound ⟨x,hx⟩⟩

private theorem steinDimensions {T : Scheme.{u}} (ρ : T ⟶ B.S) [IsFinite ρ] :
    topologicalKrullDim T ≤ topologicalKrullDim B.S := by
  have := finiteTypeStructure B
  have h : ∀ y, topologicalKrullDim (ρ.fiber y) ≤ (0 : ℕ) := fun y => by
    simpa using topologicalKrullDim_zero_of_discreteTopology (ρ.fiber y)
  have hd := topologicalKrullDim_le_add_of_topologicalKrullDimAt_fiber_le k
    (ρ ≫ B.toSpec) B.toSpec ρ rfl
    (topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le ρ h) le_rfl
  simpa using hd

private theorem steinConnected {T : Scheme.{u}} (q : U.S ⟶ T)
    [GeometricallyConnected q] (t : T) : PreconnectedSpace (q.fiber t) := by
  let i := T.fromSpecResidueField t
  have := GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd q i)
  exact inferInstanceAs (PreconnectedSpace (pullback q i : Scheme.{u}))

theorem multisectionStein (p : U.S ⟶ B.S) [IsProper p] (hn : IsNormal U.S)
    (hs : Function.Surjective p) :
    ∃ (T : Scheme.{u}) (_ : IsIntegral T) (q : U.S ⟶ T) (ρ : T ⟶ B.S),
      IsProper q ∧ Function.Surjective q ∧ (∀ t : T, PreconnectedSpace (q.fiber t)) ∧
      IsFinite ρ ∧ Function.Surjective ρ ∧ q ≫ ρ = p := by
  obtain ⟨T,q,ρ,⟨H⟩⟩ := Stacks.SteinFactorization.exists_isSteinFactorization p
  have := H.geometricallyConnected
  have := H.structureSheaf
  have hi (V : T.Opens) : IsIso (q.app V) := by
    change IsIso (q.c.app (Opposite.op V))
    infer_instance
  obtain ⟨hT,_⟩ := normalTarget q q.surjective hi
  refine ⟨T,hT,q,ρ,H.isProper,q.surjective,steinConnected q,H.isFinite,?_,H.comp⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨q x,congrArg (fun f : U.S ⟶ B.S => f x) H.comp⟩

set_option maxHeartbeats 600000 in
/-- Relative generation from the component carrying the generic
diagonal. The component has been chosen before any flattening. -/
theorem FibreProblem.afterComponent [IsAlgClosed k] (ih : ConnectedCase k d)
    (P : FibreProblem k (d+1)) (hn : IsNormal P.X)
    (a : C.S ⟶ P.X) (ha : IsHProjective a) (hs : Function.Surjective a)
    (f : C.S ⟶ Z.S) (hf : ProjectiveOver f) (hf' : Function.Surjective f)
    (w : Z.S ⟶ P.Y) (he : f ≫ w = a ≫ P.π)
    (hg : TrivialPower P.L (f.fiberι (genericPoint Z.S) ≫ a))
    (i : M.S ⟶ C.S) (hM : IsNormal M.S) (hi : ProjectiveOver i)
    (hi' : Function.Surjective (i ≫ f)) (hd : topologicalKrullDim M.S ≤ d)
    (j : D.S ⟶ C.S) (m : D.S ⟶ M.S)
    (he' : j ≫ f = m ≫ i ≫ f) (hj : IsHProjective j) (hj' : Function.Surjective j)
    (hm : ProjectiveOver m) (hm' : Function.Surjective m)
    (hδ : multisectionDiagonal f i (genericPoint M.S) ∈ Set.range (pullback.lift j m he')) :
    P.Generated := by
  have := isProper_of_isProjectiveMorphism _ ha
  have := isProper_of_isProjectiveMorphism _ hf.1
  have := isProper_of_isProjectiveMorphism _ hj
  obtain ⟨B,U,β,e,p,V,hpe,hse,hu,hpp,hsp,hcomp,hη,hiso,hbound⟩ :=
    flattenPrimeCover m hm hM hm'
  obtain ⟨T,hT,q,ρ,hpq,hsq,hc,hρ,hsρ,hq⟩ := multisectionStein p hu hsp
  have := U.compact
  have hq' : q ≫ ρ ≫ β.f = e ≫ m := by rw [← Category.assoc,hq,hcomp]
  obtain ⟨W,hW,v,hv,hv'⟩ := liftMultisection f i j m he' hδ e hse q (ρ ≫ β.f) hq'
    (uniqueAboveGeneric ρ hsρ β.f (Resolution.surjective β) V hη hiso)
  let l := ρ ≫ β.f ≫ i
  have hl : IsHProjective l :=
    IsProjectiveMorphism.comp (Resolution.finiteProjective (X := B) ρ)
      (IsProjectiveMorphism.comp β.projective.1 hi.1)
  have hsl : Function.Surjective (l ≫ f) := by
    unfold l
    rw [Category.assoc,Category.assoc]
    exact (hi'.comp (Resolution.surjective β)).comp hsρ
  have ht : topologicalKrullDim T ≤ d := (steinDimensions ρ).trans (by
    rw [dimensionOfModification β]
    exact hd)
  have hd' : q ≫ l ≫ f = (e ≫ j) ≫ f := by
    unfold l
    rw [Category.assoc,Category.assoc,← Category.assoc ρ,← Category.assoc q,
      hq',Category.assoc,Category.assoc e j,he']
  refine P.multisectionCase ih hn a hs f hf' w he hg l hsl
    (IsProjectiveMorphism.comp (IsProjectiveMorphism.comp hl ha) P.projective)
    ht hu (e ≫ j) (hj'.comp hse) q hsq hd' hc ?_ v hv ?_
  · intro x hx
    apply primeOfFinite ρ
    rw [← Scheme.Hom.comp_apply,hq]
    exact hbound x hx
  · simpa only [l,Category.assoc] using hv'

/-- On a normal source the fibre criterion holds if the generic
semiample map, represented by a proper graph, has an image of dimension
at most the induction bound. No regular alteration is required. -/
theorem FibreProblem.fromGenericContraction [IsAlgClosed k] (ih : ConnectedCase k d)
    (P : FibreProblem k (d+1)) (hn : IsNormal P.X)
    (a : C.S ⟶ P.X) (ha : IsHProjective a) (hs : Function.Surjective a)
    (f : C.S ⟶ Z.S) (hf : ProjectiveOver f) (hf' : Function.Surjective f)
    (w : Z.S ⟶ P.Y) (he : f ≫ w = a ≫ P.π) (hd : topologicalKrullDim Z.S ≤ d)
    (hg : TrivialPower P.L (f.fiberι (genericPoint Z.S) ≫ a)) :
    P.Generated := by
  obtain ⟨M,i,hM,hi,hi',hMdim⟩ := normalizedMultisection f hf hf'
  obtain ⟨R,hR,j,m,he',hj,hj',hm,hm',hδ⟩ := multisectionComponent f hf.1 i hi.1 hi'
  have := isProper_of_isProjectiveMorphism _ hm
  have := LocallyOfFiniteType.isLocallyNoetherian m
  let D : Variety k := ⟨R,m ≫ M.toSpec,Resolution.quasiProjective_comp (X := M) m hm⟩
  exact FibreProblem.afterComponent (D := D) ih P hn a ha hs f hf hf' w he hg
    i hM hi hi' (hMdim.trans hd) j m he' hj hj' ⟨hm,rfl⟩ hm' hδ

end BCHM.BPF
end
