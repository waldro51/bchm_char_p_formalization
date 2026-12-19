module

public import BCHM.Session5.MovDescend
public import BCHM.Session5.MovSpecialize
public import BCHM.Session5.MovUpper
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Passing from the normalized very general fibre to relative bigness.
When there are no horizontal primes, every divisor is relatively big. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Specialize
open Session1 MovingJet
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ Y.S} {ζ : X.S ⟶ U.S}

theorem normalizedFibre (hp : ProjectiveOver π) (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hi : IsIrreducible (π ⁻¹' {π x})) (hn : π ⁻¹' {π x} ≠ {x}) :
    ∃ (W : Variety k) (f : W.S ⟶ X.S) (w : W.S) (n : ℕ),
      IsNormal W.S ∧ IsHProjective W.toSpec ∧ topologicalKrullDim W.S = ↑(n+1 : ℕ) ∧
      FiniteModel f ∧ f ≫ X.toSpec = W.toSpec ∧ Set.range f = π ⁻¹' {π x} ∧
      f w = x ∧ IsClosed ({w} : Set W.S) ∧ genericPoint W.S ≠ w := by
  let V := π ⁻¹' {π x}
  have hc := NR.closedImage π hp.2 x hx
  have hv : IsClosed V := hc.preimage π.continuous
  obtain ⟨η,hη⟩ := QuasiSober.sober hi hv
  obtain ⟨T,j,hj,hi',hV⟩ := NV.pointClosure η
  have hv' : Set.range j = V := hV.trans hη.def
  obtain ⟨W,a,hw,hfin⟩ := Resolution.normalization T
  let f := a.f ≫ j
  have hf : f ≫ X.toSpec = W.toSpec := by rw [show f = a.f ≫ j from rfl,Category.assoc,hj.2,a.projective.2]
  have hf' : Set.range f = V := by
    rw [show f = a.f ≫ j from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr (Resolution.surjective a),Set.image_univ,hv']
  have hpW : IsHProjective W.toSpec := by
    exact projectiveOverPoint (f ≫ π)
      ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective f) hp.1,
        by rw [Category.assoc,hp.2,hf]⟩ (π x) hc (fun y => hf'.le (Set.mem_range_self y))
  have hdim : topologicalKrullDim W.S = topologicalKrullDim V := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
    exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hv')).isHomeomorph.topologicalKrullDim_eq
  obtain ⟨w,hw'⟩ := hf'.ge (show x ∈ V from rfl)
  have hη' : genericPoint W.S ≠ w := by
    intro he
    refine hn (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr rfl))
    intro y hy
    obtain ⟨v,rfl⟩ := hf'.ge hy
    exact ((genericPoint_specializes v).map f.continuous).mem_closed hx
      ((congrArg f he).trans hw')
  have hd : 0 < topologicalKrullDim W.S := hdim.symm ▸ dimNontrivial hx rfl hi hn
  have he := dimensionNat W
  generalize (((topologicalKrullDim W.S).unbotD 0).toNat) = m at he
  cases m with
  | zero => simp [he] at hd
  | succ n =>
    exact ⟨W,f,w,n,hw,hpW,he,⟨inferInstance,T,j,a,hi',hj.2,rfl⟩,hf,hf',hw',
      closedAbove f x hx w hw',hη'⟩

theorem moveHorizontal (hp : ProjectiveOver π) (P : Prime X)
    (hP : π P.val = genericPoint Y.S) :
    VeryGeneral X (fun x => π ⁻¹' {π x} ≠ {x}) := by
  let T := closure ({P.val} : Set X.S)
  have hc : IsClosed T := isClosed_closure
  have hη : genericPoint X.S ∉ T := by
    intro h
    have he := ((specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes _)).eq
    have hp' := P.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hp'
    exact zero_ne_one hp'
  have := isProper_of_isProjectiveMorphism π hp.1
  refine (VeryGeneral.ofOpen (X := X) ⟨_,hc.isOpen_compl⟩ ⟨_,hη⟩).imp ?_
  intro x hx he
  have h : π x ∈ π '' T := (genericPoint_specializes (π x)).mem_closed (π.isClosedMap T hc)
    ⟨P.val,subset_closure (Set.mem_singleton _),hP⟩
  obtain ⟨z,hz,hz'⟩ := h
  exact hx ((show z = x from he.le hz') ▸ hz)

def Positive (π : X.S ⟶ Y.S) (D : Divisor X) (x : X.S) : Prop :=
  IsClosed ({x} : Set X.S) → ∀ (W : Variety k) (f : W.S ⟶ X.S) [AlgebraicGeometry.IsFinite f]
    (w : W.S) (n : ℕ), IsNormal W.S → IsHProjective W.toSpec →
      topologicalKrullDim W.S = ↑(n+1 : ℕ) → f ≫ X.toSpec = W.toSpec →
      (∀ u v, π (f u) = π (f v)) → f w = x → IsClosed ({w} : Set W.S) →
      genericPoint W.S ≠ w → ∀ L, Restricts f D L → ∃ v, IsVolume W (n+1) v ∧ 0 < v L

variable [IsAlgClosed k] [Uncountable k]

theorem bigOverContraction (hp : Contraction π) (hx : IsNormal X.S)
    {D : Divisor X} (hd : RCartier D) (h : VeryGeneral X (Positive π D)) :
    Big π D := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hp.1
  obtain ⟨α,hα⟩ := NR.genericFieldMap hp.1.2 hp.2.2.1.denseRange
  have hη := hα.generic
  by_cases hex : ∃ P : Prime X, π P.val = genericPoint Y.S
  swap
  · obtain ⟨F,hf,hF⟩ := clearAbove (D := D-H) hx hη
      (fun P hP => False.elim (hex ⟨P,hP⟩))
    simpa using bigTwist hp.1 hx hF hf hH one_pos
  obtain ⟨P,hP⟩ := hex
  obtain ⟨m,c,B,hB,rfl⟩ := hd
  let L : Fin (m+1) → Divisor X := Fin.cons H B
  let d : Fin (m+1) → ℝ := Fin.cons (0:ℝ) c
  have hc (j : Fin (m+1)) : Cartier (L j) := by
    cases j using Fin.cases
    · exact hH.1
    · exact hB _
  have he : (∑ j, d j • L j) = ∑ j, c j • B j := by simp [d,L,Fin.sum_univ_succ]
  obtain ⟨A⟩ := charts hc
  have ht := ((h.inter (dataAt A hp.1.2 hp.2.2.1)).inter
    (genericFibreDimension π hp hx)).inter (moveHorizontal hp.1 P hP)
  obtain ⟨T,hT,hx'⟩ := ht
  obtain ⟨x,_,hcl,h'⟩ := NR.avoidClosed T hT ⊤ ⟨genericPoint X.S,trivial⟩
  obtain ⟨⟨⟨hpos,hM⟩,hi,-⟩,hn⟩ := hx' x hcl h'
  obtain ⟨W,f,w,n,hw,hpw,hd,hf,hf',hr,he',hw',hη'⟩ :=
    normalizedFibre hp.1 x hcl hi hn
  have := hf.1
  obtain ⟨M⟩ := hM hcl f hf' hr
  have hy (y : W.S) : π (f y) = π x := hr.le (Set.mem_range_self _)
  rw [← he] at hpos ⊢
  exact M.big hf hf' hp.1 hx hη hw hpw hd hc hH d (hpos hcl W f w n hw hpw hd hf'
    (fun u v => (hy u).trans (hy v).symm) he' hw' hη')

theorem bigOverProjective (hp : ProjectiveOver ζ) (hx : IsNormal X.S)
    {D : Divisor X} (hd : RCartier D) (h : VeryGeneral X (Positive ζ D)) :
    Big ζ D := by
  obtain ⟨Y,π,g,hπ,hg,hfin,he⟩ := Applications.projectiveStein ζ hp hx
  subst ζ
  have h' : VeryGeneral X (Positive π D) := by
    refine h.imp ?_
    intro x hh hcl W f _ w n hw hpw hd hf hc
    exact hh hcl W f w n hw hpw hd hf (fun u v => congrArg g (hc u v))
  obtain ⟨A,ha,hA⟩ := bigOverContraction hπ hx hd h'
  have hv (C : Curve X) : C.Vertical (π ≫ g) ↔ C.Vertical π := by
    refine ⟨fun hh => ?_,fun hh u v => congrArg g (hh u v)⟩
    let y := genericPoint C.T.S
    have hC (u : C.T.S) : π (C.f y) = π (C.f u) :=
      (g.isDiscrete_preimage_singleton (g (π (C.f y)))).eq_of_specializes
        ((genericPoint_specializes u).map (C.f ≫ π).continuous) rfl (hh u y)
    exact fun u v => (hC u).symm.trans (hC v)
  have hc : Cone (π ≫ g) = Cone π := by simp only [Cone,ConeOn,hv]
  refine ⟨A,?_,hA⟩
  rw [ampleConeCriterion _ hp hx _ (ampleReal ha),hc]
  exact (ampleConeCriterion _ hπ.1 hx _ (ampleReal ha)).mp ha

end BCHM.NV.Specialize
end
