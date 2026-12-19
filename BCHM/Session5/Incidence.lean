module

public import BCHM.Types.NefReduction
public import BCHM.Session5.IncidenceLift

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable [alg : IsAlgClosed k] [unc : Uncountable k]
attribute [local instance] Variety.scalars

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
include alg unc in
theorem incidenceFamilyWith (G : ℕ → Polarized π) (P : Curve X → Prop)
    (h : ∃ (B T : Variety k) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (β : B.S ⟶ U.S),
      ProjectiveOver g ∧ Flat g ∧ h ≫ X.toSpec = T.toSpec ∧
      h ≫ π = g ≫ β ∧ DenseRange h ∧
      VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
        Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ NullCurve G C ∧ P C)) :
    ∃ F : Incidence G, VeryGeneral F.B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ F.T.S),
      Set.range j = F.g ⁻¹' {b} ∧ j ≫ F.eval = C.f ∧ NullCurve G C ∧ P C) := by
  obtain ⟨B,T,g,h,β,hg,_,hk,hb,hd,hm⟩ := h
  have := isProper_of_isProjectiveMorphism g hg.1
  have hsur : Function.Surjective g := by
    intro b
    by_contra he
    let V : B.S.Opens := ⟨(Set.range g)ᶜ,g.isClosedMap.isClosed_range.isOpen_compl⟩
    obtain ⟨D,hD,hm⟩ := hm
    obtain ⟨y,hy,hc,hy'⟩ := avoidClosed D hD V ⟨b,he⟩
    obtain ⟨C,j,hj,_⟩ := hm y hc hy'
    exact hy ⟨j (genericPoint C.T.S),hj.le (Set.mem_range_self _)⟩
  obtain ⟨W,a,hw,_⟩ := Resolution.normalization T
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have ha := Resolution.surjective a
  have hp : ProjectiveOver (a.f ≫ g) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hg.1,by rw [Category.assoc,hg.2,a.projective.2]⟩
  obtain ⟨Z,f,v,hf,hv,hi,he⟩ := Applications.projectiveStein _ hp hw
  have hs : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := hsur y
    obtain ⟨w,rfl⟩ := ha x
    exact ⟨f w,congrArg (fun l : W.S ⟶ B.S => l w) he⟩
  obtain ⟨O,ho,hiso⟩ := isoOpenOfBirational a.f a.birational
  have hO : VeryGeneral W (fun w => a.f w ∈ O) := by
    refine ⟨fun _ => ((a.f ⁻¹ᵁ O) : Set W.S)ᶜ,
      fun _ => ⟨(a.f ⁻¹ᵁ O).isOpen.isClosed_compl,?_⟩,fun _ _ hx => not_not.mp (hx 0)⟩
    obtain ⟨x,hx⟩ := ho
    obtain ⟨w,rfl⟩ := ha x
    exact fun h => h.ge (Set.mem_univ w) hx
  have hZ := (hm.pull v hv.2 hs.denseRange).inter
    (hO.push f hf.1.2 hf.2.2.1.denseRange)
  obtain ⟨V,hV,hflat,hirr⟩ := Applications.spreadIrreducible f hf hw
  have hv' : (V : Set Z.S).Nonempty := ⟨_,hV⟩
  have ht : ((f ⁻¹ᵁ V) : Set W.S).Nonempty := by
    obtain ⟨w,hh⟩ := hf.2.2.1 (genericPoint Z.S)
    exact ⟨w,show f w ∈ V from hh.symm ▸ hV⟩
  let A := openPart Z V hv'
  let R := openPart W (f ⁻¹ᵁ V) ht
  let d : R.S ⟶ A.S := f ∣_ V
  let e : R.S ⟶ X.S := (f ⁻¹ᵁ V).ι ≫ a.f ≫ h
  let b : A.S ⟶ U.S := V.ι ≫ v ≫ β
  have hc : Contraction d := contractionOpen hf V hv' ht
  have heK : e ≫ X.toSpec = R.toSpec := by
    unfold e
    rw [Category.assoc,Category.assoc,hk,a.projective.2]
  have hB : e ≫ π = d ≫ b := by
    change ((f ⁻¹ᵁ V).ι ≫ a.f ≫ h) ≫ π = (f ∣_ V) ≫ V.ι ≫ v ≫ β
    rw [Category.assoc,Category.assoc,hb,morphismRestrict_ι_assoc,
      ← Category.assoc f,he,Category.assoc]
  have hd' : DenseRange e := by
    have hu : DenseRange (f ⁻¹ᵁ V).ι := by
      rw [DenseRange,Scheme.Opens.range_ι]
      exact (f ⁻¹ᵁ V).isOpen.dense ht
    exact hd.comp (ha.denseRange.comp hu a.f.continuous) h.continuous
  obtain ⟨param,hparam⟩ := genericFieldMap hc.1.2 hc.2.2.1.denseRange
  obtain ⟨pt,hpt⟩ := genericFieldMap heK hd'
  suffices members : VeryGeneral A (fun y => ∃ (C : Curve X) (j : C.T.S ⟶ R.S),
      Set.range j = d ⁻¹' {y} ∧ j ≫ e = C.f ∧ NullCurve G C ∧ P C) by
    have generic : VeryGeneral A (fun y => ∃ (C : Curve X) (j : C.T.S ⟶ R.S),
        Set.range j = d ⁻¹' {y} ∧ j ≫ e = C.f ∧ NullCurve G C) := by
      refine members.imp ?_
      rintro y ⟨C,j,hj,he',hn,_⟩
      exact ⟨C,j,hj,he',hn⟩
    exact ⟨⟨A,R,d,hc.1,hflat,e,heK,b,hB,param,pt,hparam,hpt,generic,
      hparam.algebraic_mem hc (normalOpenPart _ hw _)⟩,members⟩
  have hdV : DenseRange V.ι := by
    rw [DenseRange,Scheme.Opens.range_ι]
    exact V.isOpen.dense hv'
  refine (hZ.pull (X := A) V.ι rfl hdV).imp ?_
  rintro y ⟨⟨C,j,hj,hc',hn⟩,w,_,hfw,how⟩
  have hir := irreducibleOverOpen f V hirr y.val y.property
  obtain ⟨i,hir',hi'⟩ := liftSteinMember a g h hk f v he O y.val w hfw how hir C j hj hc'
  obtain ⟨l,hl,hl'⟩ := liftMemberToOpen f V y C i hir'
  refine ⟨C,l,hl',?_,hn⟩
  change l ≫ (f ⁻¹ᵁ V).ι ≫ a.f ≫ h = C.f
  rw [← Category.assoc,hl,← Category.assoc,hi',hc']

include alg unc in
-- @proof nr:incidence | 11141 | hard
/-- From a covering family one can retain a dominant incidence family
with parameter field relatively algebraically closed in the total field. -/
theorem incidenceFamily (hπ : ProjectiveOver π) (G : ℕ → Polarized π)
    (h : NullFamily G) : Nonempty (Incidence G) := by
  obtain ⟨B,T,g,h,β,hg,hg',hk,hb,hd,hm⟩ := h
  suffices ∃ F : Incidence G, VeryGeneral F.B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ F.T.S),
      Set.range j = F.g ⁻¹' {b} ∧ j ≫ F.eval = C.f ∧ NullCurve G C ∧ True) from
    ⟨this.choose⟩
  apply incidenceFamilyWith G (fun _ => True)
  refine ⟨B,T,g,h,β,hg,hg',hk,hb,hd,hm.imp ?_⟩
  rintro y ⟨C,j,hj,he,hn⟩
  exact ⟨C,j,hj,he,hn,trivial⟩

end BCHM.NR
end
end
