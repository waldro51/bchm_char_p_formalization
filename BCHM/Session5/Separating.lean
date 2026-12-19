module

public import BCHM.Session5.MovProper
public import BCHM.Session5.OpenMember

/-! Geometrically integral families detect the same rational functions as the
original incidences. In particular no separability assumption on the
original families is needed in the maximal endpoint argument. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Cardinal
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X U : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

def Universal (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] : Prop :=
  ∀ n : ℕ, ∃ t : Fin n → Ω, AlgebraicIndependent k t

theorem universalTrdeg (hΩ : Universal k Ω) : ℵ₀ ≤ Algebra.trdeg k Ω := by
  refine aleph0_le.mpr fun n => ?_
  obtain ⟨t,ht⟩ := hΩ n
  simpa using ht.lift_cardinalMk_le_trdeg

theorem liftGenericEndpoint [IsAlgClosed Ω] (hΩ : Universal k Ω) (F : Incidence G)
    (y : X.F →ₐ[k] Ω) : ∃ a : F.T.F →ₐ[k] Ω, a.comp F.pt = y := by
  have := functionFieldFinite X
  have := functionFieldFinite F.T
  exact extendPoint (universalTrdeg hΩ) F.pt y

private theorem endpointAlgebraic (x z : X.F →ₐ[k] Ω) (he : EndpointDimension x z = 0)
    (t : X.F) : IsAlgebraic x.fieldRange (z t) := by
  let D := IntermediateField.adjoin x.fieldRange (Set.range z)
  have : Algebra.IsAlgebraic x.fieldRange D := trdeg_eq_zero_iff.mp he
  let u : D := ⟨_,IntermediateField.subset_adjoin _ _ (show z t ∈ Set.range z from ⟨t,rfl⟩)⟩
  exact (Algebra.IsAlgebraic.isAlgebraic u).algHom D.val

theorem positiveEdgeOfGeometric [IsAlgClosed Ω] (hΩ : Universal k Ω)
    (x : X.F →ₐ[k] Ω) (F : Incidence G) (a : F.T.F →ₐ[k] Ω) (ha : a.comp F.pt = x)
    (hi : GeometricIndependence F.param a) (t : X.F) (ht : F.pt t ∉ F.param.fieldRange) :
    ∃ y, Edge G x y ∧ 0 < EndpointDimension x y := by
  have := functionFieldFinite X
  have := functionFieldFinite F.T
  have := functionFieldFinite F.B
  obtain ⟨b,D,hx,hd,hp,h⟩ := freshMember (universalTrdeg hΩ) F.param a x
  refine ⟨b.comp F.pt,⟨F,a,b,ha,rfl,hp,h.independent hd hi⟩,pos_iff_ne_zero.mpr ?_⟩
  intro he
  exact ht (F.geom _ (h.algebraic _ (algebraicOfLe hx (endpointAlgebraic x _ he t))))

/-- The incidence needed for a single function can be replaced by any
geometric family on which this function still varies. -/
def SeparatingMembers (G : ℕ → Polarized π) (Ω : Type u) [Field Ω] [Algebra k Ω] : Prop :=
  ∀ (y : X.F →ₐ[k] Ω) (t : X.F), t ∉ constants G →
    ∃ (F : Incidence G) (a : F.T.F →ₐ[k] Ω), a.comp F.pt = y ∧
      GeometricIndependence F.param a ∧ F.pt t ∉ F.param.fieldRange

theorem edgeOfSeparating [IsAlgClosed k] [Uncountable k] [IsAlgClosed Ω]
    (hΩ : Universal k Ω) (hπ : ProjectiveOver π) (h : NullFamily G)
    (x : X.F →ₐ[k] Ω) (hs : SeparatingMembers G Ω) :
    ∃ y, Edge G x y ∧ 0 < EndpointDimension x y := by
  have hn := (constants_spec G).proper hπ h
  obtain ⟨t,ht⟩ : ∃ t, t ∉ constants G := by
    by_contra! ht
    exact hn (top_unique fun t _ => ht t)
  obtain ⟨F,a,ha,hi,ht⟩ := hs x t ht
  exact positiveEdgeOfGeometric hΩ x F a ha hi t ht

private theorem changeMembers [IsAlgClosed k] (F : Incidence G)
    {Y W : Variety k} (d : Y.S ⟶ F.B.S) (hd : ProjectiveOver d) (hd' : DenseRange d)
    (i : W.S ⟶ pullback F.g d) [IsClosedImmersion i]
    (hinf : ∀ y, ((i ≫ pullback.snd F.g d) ⁻¹' {y}).Infinite) :
    VeryGeneral Y (fun y => ∃ (C : Curve X) (l : C.T.S ⟶ W.S),
      Set.range l = (i ≫ pullback.snd F.g d) ⁻¹' {y} ∧
      l ≫ (i ≫ pullback.fst F.g d) ≫ F.eval = C.f ∧ NullCurve G C) := by
  obtain ⟨D,hD,hm⟩ := F.generic.pull d hd.2 hd'
  refine ⟨D,hD,fun y hy h => ?_⟩
  obtain ⟨C,j,hj,he,hn⟩ := hm y hy h
  have hk : j ≫ F.T.toSpec = C.T.toSpec := by
    rw [← F.overK,← Category.assoc,he,C.overK]
  have hnc : ∃ u v : C.T.S, j u ≠ j v := by
    obtain ⟨u,v,h⟩ := C.nonconstant
    rw [← he] at h
    exact ⟨u,v,fun e => h (congrArg F.eval e)⟩
  let C' : Curve F.T := ⟨C.T,C.normal,C.dim,C.proper,j,hk,hnc⟩
  obtain ⟨l,hl,hl'⟩ := liftParameterMember F.projective d hd i y hy (hinf y) C' hj
  refine ⟨C,l,hl',?_,hn⟩
  rw [← Category.assoc,hl]
  exact he

set_option maxHeartbeats 1400000 in
theorem separatingMembers [IsAlgClosed k] [IsAlgClosed Ω]
    (G : ℕ → Polarized π) (hΩ : Universal k Ω) : SeparatingMembers G Ω := by
  intro y t ht
  rw [constants_spec G] at ht
  obtain ⟨F,ht⟩ := not_forall.mp ht
  have := functionFieldFinite F.T
  obtain ⟨e,he⟩ := liftGenericEndpoint hΩ F y
  obtain ⟨n,s,hs,hind⟩ := parameterCoordinates (e.comp F.param).fieldRange e
  obtain ⟨Y,d,b,u,hd,hu,hb,hL,hS⟩ := algebraicParameterModel (e.comp F.param) s hs
  obtain ⟨W,i,a,j,p,hi,hg,hk,hj,hp,ha,ha',hw⟩ :=
    memberClosure F.projective hd F.gField hu e b hb
  have hgeom : GeometricIndependence p a := by
    refine hind p a ?_ ?_ ?_ <;> rw [ha']
    · exact hL
    · exact hS
    · exact hw
  have htr : ¬ IsAlgebraic p.fieldRange (j (F.pt t)) := by
    intro h
    apply ht
    apply F.geom
    apply (algebraicImage F.param e _).mpr
    apply algebraicComposite hL
    have h' := (algebraicImage p a _).mp h
    rw [ha',← AlgHom.comp_apply,ha] at h'
    exact h'
  have hd' : DenseRange d := fun z => (genericPoint_specializes z).mem_closed
    isClosed_closure (subset_closure ⟨_,hu.generic⟩)
  have hm := changeMembers F d hd hd' i (infiniteMember hg hp _ htr)
  have hk' : ((i ≫ pullback.fst F.g d) ≫ F.eval) ≫ X.toSpec = W.toSpec := by
    rw [Category.assoc,F.overK,hk]
  have hb' : ((i ≫ pullback.fst F.g d) ≫ F.eval) ≫ π =
      (i ≫ pullback.snd F.g d) ≫ d ≫ F.β := by
    rw [Category.assoc,F.overBase,Category.assoc,pullback.condition_assoc,Category.assoc]
  rw [← he,← ha]
  exact openMember hg hp hgeom hk' (F.evalField.comp hj) (d ≫ F.β) hb' hm t
    (fun h => htr (algebraicIn h))

end BCHM.NR
end
