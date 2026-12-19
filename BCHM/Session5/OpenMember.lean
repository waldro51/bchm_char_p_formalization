module

public import BCHM.Session5.MemberClosure
public import BCHM.Session5.ParameterField
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Geometric independence on the generic flat locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X U W Y : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

private theorem stalkOpen {S T : Scheme.{u}} (j : S ⟶ T) [IsOpenImmersion j]
    {x : S} {y : T} (h : j x = y) :
    ∃ e : T.presheaf.stalk y ≃+* S.presheaf.stalk x,
      S.fromSpecStalk x ≫ j = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ T.fromSpecStalk y := by
  subst y
  exact ⟨(asIso (j.stalkMap x)).commRingCatIsoToRingEquiv,
    (Scheme.SpecMap_stalkMap_fromSpecStalk j).symm⟩

theorem genericOpenEquiv {T : Variety k} (j : T.S ⟶ Y.S) [IsOpenImmersion j]
    (hk : j ≫ Y.toSpec = T.toSpec) (h : DenseRange j) :
    ∃ e : Y.F ≃ₐ[k] T.F, FieldMap j e.toAlgHom := by
  obtain ⟨i,hi⟩ := genericFieldMap hk h
  obtain ⟨e,he⟩ := stalkOpen j hi.generic
  let a : Y.F →ₐ[k] T.F := {
    toRingHom := e.toRingHom
    commutes' := fieldCompatibility hk he }
  exact ⟨AlgEquiv.ofBijective a e.bijective,he⟩

section
variable {K E K' E' : Type u} [Field K] [Field E] [Field K'] [Field E']
  [Algebra k K] [Algebra k E] [Algebra k K'] [Algebra k E']

theorem GeometricIndependence.change {p : K →ₐ[k] E} {a : E →ₐ[k] Ω}
    (h : GeometricIndependence p a) (l : K ≃ₐ[k] K') (r : E ≃ₐ[k] E') :
    GeometricIndependence (r.toAlgHom.comp (p.comp l.symm.toAlgHom))
      (a.comp r.symm.toAlgHom) := by
  let q := r.toAlgHom.comp (p.comp l.symm.toAlgHom)
  let b := a.comp r.symm.toAlgHom
  have hle : (b.comp q).fieldRange ≤ (a.comp p).fieldRange := by
    rintro _ ⟨x,rfl⟩
    exact ⟨l.symm x,by simp [b,q]⟩
  intro n w hw d hd he
  refine h n (r.symm ∘ w) ?_ d (fun i => algebraicOfLe hle (hd i)) he
  intro c hc i
  have hz := congrArg r hc
  simp only [map_sum,map_mul,Function.comp_apply,AlgEquiv.apply_symm_apply,map_zero] at hz
  have hzi : l (c i) = 0 := hw (l ∘ c) (by simpa using hz) i
  exact (map_eq_zero_iff l l.injective).mp hzi

end

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem openMember {g : W.S ⟶ Y.S} (hg : ProjectiveOver g)
    {p : Y.F →ₐ[k] W.F} (hp : FieldMap g p)
    {a : W.F →ₐ[k] Ω} (ha : GeometricIndependence p a)
    {f : W.S ⟶ X.S} (hf : f ≫ X.toSpec = W.toSpec)
    {e : X.F →ₐ[k] W.F} (he : FieldMap f e)
    (β : Y.S ⟶ U.S) (hb : f ≫ π = g ≫ β)
    (hm : VeryGeneral Y (fun y => ∃ (C : Curve X) (j : C.T.S ⟶ W.S),
      Set.range j = g ⁻¹' {y} ∧ j ≫ f = C.f ∧ NullCurve G C))
    (t : X.F) (ht : e t ∉ p.fieldRange) :
    ∃ (F : Incidence G) (b : F.T.F →ₐ[k] Ω), b.comp F.pt = a.comp e ∧
      GeometricIndependence F.param b ∧ F.pt t ∉ F.param.fieldRange := by
  have := isProper_of_isProjectiveMorphism g hg.1
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf g
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  have hv := hV.nonempty
  have hw : ((g ⁻¹ᵁ V) : Set W.S).Nonempty := by
    obtain ⟨y,hy⟩ := hv
    exact ⟨genericPoint W.S,show g (genericPoint W.S) ∈ V by
      rw [hp.generic]
      exact (genericPoint_specializes y).mem_open V.isOpen hy⟩
  let A := openPart Y V hv
  let T := openPart W (g ⁻¹ᵁ V) hw
  letI := A.integral
  letI := T.integral
  letI := A.scalars
  letI := T.scalars
  let d : T.S ⟶ A.S := g ∣_ V
  let u : T.S ⟶ X.S := (g ⁻¹ᵁ V).ι ≫ f
  have hd : ProjectiveOver d := by
    refine ⟨?_,?_⟩
    · exact IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict g V) (Iso.refl _)
        (by simp [d]) (IsProjectiveMorphism.baseChange hg.1 V.ι)
    · change (g ∣_ V) ≫ V.ι ≫ Y.toSpec = (g ⁻¹ᵁ V).ι ≫ W.toSpec
      rw [morphismRestrict_ι_assoc,hg.2]
  have hD : DenseRange V.ι := by rw [DenseRange,Scheme.Opens.range_ι]; exact hV
  obtain ⟨l,hl⟩ := genericOpenEquiv (T := A) (Y := Y) V.ι rfl hD
  obtain ⟨r,hr⟩ := genericOpenEquiv (T := T) (Y := W) (g ⁻¹ᵁ V).ι rfl
    (by rw [DenseRange,Scheme.Opens.range_ι]; exact (g ⁻¹ᵁ V).isOpen.dense hw)
  let q := r.toAlgHom.comp (p.comp l.symm.toAlgHom)
  have hq : FieldMap d q := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,Category.assoc,hl,← Category.assoc (Spec.map _),← Spec.map_comp]
    have hqp : q.comp l.toAlgHom = r.toAlgHom.comp p := by ext z; simp [q]
    change T.S.fromSpecStalk (genericPoint T.S) ≫ (g ∣_ V) ≫ V.ι =
      Spec.map (CommRingCat.ofHom (q.comp l.toAlgHom).toRingHom) ≫ Y.S.fromSpecStalk _
    rw [hqp,morphismRestrict_ι]
    exact hp.comp hr
  have hu : u ≫ X.toSpec = T.toSpec := by unfold u; rw [Category.assoc,hf]
  have hb' : u ≫ π = d ≫ V.ι ≫ β := by
    change ((g ⁻¹ᵁ V).ι ≫ f) ≫ π = (g ∣_ V) ≫ V.ι ≫ β
    rw [Category.assoc,hb,morphismRestrict_ι_assoc]
  have hm' : VeryGeneral A (fun y => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
      Set.range j = d ⁻¹' {y} ∧ j ≫ u = C.f ∧ NullCurve G C) := by
    refine (hm.pull (X := A) V.ι rfl hD).imp ?_
    rintro y ⟨C,j,hj,hj',hn⟩
    obtain ⟨i,hi,hi'⟩ := liftMemberToOpen g V y C j hj
    refine ⟨C,i,hi',?_,hn⟩
    change i ≫ (g ⁻¹ᵁ V).ι ≫ f = C.f
    rw [← Category.assoc,hi,hj']
  have hgeom := ha.change l r
  let F : Incidence G := ⟨A,T,d,hd,hflat,u,hu,V.ι ≫ β,hb',q,r.toAlgHom.comp e,
    hq,he.comp hr,hm',hgeom.closed⟩
  refine ⟨F,a.comp r.symm.toAlgHom,?_,hgeom,?_⟩
  · change (a.comp r.symm.toAlgHom).comp (r.toAlgHom.comp e) = _
    ext z
    simp
  · rintro ⟨x,hx⟩
    exact ht (AlgHom.mem_fieldRange.mpr ⟨l.symm x,r.injective hx⟩)

end BCHM.NR
end
