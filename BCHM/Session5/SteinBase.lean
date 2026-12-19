module

public import BCHM.Session5.MovStrict
public import BCHM.Types.Nonvanishing
public import BCHM.Session1.CurveBounds
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability

/-! The Stein base of a system trivial over a dense open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Z U : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem fieldDegreeOne [IsAlgClosed k] (C : Curve X) (P : Prime C.T) :
    fieldDegree C.T P = 1 := by
  have h := curve_residue_one C P
  rw [Scheme.Hom.residueDegree_eq_finrank] at h
  exact h

theorem zeroOnDegree [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : ZeroOn D C) : degree C D = 0 := by
  obtain ⟨M,hm,h0⟩ := hd
  rw [degree_value hx C hm,total_eq]
  simpa [fieldDegreeOne C] using h0

theorem amplePositiveDegree [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {A : Divisor X} (ha : Ample π A) (hv : C.Vertical π) : 0 < degree C A := by
  obtain ⟨r,c,B,hB,rfl⟩ := ha
  rw [degree_sum hx C _ _ (fun i => realSmul (realCartier (hB i).2.1) (c i))]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [degree_smul hx C (realCartier (hB i).2.1)]
  exact mul_pos (hB i).1 (ample_degree hx (hB i).2 hv)

theorem finiteFibreNoCurve (hπ : ProjectiveOver π)
    (x : U.S) (hx : IsClosed ({x} : Set U.S))
    (hn : ∀ C : Curve X, (∀ t : C.T.S, π (C.f t) = x) → False) :
    (π ⁻¹' {x}).Finite := by
  let V := π ⁻¹' {x}
  have hv : IsClosed V := hx.preimage π.continuous
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have : NoetherianSpace V := NoetherianSpace.set V
  have hcomp (B : Set V) (hb : B ∈ irreducibleComponents V) :
      (Subtype.val '' B).Finite := by
    have hir : IsIrreducible (Subtype.val '' B) :=
      hb.1.image _ continuous_subtypeVal.continuousOn
    have hcl := hv.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ hb)
    obtain ⟨y,hy⟩ := QuasiSober.sober hir hcl
    obtain ⟨T,j,hj,hi,he⟩ := pointClosure y
    have hr : Set.range j = Subtype.val '' B := he.trans hy.def
    have hm (t : T.S) : π (j t) = x := by
      obtain ⟨v,_,h⟩ := hr.le (Set.mem_range_self t)
      rw [← h]
      exact v.property
    have hp : ProjectiveOver (j ≫ π) :=
      ⟨IsProjectiveMorphism.comp hj.1 hπ.1,by rw [Category.assoc,hπ.2,hj.2]⟩
    have ht := projectiveOverPoint _ hp x hx hm
    have := NR.varietyFiniteType T
    have := LocallyOfFiniteType.jacobsonSpace T.toSpec
    obtain ⟨a,_,ha⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := T.S))
      isClosed_univ.isLocallyClosed
    refine (Set.finite_singleton (j a)).subset ?_
    rw [← hr]
    rintro _ ⟨b,rfl⟩
    by_contra h
    have ha' := mem_closedPoints_iff.mp ha
    obtain ⟨b',hb',hc⟩ := nonempty_inter_closedPoints
      (Z := ({a} : Set T.S)ᶜ) ⟨b,fun e => h (congrArg j e)⟩
      ha'.isOpen_compl.isLocallyClosed
    obtain ⟨C,_,_⟩ := throughPair T ht hc ha hb'
    obtain ⟨u,v,hne⟩ := C.nonconstant
    exact hn ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,by rw [Category.assoc,hj.2,C.overK],
      ⟨u,v,fun e => hne (j.isClosedEmbedding.injective e)⟩⟩ (fun t => hm (C.f t))
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion hcomp).subset ?_
  intro w hw
  let z : V := ⟨w,hw⟩
  exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z,
    z,mem_irreducibleComponent,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem birationalOfFiniteFibre (hπ : Contraction π)
    (g : X.S ⟶ Z.S) (hg : Contraction g) (hζ : ProjectiveOver ζ) (hc : g ≫ ζ = π)
    (x : U.S) (hx : (ζ ⁻¹' {x}).Finite) : ∃ b : Modification Z U, b.f = ζ := by
  have := isProper_of_isProjectiveMorphism ζ hζ.1
  obtain ⟨O,ho,hh⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton ζ x hx
  obtain ⟨V,hv,hxV,hvo⟩ := exists_isAffineOpen_mem_and_subset ho
  have hfin : AlgebraicGeometry.IsFinite (ζ ∣_ V) := by
    have h := IsZariskiLocalAtTarget.restrict (P := @AlgebraicGeometry.IsFinite)
      hh (O.ι ⁻¹ᵁ V)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite)
      (morphismRestrictRestrict _ _ _),Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,inf_eq_right.mpr (show V ≤ O from hvo)] at h
    exact h
  have hi : IsIso (ζ.app V) := by
    have h := hπ.2.2.2 V
    rw [← hc,Scheme.Hom.comp_app] at h
    have := hg.2.2.2 (ζ ⁻¹ᵁ V)
    exact IsIso.of_isIso_comp_right (ζ.app V) (g.app _)
  have hIso : IsIso (ζ ∣_ V) := by
    have : IsAffine V.toScheme := hv
    have hu := isAffine_of_isAffineHom (ζ ∣_ V)
    have hiff : IsIso (ζ ∣_ V) ↔ IsIso (ζ.app V) := by
      refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
        (and_iff_right hu).trans ?_
      rw [Scheme.Hom.app_eq_appLE]
      simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
      congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
    exact hiff.mpr hi
  obtain ⟨w,rfl⟩ := hπ.2.2.1 x
  refine Resolution.modification_of_birational ζ hζ
    (isBirational_of_isIso_morphismRestrict ζ V hIso ?_ ?_)
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    rw [← hc] at hxV
    exact (genericPoint_specializes (g w)).mem_open (ζ ⁻¹ᵁ V).isOpen hxV
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    exact (genericPoint_specializes _).mem_open V.isOpen hxV

end BCHM.NV
end
