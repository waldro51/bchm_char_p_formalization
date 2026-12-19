module

public import BCHM.Session2.ResolutionBundleCharts
import BCHM.Session1.Restriction
import BCHM.Session5.Centre
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Valuative description of regular functions on a projective chart.
We retain the local homomorphism to the valuation ring in the proof of
`Residues.centre`. It detects whether the centre lies over infinity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}


private theorem ring_facts {A K : Type u} [CommRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] [IsIntegrallyClosed A] :
    IsIntegrallyClosed (algebraMap A K).range ∧ IsFractionRing (algebraMap A K).range K := by
  let e : A ≃+* (algebraMap A K).range :=
    RingEquiv.ofLeftInverse (Function.leftInverse_invFun (IsFractionRing.injective A K))
  refine ⟨IsIntegrallyClosed.of_equiv e, IsFractionRing.of_field _ _ fun z => ?_⟩
  obtain ⟨r,s,_,he⟩ := IsFractionRing.div_surjective A z
  exact ⟨⟨_,r,rfl⟩,⟨_,s,rfl⟩,he.symm⟩

def ring (V : S.S.affineOpens) [Nonempty V.val] : Subring S.F :=
  (S.S.germToFunctionField V.val).hom.range

theorem ring_normal (hS : IsNormal S.S) (V : S.S.affineOpens) [Nonempty V.val] :
    IsIntegrallyClosed (ring (S := S) V) ∧ IsFractionRing (ring (S := S) V) S.F := by
  have : IsIntegrallyClosed Γ(S.S,V.val) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hS V (inferInstance : Nonempty V.val)
  have : IsFractionRing Γ(S.S,V.val) S.F := functionField_isFractionRing_of_isAffineOpen _ _ V.property
  exact ring_facts (A := Γ(S.S,V.val)) (K := S.F)

theorem stalk_normal (hT : IsNormal T.S) (x : T.S) : IsIntegrallyClosedIn (stalk x) T.F := by
  have : IsIntegrallyClosed (T.S.presheaf.stalk x) := IsNormal.stalk_normal _
  obtain ⟨h₁,h₂⟩ := ring_facts (A := T.S.presheaf.stalk x) (K := T.F)
  have : IsFractionRing (stalk x) T.F := h₂
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn T.F).mp h₁

theorem pull_section (π : T.S ⟶ S.S) (ι : S.F →+* T.F)
    (hι : ∀ f, RestrictsFunction π f (ι f)) {V : S.S.Opens} [Nonempty V]
    [Nonempty (π ⁻¹ᵁ V)] (c : Γ(S.S,V)) :
    T.S.germToFunctionField _ (π.app V c) = ι (S.S.germToFunctionField V c) := by
  obtain ⟨x,hx⟩ := Classical.arbitrary (π ⁻¹ᵁ V)
  apply restrictUnique _ (hι _)
  have h := Session1.restrict_germ π x (S.S.presheaf.germ V (π x) hx c)
  erw [S.S.algebraMap_germ_eq_germToFunctionField hx,π.germ_stalkMap_apply,
    T.S.algebraMap_germ_eq_germToFunctionField hx] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem centre (π : T.S ⟶ S.S) [UniversallyClosed π]
    (V : S.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)]
    (O : ValuationSubring T.F)
    (hO : ∀ c : Γ(S.S,V.1), T.S.germToFunctionField _ (π.app V.1 c) ∈ O) :
    ∃ x : T.S, π x ∈ V.1 ∧ (∀ f, Reg x f → f ∈ O) ∧
      ∀ f : T.F, f ≠ 0 → Reg x f⁻¹ → f ∈ O → Reg x f := by
  let j := RingHom.codRestrict (π.app V.1 ≫ T.S.germToFunctionField _).hom O hO
  let b : Γ(S.S,V.1) ⟶ CommRingCat.of O := CommRingCat.ofHom j
  let c : CommRingCat.of O ⟶ T.S.functionField := CommRingCat.ofHom (algebraMap O T.F)
  let u := T.S.fromSpecStalk (genericPoint T.S)
  let v := Spec.map b ≫ V.2.fromSpec
  have hη : π (genericPoint T.S) ∈ V.1 := by
    obtain ⟨x,hx⟩ := Classical.arbitrary (π ⁻¹ᵁ V.1)
    exact ((genericPoint_spec T.S).specializes trivial).mem_open (π ⁻¹ᵁ V.1).isOpen hx
  have sq : CommSq u (Spec.map c) π v := by
    constructor
    dsimp only [u,v]
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← V.2.fromSpecStalk_eq_fromSpecStalk hη,IsAffineOpen.fromSpecStalk,
      ← Spec.map_comp_assoc,← Spec.map_comp_assoc,Scheme.Hom.germ_stalkMap]
    rfl
  have hπ : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := inferInstance
    rw [show UniversallyClosed π = _ from congrArg
      (fun P : MorphismProperty Scheme => P π) UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨α,hα,hβ⟩ : sq.LiftStruct := (hπ ⟨O,T.F,u,v,sq⟩).exists_lift.some
  let x := α (IsLocalRing.closedPoint O)
  have h : genericPoint T.S ⤳ x := (genericPoint_spec T.S).specializes trivial
  have e : Scheme.stalkClosedPointTo α ≫ c = T.S.presheaf.stalkSpecializes h := by
    apply Spec.map_injective
    rw [← cancel_mono (T.S.fromSpecStalk x),Spec.map_comp,Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact (congrArg (Spec.map c ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk α)).trans hα
  have hmap (t : T.S.presheaf.stalk x) :
      ((Scheme.stalkClosedPointTo α t : O) : T.F) = algebraMap _ T.S.functionField t :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t
  refine ⟨x,?_,?_,?_⟩
  · change (α ≫ π) (IsLocalRing.closedPoint O) ∈ V.1
    rw [hβ]
    exact (show Set.range V.2.fromSpec ⊆ (V.1 : Set S.S) from V.2.range_fromSpec.le) ⟨_,rfl⟩
  · rintro _ ⟨t,rfl⟩
    rw [← hmap]
    exact (Scheme.stalkClosedPointTo α t).property
  · rintro f hf ⟨t,ht⟩ hw
    have hu : IsUnit (Scheme.stalkClosedPointTo α t : O) := by
      refine IsUnit.of_mul_eq_one ⟨f,hw⟩ (Subtype.ext ?_)
      change ((Scheme.stalkClosedPointTo α t : O) : T.F) * f = 1
      rw [hmap,ht,inv_mul_cancel₀ hf]
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp
      ((isUnit_map_iff (Scheme.stalkClosedPointTo α).hom t).mp hu)
    refine ⟨a,?_⟩
    apply mul_left_cancel₀ (inv_ne_zero hf)
    rw [← ht,← map_mul,ha,map_one,ht,inv_mul_cancel₀ hf]

namespace Frame.Model
variable {F : Frame N d} (M : F.Model)

theorem regular_iff_integral (hn : IsNormal S.S) (σ : Bool) (i : F.I)
    (V : S.S.affineOpens) [Nonempty V.val] (hV : V.val ≤ F.U i) (f : M.T.F) :
    (∀ x ∈ M.U σ, M.π x ∈ V.val → Reg x f) ↔
    IsIntegral (Subring.closure (((ring (S := S) V).map M.ι : Set M.T.F) ∪ {M.r σ i})) f := by
  let A := ring (S := S) V
  let B := (A.map M.ι : Set M.T.F) ∪ {M.r σ i}
  have := isProper_of_isProjectiveMorphism _ M.projective.1
  constructor
  · intro h
    have : Nonempty (M.π ⁻¹ᵁ V.val) := by
      refine ⟨⟨genericPoint M.T.S,?_⟩⟩
      change M.π (genericPoint M.T.S) ∈ V.val
      rw [M.dominant]
      obtain ⟨y,hy⟩ := Classical.arbitrary V.val
      exact (genericPoint_specializes y).mem_open V.val.isOpen hy
    change f ∈ (integralClosure (Subring.closure B) M.T.F).toSubring
    rw [← iInf_valuationSubring_superset,Subring.mem_iInf]
    rintro ⟨O,ho⟩
    obtain ⟨x,hx,hx',hx''⟩ := centre M.π V O (fun c => by
      rw [pull_section M.π M.ι M.pull]
      exact ho (Or.inl ⟨_,⟨c,rfl⟩,rfl⟩))
    apply hx' _ (h x _ hx)
    rcases M.covered hn x σ with hh|hh
    · exact hh
    apply (M.locus hn (hV hx) σ).mpr
    apply hx'' _ (M.r_ne σ i) _ (ho (Or.inr rfl))
    rw [← M.r_inv]
    exact (M.locus hn (hV hx) (!σ)).mp hh
  intro h x hx hVx
  have := stalk_normal M.normal x
  have hsub : Subring.closure B ≤ stalk x := by
    apply Subring.closure_le.mpr
    rintro _ (⟨c,⟨r,rfl⟩,rfl⟩|ht)
    · exact reg_pull M.π M.ι M.pull x
        ⟨_,S.S.algebraMap_germ_eq_germToFunctionField hVx r⟩
    · obtain rfl : _ = M.r σ i := ht
      exact (M.locus hn (hV hVx) σ).mp hx
  exact Subring.integralClosure_subring_le_iff.mpr hsub h

end Frame.Model

end BCHM.Comparison.BundleModel
end
