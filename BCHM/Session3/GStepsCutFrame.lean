module

public import BCHM.Session3.GStepsTransport
import BCHM.Session3.Exterior
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.AdjunctionResidue
import BCHM.Session1.Restriction

/-! Descending the residue frame along a projective modification.
Only stalks at the generic points of the two strict transforms occur
in the descent of the rational functions defining this frame. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {a : Modification W X} {P : Prime X} {E : Prime W}
    {N : PrimeNormalization P} {M : PrimeNormalization E}
    {b : Modification M.T N.T}

attribute [local instance] Variety.scalars

theorem descend_form (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {d : ℕ} (t : Fin d → X.F) (u : X.F) {L : Divisor W} {K : Divisor X}
    (h : FormDivisor (a.pull ∘ t) (a.pull u) L) (hk : PushesTo a L K) :
    FormDivisor t u K := by
  obtain ⟨hd,hw',hL⟩ := h
  have hdim : topologicalKrullDim X.S = d := (dimensionOfModification a).symm.trans hd
  have hω : u • Adjunction.wedge X t ≠ 0 := by
    let e : X.F ≃ₐ[k] W.F := AlgEquiv.ofCommutes a.pull a.pull_constants
    obtain ⟨g,hs,hg⟩ := exterior_transport e d
    have hzero : g 0 = 0 := by simpa using hs (0 : X.F) 0
    intro hz
    apply hw'
    have he := congrArg g hz
    rw [hs,hzero] at he
    unfold Adjunction.wedge at he
    rw [hg] at he
    exact he
  obtain ⟨_,ν,_,hν,hord⟩ := a.liftFrame hx hw hdim _ hω
  have hu : u ≠ 0 := fun h => hω (by rw [h,zero_smul])
  have he : a.pull u • Adjunction.wedge W (a.pull ∘ t) = ν := by
    have hh : Adjunction.wedge W (a.pull ∘ t) = a.pull u⁻¹ • ν :=
      hν t u⁻¹ (by rw [inv_smul_smul₀ hu])
    rw [hh,map_inv₀,smul_inv_smul₀ ((map_ne_zero a.pull).mpr hu)]
  refine ⟨hdim,hω,fun P => ?_⟩
  obtain ⟨E,hE⟩ := (a.primeOver hx P).exists
  obtain ⟨m,hm,hle⟩ := hL E
  refine ⟨m,(hk P E hE).symm.trans hm,?_⟩
  change IsLeast (frameOrders E (a.pull u • Adjunction.wedge W (a.pull ∘ t))) (-m) at hle
  rw [he,hord E P hE] at hle
  exact hle

theorem descend_restriction (hx : IsNormal X.S) (he : a.f E.val = P.val)
    (hsq : M.ν ≫ a.f = b.f ≫ N.ν) {u : X.F} {v : N.T.F}
    (h : RestrictsFunction M.ν (a.pull u) (b.pull v)) :
    RestrictsFunction N.ν u v := by
  have hreg : a.pull u ∈ Set.range (algebraMap (W.S.presheaf.stalk E.val) W.S.functionField) := by
    rw [← (generic_prime M).1]
    obtain ⟨s,hs,_⟩ := h
    exact ⟨s,hs⟩
  have hreg' := (a.pull_regular_iff hx E P he u).mp hreg
  rw [← (generic_prime N).1] at hreg'
  obtain ⟨s,hs⟩ := hreg'
  have hr : RestrictsFunction N.ν u (N.ν.stalkMap (genericPoint N.T.S) s) := ⟨s,hs,rfl⟩
  have hv := b.pull.injective (restrict_unique h (Adjunction.restrictionSquare b a hsq hr))
  rw [hv]
  exact hr

theorem descend_residue (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hE : a.f E.val = P.val) (hsq : M.ν ≫ a.f = b.f ≫ N.ν)
    {K : Divisor X} {L : Divisor N.T} {J : Divisor W} {D : Divisor M.T}
    (h : ResiduePair M J D) (hJ : PushesTo a J K) (hD : PushesTo b D L) :
    ResiduePair N K L := by
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,hK,hL⟩ := h
  refine ⟨d,a.pull.symm e,a.pull.symm u,b.pull.symm v,a.pull.symm ∘ t,b.pull.symm ∘ s,
    ?_,?_,(map_ne_zero b.pull.symm).mpr hv,fun i => ?_,?_,?_⟩
  · rw [← a.ord_pull hx hw E P hE,RingEquiv.apply_symm_apply,he]
  · apply descend_restriction hx hE hsq
    simpa using hu
  · apply descend_restriction hx hE hsq
    simpa using ht i
  · refine descend_form a hx hw _ _ ?_ hJ
    rw [map_div₀,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
      show a.pull ∘ (Fin.cons (α := fun _ => X.F) (a.pull.symm e) (a.pull.symm ∘ t)) =
        Fin.cons (α := fun _ => W.F) e t by
          funext i; cases i using Fin.cases <;> simp]
    exact hK
  · refine descend_form b N.normal M.normal _ _ ?_ hD
    rw [RingEquiv.apply_symm_apply,show b.pull ∘ (b.pull.symm ∘ s) = s by funext i; simp]
    exact hL

end BCHM.Graphs.Cuts
end
