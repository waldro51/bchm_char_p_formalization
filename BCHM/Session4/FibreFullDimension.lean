module

public import BCHM.Session4.FibreParts
import BCHM.Session1.BaseEquations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The free part of a complete system gives a big divisor if
its image has full dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X Y Z : Variety k}
  {D : Divisor X} {π : X.S ⟶ Y.S}

theorem equalDimensionBirational (hx : IsNormal X.S) (hc : Contraction π)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Y.S) : IsBirational π := by
  have hη := genericImage π hc.2.2.1
  have hsurj : Function.Surjective (π.stalkMap (genericPoint X.S)) := by
    intro t
    let S := {P : Prime X | ord P t < 0}
    have hf : S.Finite := (finiteOrderSupport t).subset fun P hP => ne_of_lt hP
    let V : Y.S.Opens := ⟨⋂ P ∈ S, (closure {π P.val})ᶜ,
      hf.isOpen_biInter (fun _ _ => isClosed_closure.isOpen_compl)⟩
    have hV : genericPoint Y.S ∈ V := by
      refine Set.mem_iInter₂.mpr fun P _ hcl => ?_
      exact verticalOfGenericDimensionZero π hc.1 hc.2.2.1 hd P
        ((specializes_iff_mem_closure.mpr hcl).antisymm (genericPoint_specializes _)).eq
    have hm : π (genericPoint X.S) ∈ V := hη.symm ▸ hV
    have : Nonempty (π ⁻¹ᵁ V) := ⟨⟨genericPoint X.S,hm⟩⟩
    have hr (P : Prime X) (hP : P.val ∈ π ⁻¹ᵁ V) : 0 ≤ ord P t := by
      by_contra! hh
      exact Set.mem_iInter₂.mp (show π P.val ∈ V from hP) P hh
        (subset_closure (Set.mem_singleton _))
    obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx (π ⁻¹ᵁ V) t hr
    have := hc.2.2.2 V
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (π.app V)).2 s
    exact ⟨_,(π.germ_stalkMap_apply V (genericPoint X.S) hm b).trans hs⟩
  have hi : IsIso (π.stalkMap (genericPoint X.S)) := by
    have hinj (y : Y.S) (hy : y = genericPoint Y.S)
        (u : Y.S.presheaf.stalk y ⟶ X.S.presheaf.stalk (genericPoint X.S)) :
        Function.Injective u.hom := by
      subst y
      exact (show Y.F →+* X.F from u.hom).injective
    let e := RingEquiv.ofBijective (π.stalkMap (genericPoint X.S)).hom
      ⟨hinj _ hη _,hsurj⟩
    exact e.toCommRingCatIso.isIso_hom
  simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨hη,hi⟩

theorem freePartBig [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hD : Cartier D) (R : NV.Parts D) (f : R.Y.S ⟶ Z.S) (hc : Contraction f)
    (q : Z.S ⟶ Y.S) (hq : ProjectiveOver q) (he : f ≫ q = R.a.f ≫ π)
    {n : ℕ} (hn : 0 < n) {H : Divisor Z} (ha : AmpleCartier q H)
    (hr : RestrictsCartier f H (n • R.Q))
    (hd : topologicalKrullDim R.Y.S = topologicalKrullDim Z.S) : Big π D := by
  obtain ⟨b,hb⟩ := Resolution.modification_of_birational f hc.1
    (equalDimensionBirational R.normal hc hd)
  obtain ⟨G,hG,_⟩ := pullbackExists hc.2.1 R.normal b H (realCartier ha.1)
  have hG' := restrictsCartierOfPull b hc.2.1 R.normal ha.1 hG
  rw [hb] at hG'
  have hr' := restrict_add hG' (restrict_neg hr)
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hr'
  obtain ⟨t,ht⟩ := restrict_principal hc.2.1 hr'
  have hnum : NumEq (R.a.f ≫ π) G (n • R.Q) := by
    have htr := TrivialOnCurves.of_principal (π := R.a.f ≫ π) ht
    exact ⟨realCartier htr.1,htr.degree_eq_zero R.normal⟩
  have hbG := (birationalPositivity q hq hc.2.1 b R.normal H G (realCartier ha.1) hG).1.mp
    ⟨H,ampleOfCartier ha,le_rfl⟩
  rw [hb,he] at hbG
  have hp : ProjectiveOver (R.a.f ≫ π) := ⟨IsProjectiveMorphism.comp R.a.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,R.a.projective.2]⟩
  obtain ⟨A,⟨r,c,B,hB,hA⟩,hle⟩ := bigOfNumerical _ hp R.normal G (n • R.Q) hnum hbG
  apply (birationalPositivity π hπ hx R.a R.normal D (R.Q+R.F) (realCartier hD) R.total).1.mpr
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  refine ⟨(n : ℝ)⁻¹ • A,⟨r,fun i => (n : ℝ)⁻¹ * c i,B,
    fun i => ⟨mul_pos (inv_pos.mpr hn') (hB i).1,(hB i).2⟩,?_⟩,?_⟩
  · rw [hA,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => (mul_smul _ _ _).symm)
  · have h := smul_le_smul_of_nonneg_left hle (inv_pos.mpr hn').le
    rw [← Nat.cast_smul_eq_nsmul ℝ n R.Q,inv_smul_smul₀ hn'.ne'] at h
    exact h.trans (le_add_of_nonneg_right R.effective)

end BCHM.BPF
end
