module

public import BCHM.Session4.ClosedSplit
public import BCHM.Session4.EtaleContraction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.Separate
variable {k : Type u} [Field k] {X Y U V : Variety k}
  {S T : Scheme.{u}} {π : X.S ⟶ U.S}

/-- After refining an étale neighbourhood, the clopen splitting of
the pulled-back closed subscheme gives a splitting by closed sets on
the ambient variety. Both sides meet the marked fibre. -/
theorem transport (d : S ⟶ X.S) [IsClosedImmersion d]
    (τ : T ⟶ U.S) (z : T) (i : V.S ⟶ T) (hz : z ∈ Set.range i)
    {g : Y.S ⟶ X.S} {v : Y.S ⟶ V.S} (hp : IsPullback g v π (i ≫ τ))
    (y : U.S) (he : τ z = y)
    (C : ((d ≫ π).fiber y).Opens)
    (hC : (C : Set ((d ≫ π).fiber y)).Nonempty)
    (hC' : ((C : Set ((d ≫ π).fiber y))ᶜ).Nonempty)
    (D : (pullback (d ≫ π) τ).Opens) (hD : IsClosed (D : Set ↥(pullback (d ≫ π) τ)))
    (hD' : ∀ t : ↥(pullback (d ≫ π) τ), pullback.snd (d ≫ π) τ t = z →
      (t ∈ D ↔ ∃ c ∈ C, (d ≫ π).fiberι y c = pullback.fst (d ≫ π) τ t)) :
    ∃ A B : Set Y.S, g ⁻¹' Set.range d = A ∪ B ∧ BPF.SplitSupport v A B := by
  let f := i ≫ τ
  let ψ := d ≫ π
  let a := pullback.fst ψ f
  let b := pullback.snd ψ f
  let l := hp.lift (a ≫ d) b (by rw [Category.assoc]; exact pullback.condition)
  have hl : IsPullback a l d g := by
    refine IsPullback.of_bot ?_ (hp.lift_fst _ _ _).symm hp
    dsimp only [l]
    rw [hp.lift_snd]
    exact IsPullback.of_hasPullback _ _
  have : IsClosedImmersion l := MorphismProperty.of_isPullback hl inferInstance
  let j := pullback.lift a (b ≫ i) (show a ≫ ψ = _ ≫ τ by rw [Category.assoc]; exact pullback.condition)
  let W := j ⁻¹' (D : Set ↥(pullback ψ τ))
  have hw : IsClosed W := hD.preimage j.continuous
  have hw' : IsClosed Wᶜ := (D.isOpen.preimage j.continuous).isClosed_compl
  have H : Set.range l = g ⁻¹' Set.range d := by
    have e := Scheme.image_preimage_eq_of_isPullback hl (Set.univ : Set S)
    rwa [Set.preimage_univ,Set.image_univ,Set.image_univ] at e
  refine ⟨l '' W,l '' Wᶜ,by rw [← Set.image_union,Set.union_compl_self,Set.image_univ,H],
    l.isClosedMap W hw,l.isClosedMap Wᶜ hw',?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ ⟨x,hx,e⟩ ⟨y,hy,e'⟩ =>
      hy (l.isClosedEmbedding.injective (e.trans e'.symm) ▸ hx)
  obtain ⟨z',hz'⟩ := hz
  have h (c : ψ.fiber y) : ∃ t : ↥(pullback ψ f), v (l t) = z' ∧ (t ∈ W ↔ c ∈ C) := by
    have ey : ψ (ψ.fiberι y c) = f z' := by
      rw [← Scheme.Hom.comp_apply,Scheme.Hom.fiber_fac,Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply,show f = i ≫ τ from rfl,Scheme.Hom.comp_apply,hz',he]
    obtain ⟨t,ht,ht'⟩ := Scheme.Pullback.exists_preimage_pullback _ _ ey
    have hj : pullback.snd ψ τ (j t) = z := by
      rw [← Scheme.Hom.comp_apply,show j ≫ pullback.snd ψ τ = b ≫ i from pullback.lift_snd _ _ _,
        Scheme.Hom.comp_apply,show b t = z' from ht',hz']
    have hj' : pullback.fst ψ τ (j t) = ψ.fiberι y c := by
      rw [← Scheme.Hom.comp_apply,show j ≫ pullback.fst ψ τ = a from pullback.lift_fst _ _ _]
      exact ht
    refine ⟨t,?_,(hD' (j t) hj).trans ?_⟩
    · rw [← Scheme.Hom.comp_apply,show l ≫ v = b from hp.lift_snd _ _ _]; exact ht'
    · refine ⟨?_,fun hc => ⟨c,hc,hj'.symm⟩⟩
      rintro ⟨c',hc,e⟩
      exact (ψ.fiberι y).isEmbedding.injective (e.trans hj') ▸ hc
  obtain ⟨c,hc⟩ := hC
  obtain ⟨c',hc'⟩ := hC'
  obtain ⟨t,ht,ht'⟩ := h c
  obtain ⟨u,hu,hu'⟩ := h c'
  exact ⟨z',⟨l t,⟨t,ht'.mpr hc,rfl⟩,ht⟩,⟨l u,⟨u,fun e => hc' (hu'.mp e),rfl⟩,hu⟩⟩

theorem refineExtension (hx : IsNormal X.S) (hc : Contraction π)
    (d : S ⟶ X.S) [IsClosedImmersion d] (y : U.S)
    (C : ((d ≫ π).fiber y).Opens)
    (hC : (C : Set ((d ≫ π).fiber y)).Nonempty)
    (hC' : ((C : Set ((d ≫ π).fiber y))ᶜ).Nonempty)
    (τ : T ⟶ U.S) [Etale τ] (z : T) (he : τ z = y)
    (D : (pullback (d ≫ π) τ).Opens) (hD : IsClosed (D : Set ↥(pullback (d ≫ π) τ)))
    (hD' : ∀ t : ↥(pullback (d ≫ π) τ), pullback.snd (d ≫ π) τ t = z →
      (t ∈ D ↔ ∃ c ∈ C, (d ≫ π).fiberι y c = pullback.fst (d ≫ π) τ t)) :
    ∃ (V : Variety k) (f : V.S ⟶ U.S) (Y : Variety k) (g : Y.S ⟶ X.S)
      (v : Y.S ⟶ V.S) (A B : Set Y.S),
      IsAffine V.S ∧ Etale f ∧ f ≫ U.toSpec = V.toSpec ∧ IsNormal Y.S ∧
      IsPullback g v π f ∧ Contraction v ∧ g ⁻¹' Set.range d = A ∪ B ∧ BPF.SplitSupport v A B := by
  obtain ⟨O,ho,hz,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (τ z))
  obtain ⟨V,i,hi,hV,hk,hz',hle⟩ := integralNeighbourhood hc.2.1 τ z O hz
  have hk' : (i ≫ τ) ≫ U.toSpec = V.toSpec := by rwa [Category.assoc]
  obtain ⟨Y,g,v,hY,hp,hv⟩ := liftContraction hx hc (i ≫ τ) hk' O ho hle
  obtain ⟨A,B,heq,hs⟩ := transport d τ z i hz' hp y he C hC hC' D hD hD'
  exact ⟨V,i ≫ τ,Y,g,v,A,B,hV,inferInstance,hk',hY,hp,hv,heq,hs⟩

end BCHM.Session4.Separate
end
