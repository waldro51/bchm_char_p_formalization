module

public import BCHM.Session2.AmbientResolve
public import BCHM.Session2.CutCentre
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.AdjunctionTransport
import BCHM.Session2.AdjunctionSmooth
import BCHM.Session3.Crossings
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The strict transform on the ambient resolution and transport of the
two rational differential forms defining its residue. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Y Z T W : Variety k} {L : Prime X} {n : ℕ}

theorem factorFinite (a : Modification W X) (hw : IsNormal W.S)
    (b : Modification Y X) (hb : AlgebraicGeometry.IsFinite b.f) :
    ∃ c : Modification W Y, c.f ≫ b.f = a.f := by
  obtain ⟨T,r,s,he,hcl⟩ := Resolution.graph a b
  have hr : AlgebraicGeometry.IsFinite r.f := by
    rw [← pullback.lift_fst r.f s.f he]
    infer_instance
  have hri := isIso_of_isIntegralHom_of_isBirational_of_isNormal r.f r.birational
  obtain ⟨c,hc⟩ := Refinement.factor a b (inv r.f ≫ s.f) (by
    rw [Category.assoc,← he,IsIso.inv_hom_id_assoc])
  exact ⟨c,by rw [hc,Category.assoc,← he,IsIso.inv_hom_id_assoc]⟩

theorem strictSquare (ν : Normalization L T) (hx : IsNormal X.S) (g : Modification Y X)
    {P : Prime Y} (hp : g.f P.val = L.val) (ν' : Normalization P Z) :
    ∃ a : Modification Z T, ν'.ι ≫ g.f = a.f ≫ ν.ι := by
  have := ν.finite
  have := ν'.finite
  obtain ⟨U,i,hi,hk,him⟩ := Cuts.closureModel L.val
  obtain ⟨b,hb⟩ := Cuts.toClosure hi hk him ν.ι ⟨finiteProjective (X := X) _,ν.overK⟩
    ν.generic (Cuts.onto ν)
  have : AlgebraicGeometry.IsFinite (b.f ≫ i) := hb.symm ▸ ν.finite
  have hb' := AlgebraicGeometry.IsFinite.of_comp b.f i
  have he : (ν'.ι ≫ g.f) (genericPoint Z.S) = L.val := by
    rw [Scheme.Hom.comp_apply,ν'.generic,hp]
  have hs : Function.Surjective ((ν'.ι ≫ g.f).stalkMap (genericPoint Z.S)) := by
    have : IsIso (g.f.stalkMap (ν'.ι (genericPoint Z.S))) := by
      rw [ν'.generic]; exact g.stalkIsoOverPrime hx P L hp
    rw [Scheme.Hom.stalkMap_comp]
    exact (Cuts.onto ν').comp (ConcreteCategory.bijective_of_isIso (g.f.stalkMap (ν'.ι (genericPoint Z.S)))).2
  obtain ⟨d,hd⟩ := Cuts.toClosure hi hk him (ν'.ι ≫ g.f)
    ⟨IsProjectiveMorphism.comp (finiteProjective (X := Y) _) g.projective.1,
      by rw [Category.assoc,g.projective.2,ν'.overK]⟩ he hs
  obtain ⟨a,ha⟩ := factorFinite d ν'.normal b hb'
  exact ⟨a,by rw [← hd,← hb,← Category.assoc,ha]⟩

theorem closedPrime (L : Prime X) (h : ∀ x, SNCAt L.divisor x) :
    ∃ (Y : Variety k) (ν : Normalization L Y), IsClosedImmersion ν.ι := by
  obtain ⟨Y,i,hi,hk,him⟩ := Cuts.closureModel L.val
  have hr (y : Y.S) : IsRegularLocalRing (Y.S.presheaf.stalk y) := by
    have hm : i y ∈ L.locus := by rw [Prime.locus,← him];exact Set.mem_range_self _
    have hl : L.divisor L ≠ 0 := by simp [Prime.divisor]
    obtain ⟨hr,n,t,hd,ht,j,_,he⟩ := h (i y)
    let q := j ⟨L,hl,hm⟩
    have hreg := Adjunction.regularParam hd t ht q
    have he' := Dilution.branchStalk L (specializes_iff_mem_closure.mpr hm) (t q)
      (he ⟨L,hl,hm⟩)
    rw [← he',← Adjunction.kerBranch i hi him,IdealSheafData.stalk_ker_of_isClosedImmersion] at hreg
    exact IsRegularLocalRing.of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap y).hom) (i.stalkMap_surjective y))
  have hη : i (genericPoint Y.S) = L.val := by
    have h := (genericPoint_spec Y.S).image i.continuous
    rw [Set.image_univ,him,closure_closure] at h
    exact h.eq isGenericPoint_closure
  refine ⟨Y,⟨i,inferInstance,normal_of_regular hr,hk,hη,?_⟩,hi⟩
  intro s
  obtain ⟨u,hu⟩ := i.stalkMap_surjective (genericPoint Y.S) s
  exact ⟨_,u,rfl,hu⟩

theorem Resolved.prime {I J : X.S.IdealSheafData} (R : Resolved L I J)
    (hx : IsNormal X.S) (ν : Normalization L T) :
    ∃ (P : Prime R.Y) (Z : Variety k) (ν' : Normalization P Z) (a : Modification Z T),
      R.g.f P.val = L.val ∧ IsClosedImmersion ν'.ι ∧ ν'.ι ≫ R.g.f = a.f ≫ ν.ι ∧
      ∀ y, SNCAt P.divisor y := by
  obtain ⟨P,hp,_⟩ := R.g.primeOver hx L
  have hs : ∀ y, SNCAt P.divisor y := by
    refine fun y => Session3.sncAtOfStrictAt finiteOrderSupport R.normal _ _ ?_ y (R.snc y)
    intro y hy
    obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp hy
    have : Q = P := by simpa [Prime.divisor] using hQ
    subst Q
    change R.g.f y ∈ closure {L.val}
    rw [← hp]
    exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hQ').map R.g.f.continuous)
  obtain ⟨Z,ν',hi⟩ := closedPrime P hs
  obtain ⟨a,ha⟩ := strictSquare ν hx R.g hp ν'
  exact ⟨P,Z,ν',a,hp,hi,ha,hs⟩

attribute [local instance] Variety.scalars

theorem liftFrames [IsAlgClosed k] (ν : Normalization L T) (hx : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame T n) (hr : Residue ν K R)
    (g : Modification Y X) (hy : IsNormal Y.S) {P : Prime Y} (hp : g.f P.val = L.val)
    (ν' : Normalization P Z) (a : Modification Z T) (ha : ν'.ι ≫ g.f = a.f ≫ ν.ι) :
    ∃ (K' : Frame Y (n+1)) (R' : Frame Z n),
      PushesTo g K'.K K.K ∧ PushesTo a R'.K R.K ∧ Residue ν' K' R' := by
  obtain ⟨hL,e,u,t,v,s,he,he',hu,ht,hK,hR⟩ := hr
  obtain ⟨K',hk,hform⟩ := Adjunction.liftForm g hx hy K (Fin.cons e t) (u/e) hK
  obtain ⟨R',hr,hres⟩ := Adjunction.liftForm a ν.normal ν'.normal R s v hR
  rw [map_div₀,show g.pull ∘ (Fin.cons (α := fun _ => X.F) e t) =
      Fin.cons (α := fun _ => Y.F) (g.pull e) (g.pull ∘ t) by
        funext i; cases i using Fin.cases <;> simp] at hform
  exact ⟨K',R',hk,hr,(hk L P hp).trans hL,g.pull e,g.pull u,g.pull ∘ t,a.pull v,
    a.pull ∘ s,(map_ne_zero _).mpr he,(g.ord_pull hx hy P L hp e).trans he',
    Adjunction.restrictionSquare a g ha hu,fun i => Adjunction.restrictionSquare a g ha (ht i),
    hform,hres⟩

end BCHM.Comparison.Ambient
end
