module

public import BCHM.Divisors
import BCHM.Adjunction
import BCHM.Session4.ExPullback
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

/-! Transport of a strict normal crossing chart over the isomorphism locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {X W : Variety k}
  {B : Divisor X} {G : Divisor W}

theorem iso_stalk (a : Modification W X) (x : W.S) (h : IsoAt a.f (a.f x)) :
    IsIso (a.f.stalkMap x) := by
  obtain ⟨V,hV,hiso⟩ := h
  let j := (a.f ⁻¹ᵁ V).ι
  let y : (a.f ⁻¹ᵁ V).toScheme := ⟨x,hV⟩
  have hq : IsOpenImmersion (j ≫ a.f) := by
    rw [show j ≫ a.f = (a.f ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ a.f).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (a.f.stalkMap (j y)) (j.stalkMap y) inferInstance hjq

theorem iso_injective (a : Modification W X) {x y : W.S} (h : IsoAt a.f (a.f x))
    (hy : a.f y = a.f x) : x = y := by
  obtain ⟨V,hV,hiso⟩ := h
  let x' : a.f ⁻¹ᵁ V := ⟨x,hV⟩
  let y' : a.f ⁻¹ᵁ V := ⟨y,show a.f y ∈ V from hy.symm ▸ hV⟩
  have he : (a.f ∣_ V) x' = (a.f ∣_ V) y' := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe a.f V x').trans
      (hy.symm.trans (morphismRestrict_base_coe a.f V y').symm)
  exact congrArg Subtype.val ((a.f ∣_ V).homeomorph.injective he)

theorem snc_up (a : Modification W X) (hx : IsNormal X.S) (hp : PushesTo a G B)
    (x : W.S) (h : IsoAt a.f (a.f x)) (hB : SNCAt B (a.f x)) : SNCAt G x := by
  have := iso_stalk a x h
  let e := (asIso (a.f.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨V,hV,hiso⟩ := h
  obtain ⟨hr,n,t,hd,ht,i,hi,he⟩ := hB
  have hs (E : Prime W) (hy : a.f E.val ∈ V) : Order.coheight (a.f E.val) = 1 := by
    let Q : (a.f ⁻¹ᵁ V).toScheme := ⟨E.val,hy⟩
    calc
      _ = Order.coheight ((a.f ∣_ V) Q) := by
          rw [← morphismRestrict_base_coe a.f V Q]
          exact coheight_eq_of_isOpenImmersion V.ι
      _ = Order.coheight Q := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
      _ = Order.coheight E.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
      _ = 1 := E.property
  let c : {E : Prime W // G E ≠ 0 ∧ x ∈ E.locus} →
      {P : Prime X // B P ≠ 0 ∧ a.f x ∈ P.locus} := fun E => by
    have hs' := (specializes_iff_mem_closure.mpr E.property.2).map a.f.continuous
    exact ⟨⟨_,hs _ (hs'.mem_open V.isOpen hV)⟩,
      by rw [← hp _ E.val rfl]; exact E.property.1, hs'.mem_closure⟩
  have hc : Function.Injective c := by
    intro E F h
    exact Subtype.ext ((a.primeOver hx (c F).val).unique
      (congrArg (fun Q => Q.val.val) h) rfl)
  refine ⟨IsRegularLocalRing.of_ringEquiv e,n,e ∘ t,?_,?_,i ∘ c,hi.comp hc,fun E => ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hd
  · rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
  change LocalEquation E.val.divisor x
    (algebraMap _ W.S.functionField (a.f.stalkMap x (t (i (c E)))))
  rw [a.pull_stalk]
  obtain ⟨U,hu,ha,hU⟩ := he (c E)
  refine ⟨a.f ⁻¹ᵁ (U ⊓ V),⟨hu,hV⟩,(map_ne_zero_iff _ a.pull.injective).mpr ha,fun F hF => ?_⟩
  let P : Prime X := ⟨_,hs F hF.2⟩
  have h' := hU P hF.1
  rw [ord,Resolution.ord_pull a hx F.val (hs F hF.2)]
  change E.val.divisor F = (ord P _ : ℝ)
  have hiff : (c E).val = P ↔ E.val = F :=
    ⟨fun h => (a.primeOver hx P).unique (congrArg Subtype.val h) rfl,
      fun h => Subtype.ext (congrArg (fun Q : Prime W => a.f Q.val) h)⟩
  rw [← h']
  simp only [Prime.divisor,Finsupp.single_apply,hiff]

theorem snc_down (a : Modification W X) (hx : IsNormal X.S) (hp : PushesTo a G B)
    (x : W.S) (h : IsoAt a.f (a.f x)) (hG : SNCAt G x) : SNCAt B (a.f x) := by
  have := iso_stalk a x h
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let e := (asIso (a.f.stalkMap x)).commRingCatIsoToRingEquiv
  obtain ⟨hr,n,t,hd,ht,i,hi,he⟩ := hG
  choose Q hQ using fun P => (a.primeOver hx P).exists
  let c : {P : Prime X // B P ≠ 0 ∧ a.f x ∈ P.locus} →
      {E : Prime W // G E ≠ 0 ∧ x ∈ E.locus} := fun P => by
    have hu : P.val.locus ⊆ a.f '' (Q P.val).locus :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,hQ _⟩)
        (a.f.isClosedMap _ isClosed_closure)
    refine ⟨Q P.val,by rw [hp _ _ (hQ _)]; exact P.property.1,?_⟩
    obtain ⟨y,hy,he⟩ := hu P.property.2
    exact (iso_injective a h he).symm ▸ hy
  have hc : Function.Injective c := by
    intro P R h
    apply Subtype.ext
    apply Subtype.ext
    exact (hQ _).symm.trans ((congrArg (fun E => a.f E.val.val) h).trans (hQ _))
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm,n,e.symm ∘ t,?_,?_,i ∘ c,hi.comp hc,fun P => ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).trans hd
  · rw [Set.range_comp,← Ideal.map_span,ht,IsLocalRing.map_ringEquiv_maximalIdeal]
  let u := t (i (c P))
  let f := algebraMap _ X.S.functionField (e.symm u)
  have hf : a.pull f = algebraMap _ W.S.functionField u := by
    unfold f
    rw [← a.pull_stalk]
    exact congrArg _ (e.apply_symm_apply u)
  obtain ⟨O,ho,hu,hO⟩ := he (c P)
  let V : X.S.Opens := ⟨(a.f '' (O : Set W.S)ᶜ)ᶜ,
    (a.f.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : a.f x ∈ V := by
    rintro ⟨y,hy,he⟩
    exact hy (iso_injective a h he ▸ ho)
  change LocalEquation P.val.divisor (a.f x) f
  refine ⟨V,hv,fun h => hu (hf.symm.trans (by rw [h,map_zero])),fun R hR => ?_⟩
  have hRO : (Q R).val ∈ O := by
    by_contra hn
    exact hR ⟨_,hn,hQ R⟩
  have h' := hO _ hRO
  change (Q P.val).divisor (Q R) = (ord (Q R) (algebraMap _ W.S.functionField u) : ℝ) at h'
  rw [← hf,ord,Resolution.ord_pull a hx _ (by rw [hQ,R.property]),hQ] at h'
  have hinj : Function.Injective Q := fun P R he =>
    Subtype.ext ((hQ _).symm.trans ((congrArg (fun E : Prime W => a.f E.val) he).trans (hQ _)))
  simpa only [ord,Prime.divisor,Finsupp.single_apply,hinj.eq_iff] using h'

open Session4
variable [IsAlgClosed k] {K : Divisor X} {L : Divisor W}

/-- Crepant restoration across a small modification preserves dlt
because the modification is an isomorphism over the original SNC open. -/
theorem dlt_small (a : Modification W X) (hw : IsNormal W.S) (hs : Small a)
    (h : Dlt K B) (hl : IsCanonical L) (hp : PushesTo a L K)
    (hh : PullsTo a (K+B) (L+G)) : Dlt L G := by
  have hx := h.1.2.1.1
  have hg : SubPair L G := ⟨hw,hl,pullRCartier a hx hw h.1.2.1.2.2 hh⟩
  have hu : PushesTo a G B := by
    intro P E he
    have ht := pullPush a hx hw h.1.2.1.2.2 hh P E he
    rw [Finsupp.add_apply,Finsupp.add_apply,hp P E he] at ht
    exact add_left_cancel ht
  have hdisc (T : Variety k) (ht : IsNormal T.S) (b : Modification T W)
      (E : Prime T) (d : ℝ) :=
    crepantDiscrepancy a b (composeModification b a) rfl ht K B L G h.1.2.1 hg hp hh E d
  obtain ⟨V,hV,hzero⟩ := h.2
  refine ⟨⟨?_,hg,?_⟩,a.f ⁻¹ᵁ V,?_,?_⟩
  · intro E
    let P : Prime X := ⟨_,hs E⟩
    rw [hu P E rfl]
    exact h.1.1 P
  · intro T ht b E
    obtain ⟨d,hd,hn⟩ := h.1.2.2 T ht (composeModification b a) E
    exact ⟨d,(hdisc T ht b E d).mpr hd,hn⟩
  · intro x hx'
    have hsnc := hV _ hx'
    exact snc_up a hx hu x (smallIsoAt a hw hx hs _ (.inr hsnc.1)) hsnc
  · intro T ht b E hd
    exact hzero T ht (composeModification b a) E ((hdisc T ht b E 0).mp hd)

end BCHM.Directed
end
