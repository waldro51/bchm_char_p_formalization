module

public import BCHM.Session3.GenericTreeCofinal
import BCHM.Session3.GStepsBalanced
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Noetherian.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Prime ideals of nonclosed centres

The marked ideal is finitely generated in the affine chart. An order
strictly positive on this ideal has centre over the closure of the
marked point. Since the entire fibre over the image of the floor is
contained in the floor, this suffices for inversion and rounding.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k}

theorem chart_ideal (Z : Chart T) :
    0 ∈ Z.m ∧ (1 : T.F) ∉ Z.m ∧
    (∀ f ∈ Z.m, ∀ g ∈ Z.m, f - g ∈ Z.m) ∧
    (∀ f ∈ Z.A, ∀ g ∈ Z.m, f * g ∈ Z.m) := by
  obtain ⟨G,hR⟩ := (chartBase Z.base).1
  let R := Subring.closure (Set.range (scalar T) ∪ (G : Set T.F))
  change Z.A = (R : Set T.F) at hR
  have hx : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  refine ⟨⟨by rw [hR]; exact R.zero_mem, 0, not_isUnit_zero, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, t, ht, he⟩
    apply ht
    have h1 : t = 1 := by
      apply IsFractionRing.injective (Z.W.S.presheaf.stalk Z.x) Z.W.S.functionField
      simpa using he
    rw [h1]
    exact isUnit_one
  · rintro f ⟨hf, s, hs, es⟩ g ⟨hg, t, ht, et⟩
    have h₁ : s ∈ IsLocalRing.maximalIdeal _ := hs
    have h₂ : t ∈ IsLocalRing.maximalIdeal _ := ht
    refine ⟨by rw [hR] at hf hg ⊢; exact R.sub_mem hf hg,
      s-t, ?_, ?_⟩
    · exact (show s - t ∈ IsLocalRing.maximalIdeal _ from
        (IsLocalRing.maximalIdeal (Z.W.S.presheaf.stalk Z.x)).sub_mem h₁ h₂)
    rw [map_sub, es, et, map_sub, map_sub]
  · rintro f hf g ⟨hg, t, ht, et⟩
    obtain ⟨r, hr, -⟩ := regularInCodimensionOne hx ⊤ (Z.a.pull.symm (Z.ι f)) (by
      intro P hP
      rcases hf with hz | hn
      · simp [hz, ord]
      · simpa using hn P hP)
    let s := Z.W.S.presheaf.germ ⊤ Z.x trivial r
    have es : germ Z.W Z.x s = Z.a.pull.symm (Z.ι f) :=
      (Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.x) (U := ⊤) trivial r).trans hr
    refine ⟨by rw [hR] at hf hg ⊢; exact R.mul_mem hf hg,
      s*t, fun h => ht (isUnit_of_mul_isUnit_right h), ?_⟩
    rw [map_mul, es, et, map_mul, map_mul]

lemma order_generated {X : Chart T} {I : Finset T.F} (hI : GeneratesIdeal X I)
    (hne : I.Nonempty) {v : T.F → ℝ} (hw : Weight T v) (hv : NonnegativeOn X.A v) :
    idealOrder X.m v = idealOrder I v := by
  obtain ⟨f, hf⟩ := hne
  have hf' : f ≠ 0 := by rintro rfl; exact hI.2.1 hf
  have hbd : BddBelow {t | ∃ g ∈ X.m, g ≠ 0 ∧ t = v g} :=
    ⟨0, fun t ⟨g, hg, _, e⟩ => e.symm ▸ hv g hg.1⟩
  have hsub : {t | ∃ g ∈ (I : Set T.F), g ≠ 0 ∧ t = v g} ⊆
      {t | ∃ g ∈ X.m, g ≠ 0 ∧ t = v g} :=
    fun t ⟨g, hg, hg', e⟩ => ⟨g, hI.1 hg, hg', e⟩
  refine le_antisymm (csInf_le_csInf hbd ⟨v f, f, hf, hf', rfl⟩ hsub)
    (le_csInf ⟨v f, f, hI.1 hf, hf', rfl⟩ ?_)
  rintro t ⟨g, hg, hg', rfl⟩
  obtain ⟨a, ha, he⟩ := hI.2.2 g hg
  obtain ⟨i, hi, hp, hle⟩ :=
    hw.term_of_sum I (fun i => a i * i) (by rw [← he]; exact hg')
  have hai := left_ne_zero_of_mul hp
  have hi' := right_ne_zero_of_mul hp
  rw [hw.2.2.1 _ _ hai hi', ← he] at hle
  exact (csInf_le (hbd.mono hsub) ⟨i, hi, hi', rfl⟩).trans
    ((le_add_of_nonneg_left (hv _ (ha i hi))).trans hle)

theorem point_nonzero (Y : Chart T) : ∃ f ∈ Y.m, f ≠ 0 := by
  have hw : IsNormal Y.W.S := Y.data.2.2.2.2.2.2.1.2.1
  have := Y.affine
  let V : Y.W.S.Opens := ⟨Y.D.locusᶜ,isClosed_closure.isOpen_compl⟩
  have hg : genericPoint Y.W.S ∈ V := by
    intro h
    have he := (specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes Y.D.val)
    have hp := Y.D.property
    rw [he.eq, show Order.coheight (genericPoint Y.W.S) = 0 from Order.coheight_top _] at hp
    exact zero_ne_one hp
  obtain ⟨r,hr,hrx⟩ := (isAffineOpen_top Y.W.S).exists_basicOpen_le (V := V)
    ⟨genericPoint _,hg⟩ trivial
  let f := Y.ι.symm (Y.a.pull (Y.W.S.germToFunctionField ⊤ r))
  have eq (y : Y.W.S) : germ Y.W y (Y.W.S.presheaf.germ ⊤ y trivial r) =
      Y.a.pull.symm (Y.ι f) := by
    simp only [f, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    exact Y.W.S.algebraMap_germ_eq_germToFunctionField trivial _
  have hA : f ∈ Y.A := by
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR hw P
    have hn : 0 ≤ Scheme.ord (Y.a.pull.symm (Y.ι f)) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,eq P.val⟩
    simpa [ord] using hn
  refine ⟨f,⟨hA,_,fun hu => hr ((Y.W.S.mem_basicOpen r Y.x trivial).mpr hu) Y.floor,eq Y.x⟩,?_⟩
  intro e
  have h' := eq (genericPoint Y.W.S)
  rw [e,map_zero,map_zero] at h'
  exact Scheme.algebraMap_functionField_ne_zero
    ((Y.W.S.mem_basicOpen r _ trivial).mp hrx).ne_zero h'

theorem point_generators (Z : Chart T) :
    ∃ I : Finset T.F, I.Nonempty ∧ GeneratesIdeal Z I := by
  letI := T.scalars
  obtain ⟨F,hF⟩ := (chartBase Z.base).1
  let A := Algebra.adjoin k (F : Set T.F)
  have hA : Z.A = (A : Set T.F) := by
    change Z.base.A = (A : Set T.F)
    rw [hF]
    change (Subring.closure (Set.range (algebraMap k T.F) ∪ (F : Set T.F)) : Set T.F) = _
    rw [← Algebra.adjoin_eq_ring_closure]
    rfl
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite F.finite_toSet
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨hz,-,hsub,hm⟩ := chart_ideal Z
  let m : Ideal A := {
    carrier := {f | f.val ∈ Z.m}
    zero_mem' := hz
    add_mem' := by
      intro x y hx hy
      have := hsub _ hx _ (hsub _ hz _ hy)
      simpa using this
    smul_mem' := fun x _ hy => hm x.val (by rw [hA]; exact x.property) _ hy }
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian m
  let I := (S.erase 0).image fun a => a.val
  have hgen : GeneratesIdeal Z I := by
    refine ⟨?_,?_,?_⟩
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      have : g ∈ m := by
        rw [← hS]
        exact Submodule.subset_span (Finset.mem_erase.mp hg).2
      exact this
    · intro h
      obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp hg).1 (Subtype.ext he)
    · intro g hg
      let b : A := ⟨g, by change g ∈ (A : Set T.F); rw [← hA]; exact hg.1⟩
      have hb : b ∈ Submodule.span A (S : Set A) := hS.symm ▸ (show b ∈ m from hg)
      obtain ⟨c,_,he⟩ := Submodule.mem_span_finset.mp hb
      let a : T.F → T.F := fun f => if hf : f ∈ A then (c ⟨f,hf⟩).val else 0
      have ha (x : A) : a x.val = (c x).val := by simp [a,x.property]
      refine ⟨a,?_,?_⟩
      · intro f hf
        obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hf
        rw [ha,hA]
        exact (c x).property
      · unfold I
        rw [Finset.sum_image
          (show Set.InjOn (fun x : A => x.val) ↑(S.erase 0) from Subtype.val_injective.injOn)]
        simp_rw [ha]
        rw [Finset.sum_erase _ (by simp)]
        have he' := congrArg A.val he.symm
        simp only [map_sum,smul_eq_mul,map_mul] at he'
        exact he'
  refine ⟨I,?_,hgen⟩
  obtain ⟨g,hg,hg'⟩ := point_nonzero Z
  obtain ⟨a,_,he⟩ := hgen.2.2 g hg
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at he
  exact hg' he

lemma Chart.center_at_point (Y : Chart T) {w : T.F → ℝ} {x : Y.Y.S}
    (hc : Center Y.Y (w ∘ Y.ι.symm) x) (hw : Y.AtPoint w) : Y.x ⤳ Y.a.f x := by
  apply specializes_iff_mem_closure.mpr
  by_contra h
  have := Y.affine
  let V : Y.W.S.Opens := ⟨(closure {Y.x})ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨r,hr,hrx⟩ := (isAffineOpen_top Y.W.S).exists_basicOpen_le (V := V)
    ⟨Y.a.f x,h⟩ trivial
  let f := Y.ι.symm (Y.a.pull (Y.W.S.germToFunctionField ⊤ r))
  have eq (y : Y.W.S) : germ Y.W y (Y.W.S.presheaf.germ ⊤ y trivial r) =
      Y.a.pull.symm (Y.ι f) := by
    simp only [f, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    exact Y.W.S.algebraMap_germ_eq_germToFunctionField trivial _
  have hA : f ∈ Y.A := by
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR Y.data.2.2.2.2.2.2.1.2.1 P
    have hn : 0 ≤ Scheme.ord (Y.a.pull.symm (Y.ι f)) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,eq P.val⟩
    simpa [ord] using hn
  have hm : f ∈ Y.m := by
    refine ⟨hA,_,fun hu => ?_,eq Y.x⟩
    exact (hr ((Y.W.S.mem_basicOpen r Y.x trivial).mpr hu)) (subset_closure rfl)
  have hx := (Y.W.S.mem_basicOpen r (Y.a.f x) trivial).mp hrx
  have ht : Y.ι.symm (germ Y.Y x (Y.a.f.stalkMap x
      (Y.W.S.presheaf.germ ⊤ (Y.a.f x) trivial r))) = f := by
    rw [germ,Y.a.pull_stalk,show algebraMap _ _ _ = _ from eq (Y.a.f x),
      RingEquiv.apply_symm_apply,RingEquiv.symm_apply_apply]
  have hne : f ≠ 0 := by
    intro e
    have h' := eq (Y.a.f x)
    rw [e,map_zero,map_zero] at h'
    exact Scheme.algebraMap_functionField_ne_zero hx.ne_zero h'
  have hu := hx.map (Y.a.f.stalkMap x).hom
  have hzero := (hc _ hu.ne_zero).2
  rw [Function.comp_apply,ht] at hzero
  exact hzero.mp (hw.2 _ hm hne) hu

variable [IsAlgClosed k]

theorem centered_floor (Y : Chart T) {w : T.F → ℝ} (hw : Y.AtPoint w)
    (x : Y.Y.S) (hx : Center Y.Y (w ∘ Y.ι.symm) x) : x ∈ Y.S.locus := by
  obtain ⟨hS,hnef,_,hsup⟩ := Y.base.floor_data
  have him : Y.a.f x ∈ Y.a.f '' support Y.S.divisor := by
    rw [hsup]
    have := isProper_of_isProjectiveMorphism _ Y.a.projective.1
    have hD : Y.D.val ⤳ Y.a.f x :=
      (specializes_iff_mem_closure.mpr Y.floor).trans (Y.center_at_point hx hw)
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (Y.a.f.isClosedMap _ (show IsClosed Y.S.locus from isClosed_closure))
      (specializes_iff_mem_closure.mp hD)
    exact ⟨Y.S.val,subset_closure rfl,Y.image⟩
  rw [← hsup]
  exact saturatedSupportAt Y.a Y.data.2.2.2.2.2.2.1 Y.base.barePair.1 Y.S.divisor hS hnef
    (Y.a.f x) him rfl

theorem positive_floor_value (Y : Chart T) {v : T.F → ℝ} {x : Y.Y.S}
    (hv : Center Y.Y (v ∘ Y.ι.symm) x) (he : Y.AtPoint v) :
    ∃ s : ℝ, 0 < s ∧ Value (v ∘ Y.ι.symm) Y.S.divisor s := by
  have hF := Y.data.1
  have hx : IsNormal Y.Y.S := Y.base.barePair.1
  have hS : 0 ≤ Y.S.divisor := Y.base.floor_data.1
  have hs := centered_floor Y he x hv
  have hsp : Y.S.val ⤳ x := specializes_iff_mem_closure.mpr hs
  obtain ⟨m,hm,hc⟩ := hF Y.S.divisor (by
    intro P
    by_cases e : Y.S = P
    · exact ⟨1,by simp [Prime.divisor,e]⟩
    · exact ⟨0,by simp [Prime.divisor,e]⟩)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨V,t,hxV,ht,ht'⟩ := hc x
  have : Nonempty V := ⟨x,hxV⟩
  obtain ⟨g,hg,-⟩ := regularInCodimensionOne hx V t (by
    intro P hp
    have h' := ht' P hp
    rw [Finsupp.nsmul_apply, nsmul_eq_mul] at h'
    exact_mod_cast (mul_nonneg hm'.le (show 0 ≤ Y.S.divisor P from hS P)).trans_eq h')
  let a := Y.Y.S.presheaf.germ V x hxV g
  have hag : germ Y.Y x a = t := (Y.Y.S.algebraMap_germ_eq_germToFunctionField hxV g).trans hg
  have ha0 : a ≠ 0 := by intro e; rw [e,map_zero] at hag; exact ht hag.symm
  have hnu : ¬IsUnit a := by
    intro hu
    have hB := (Y.Y.S.mem_basicOpen g x hxV).mpr hu
    have hSg := hsp.mem_open (Y.Y.S.basicOpen g).isOpen hB
    have hz := Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((Y.Y.S.mem_basicOpen g Y.S.val (hsp.mem_open V.isOpen hxV)).mp hSg)
    rw [Y.Y.S.algebraMap_germ_eq_germToFunctionField _ _, hg] at hz
    have e := ht' Y.S (hsp.mem_open V.isOpen hxV)
    simp [Prime.divisor,ord,hz] at e
    exact hm.ne' e
  have hpos := (hv a ha0).2.mpr hnu
  rw [hag] at hpos
  refine ⟨_,mul_pos (inv_pos.mpr hm') hpos, x,V,1,fun _ => (m:ℝ)⁻¹,fun _ => t,hv,hxV,
    fun _ => ht,?_,by simp⟩
  intro P hp
  simp only [Finset.univ_unique,Finset.sum_singleton,← ht' P hp,Finsupp.nsmul_apply,
    nsmul_eq_mul,inv_mul_cancel_left₀ hm'.ne']

end BCHM.Graphs.Generic
end
