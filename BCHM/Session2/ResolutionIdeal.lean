module

public import BCHM.Session2.ResolutionChart
public import BCHM.Session2.ResolutionComposite
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The exceptional Cartier divisor of a blowup has relatively ample negative. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y : Variety k}

namespace ExceptionalDivisor

def equation (J : Y.S.IdealSheafData) (s : Y.F) (x : Y.S) : Prop :=
  ∃ b : Y.S.presheaf.stalk x, algebraMap (Y.S.presheaf.stalk x) Y.S.functionField b = s ∧
    IdealSheafData.stalk J x = Ideal.span {b}

theorem local_equation (J : Y.S.IdealSheafData) (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J)
    (x : Y.S) : ∃ (V : Y.S.Opens) (s : Y.F), x ∈ V ∧ s ≠ 0 ∧
      ∀ y ∈ V, equation (Y := Y) J s y := by
  obtain ⟨V, hV, hv, b, hb, he⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor J hJ x
  have : Nonempty V := ⟨⟨x, hv⟩⟩
  refine ⟨V, Y.S.germToFunctionField V b, hv,
    (map_ne_zero_iff _ (Y.S.germToFunctionField_injective V)).mpr (isRegular_iff_ne_zero.mp hb),
    fun y hy => ⟨Y.S.presheaf.germ V _ hy b, Y.S.algebraMap_germ_eq_germToFunctionField hy b, ?_⟩⟩
  exact IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (U := ⟨V, hV⟩) hy he

theorem ord_le {J : Y.S.IdealSheafData} (P : Prime Y) (s : Y.F) (hs : s ≠ 0)
    (he : equation (Y := Y) J s P.val) (b : Y.S.presheaf.stalk P.val) (hb : b ≠ 0)
    (hm : b ∈ IdealSheafData.stalk J P.val) :
    ord P s ≤ ord P (algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField b) := by
  obtain ⟨t, ht, h⟩ := he
  rw [h] at hm
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  have hn : u ≠ 0 := fun h => hb (hu.trans (by rw [h, mul_zero]))
  rw [hu, map_mul, ht, ord, ord, Scheme.ord_mul hs (Scheme.algebraMap_functionField_ne_zero hn)]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hn)

theorem ord_eq {J : Y.S.IdealSheafData} (P : Prime Y) (s t : Y.F) (hs : s ≠ 0) (ht : t ≠ 0)
    (he : equation (Y := Y) J s P.val) (he' : equation (Y := Y) J t P.val) :
    ord P s = ord P t := by
  have aux {s t : Y.F} (hs : s ≠ 0) (ht : t ≠ 0) (he : equation (Y := Y) J s P.val)
      (he' : equation (Y := Y) J t P.val) : ord P s ≤ ord P t := by
    obtain ⟨b, hb, hgen⟩ := he'
    have hn : b ≠ 0 := fun h => ht (hb.symm.trans (by rw [h, map_zero]))
    rw [← hb]
    exact ord_le P s hs he b hn (by rw [hgen]; exact Ideal.mem_span_singleton_self _)
  exact le_antisymm (aux hs ht he he') (aux ht hs he' he)

theorem divisor (J : Y.S.IdealSheafData) (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    ∃ G : Divisor Y, Cartier G ∧ 0 ≤ G ∧ (∀ P ∈ G.support, P.val ∈ J.support) ∧
      ∀ (P : Prime Y) (s : Y.F), s ≠ 0 → equation (Y := Y) J s P.val → G P = (ord P s : ℝ) := by
  choose V s hv hs he using local_equation (Y := Y) J hJ
  let g (P : Prime Y) := (ord P (s P.val) : ℝ)
  have hg (P : Prime Y) (t : Y.F) (ht : t ≠ 0) (h : equation (Y := Y) J t P.val) :
      g P = (ord P t : ℝ) :=
    congrArg Int.cast (ord_eq P _ _ (hs P.val) ht (he _ _ (hv _)) h)
  have := Y.compact
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set Y.S))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  have hfin : (Function.support g).Finite := by
    apply (a.finite_toSet.biUnion (fun x _ => finiteOrderSupport (s x))).subset
    intro P hp
    obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.mp (ha (Set.mem_univ P.val))
    exact Set.mem_iUnion₂.mpr ⟨x, hx, fun h0 =>
      hp ((hg P _ (hs x) (he x _ hm)).trans (by simp [h0]))⟩
  refine ⟨Finsupp.ofSupportFinite g hfin, fun x =>
    ⟨V x, s x, hv x, hs x, fun P hp => hg P _ (hs x) (he x _ hp)⟩, ?_, ?_, hg⟩
  · intro P
    obtain ⟨b,hb,_⟩ := he P.val P.val (hv P.val)
    have hn : b ≠ 0 := fun h => hs _ (hb.symm.trans (by rw [h,map_zero]))
    change 0 ≤ (ord P (s P.val) : ℝ)
    rw [← hb]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_nonneg hn)
  · intro P hp
    by_contra hn
    apply Finsupp.mem_support_iff.mp hp
    obtain ⟨b,hb,hgen⟩ := he P.val P.val (hv P.val)
    have htop := (IdealSheafData.stalk_eq_top_iff_notMem_support J _).mpr hn
    have hunit := Ideal.span_singleton_eq_top.mp (hgen.symm.trans htop)
    change (ord P (s P.val) : ℝ) = 0
    rw [← hb, ord, Scheme.ord_algebraMap_eq_zero_of_isUnit hunit, Int.cast_zero]

theorem generates_iff (hy : IsNormal Y.S) (J : Y.S.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J)
    (G : Divisor Y) (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) J s P.val → G P = (ord P s : ℝ))
    (s : Y.F) (hs : s ≠ 0) (x : Y.S) :
    GeneratesAt (-G) 1 s x → equation (Y := Y) J s x := by
  rintro ⟨_, A, hA, h⟩
  obtain ⟨V, t, hv, ht, he⟩ := local_equation (Y := Y) J hJ x
  obtain ⟨u, hu, hu'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hy
    (show x ∈ A ⊓ V from ⟨hA, hv⟩) (s/t) (div_ne_zero hs ht) (by
      intro P hp
      have heq := h P hp.1
      rw [Finsupp.neg_apply, Nat.cast_one, one_mul, ← sub_eq_add_neg, hg P _ ht (he _ hp.2)] at heq
      rw [ord, Scheme.ord_div _ hs ht]
      exact sub_eq_zero.mpr (Int.cast_injective (α := ℝ) (sub_eq_zero.mp heq)))
  obtain ⟨b, hb, hgen⟩ := he x hv
  refine ⟨b*u, ?_, ?_⟩
  · rw [map_mul, hb, hu', mul_div_cancel₀ _ ht]
  · rw [Ideal.span_singleton_mul_right_unit hu]
    exact hgen

theorem ample (a : Modification Y X) (hy : IsNormal Y.S) (I : X.S.IdealSheafData)
    (hI : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap a.f))
    (e : Y.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = a.f)
    (G : Divisor Y) (hc : Cartier G)
    (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) (I.comap a.f) s P.val → G P = (ord P s : ℝ)) :
    AmpleCartier a.f (-G) := by
  refine ⟨by simpa using Comparison.cartierInt hc (-1), fun U x hx => ?_⟩
  obtain ⟨t, A, ht, ha, hA, hle, heq⟩ := Chart.opens I a.f e he U x hx
  have : Nonempty U.val := ⟨⟨a.f x, hx⟩⟩
  let s := a.pull (X.S.germToFunctionField U.val t.val)
  have hs : s ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
  have hφ (y : Y.S) (hu : a.f y ∈ U.val) :
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (Chart.atPoint a.f U y hu t.val) = s := by
    unfold s
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hu, stalk_comm]
    rfl
  have hn (y : Y.S) (hu : a.f y ∈ U.val) : Chart.atPoint a.f U y hu t.val ≠ 0 :=
    fun h => hs ((hφ y hu).symm.trans (by rw [h, map_zero]))
  have hst (y : Y.S) (hu : a.f y ∈ U.val) : (I.ideal U).map (Chart.atPoint a.f U y hu).hom =
      IdealSheafData.stalk (I.comap a.f) y := by
    obtain ⟨V, hV, hv, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
    exact Chart.comap_germ I a.f U y hu ⟨V,hV⟩ hv
  refine ⟨1, s, A, one_pos, (section_iff _ _ _ _ hs).mpr ?_, ha, hA, fun y => ?_⟩
  · intro P hp
    obtain ⟨V, u, hv, hu, heu⟩ := local_equation (Y := Y) _ hI P.val
    have h := ord_le P u hu (heu _ hv) _ (hn P.val hp) (by
      rw [← hst P.val hp]
      exact Ideal.mem_map_of_mem _ t.property)
    rw [hφ P.val hp] at h
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, ← sub_eq_add_neg, hg P _ hu (heu _ hv)]
    exact sub_nonneg.mpr (Int.cast_le.mpr h)
  constructor
  · intro h
    refine ⟨hle h, hs, A, h, fun P hp => ?_⟩
    have hgen := (heq P.val (hle hp) (hn _ (hle hp))).mp hp
    rw [hst P.val (hle hp)] at hgen
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, hg P _ hs ⟨_, hφ P.val (hle hp), hgen⟩,
      add_neg_cancel]
  · rintro ⟨hu, h⟩
    obtain ⟨b,hb,hgen⟩ := generates_iff hy _ hI G hg s hs y h
    have hh := (FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y) Y.S.functionField)
      ((hφ y hu).trans hb.symm)
    apply (heq y hu (hn y hu)).mpr
    rw [hst y hu, hh]
    exact hgen

end ExceptionalDivisor

theorem blowup_polar (hx : IsNormal X.S) (a : Modification Y X) (hy : IsNormal Y.S)
    (I : X.S.IdealSheafData) (hI : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap a.f))
    (e : Y.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = a.f)
    (hs : ∀ x, Order.coheight x = 1 → x ∉ I.support) :
    ∃ G : Divisor Y, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
      ∀ P, G P ≠ 0 ↔ Order.coheight (a.f P.val) ≠ 1 := by
  obtain ⟨G, hc, h0, hsup, hg⟩ := ExceptionalDivisor.divisor (Y := Y) _ hI
  have ha := ExceptionalDivisor.ample a hy I hI e he G hc hg
  refine ⟨G, hc, h0, Session1.ampleOfCartier ha, fun P => ⟨?_, fun h hp =>
    h (support_full a hx hy G h0 ha P hp)⟩⟩
  intro h hp
  have hm := hsup P (Finsupp.mem_support_iff.mpr h)
  rw [Scheme.IdealSheafData.support_comap] at hm
  exact hs _ hp hm

end BCHM.Resolution
end
end
