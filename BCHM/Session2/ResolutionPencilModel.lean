module

public import BCHM.Session2.ResolutionPencilIdeals
import BCHM.Session3.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

/-! The pencil graphs over the two bases. On the source the graph
is the normalized blowup of the sum of the two Cartier ideals. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


theorem affine_presents (z : X.F) (hz : z ≠ 0) [IsAffine X.S] :
    ∃ I, Presents I z := by
  have := functionField_isFractionRing_of_isAffineOpen X.S ⊤ (isAffineOpen_top _)
  obtain ⟨s,t,ht,hs⟩ := IsFractionRing.div_surjective Γ(X.S,⊤) z
  refine ⟨Scheme.IdealSheafData.ofIdealTop (Ideal.span {s,t}),fun x => ?_⟩
  let f := (X.S.presheaf.germ ⊤ x (Opens.mem_top x)).hom
  have hg (a) : algebraMap _ X.S.functionField (f a) = algebraMap Γ(X.S,⊤) X.S.functionField a :=
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) a
  have he : algebraMap _ X.S.functionField (f s) / algebraMap _ X.S.functionField (f t) = z := by
    rw [hg,hg,hs]
  refine ⟨f s,f t,fun h => hz (by rw [← he,h,map_zero,zero_div]),
    fun h => hz (by rw [← he,h,map_zero,div_zero]),?_,he⟩
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨⊤,isAffineOpen_top _⟩ (Opens.mem_top x),
    Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_map,← CommRingCat.hom_comp,
    X.S.presheaf.germ_res,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]

theorem affine_graph (z : X.F) (hz : z ≠ 0) [IsAffine X.S] :
    ∃ (Y : Variety k) (a : Modification Y X), GraphOf z a := by
  obtain ⟨I,hI⟩ := affine_presents z hz
  obtain ⟨Y,a,hy,ha⟩ := universal I hI.ne
  exact ⟨Y,a,hI.graph hy ha⟩

theorem divisor_mu (J : PencilWeights C) :
    Principal (J.l • D.A.divisor - J.m • D.S.divisor) J.μ := by
  have hz := inv_ne_zero J.rel.1
  have ht := pow_ne_zero J.m C.divt.1
  have hu := pow_ne_zero J.l C.divu.1
  refine ⟨div_ne_zero (mul_ne_zero hz hu) ht,fun P => ?_⟩
  have he := J.rel.2 P
  have hs := C.divt.2 P
  have ha := C.divu.2 P
  rw [PencilWeights.μ,ord,Scheme.ord_div _ (mul_ne_zero hz hu) ht,Scheme.ord_mul hz hu,
    Scheme.ord_inv,Scheme.ord_pow,Scheme.ord_pow]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Int.cast_sub,Int.cast_add,
    Int.cast_neg,Int.cast_mul,Int.cast_natCast] at *
  rw [← he,← hs,← ha]
  ring

theorem sum_stalk {I K : X.S.IdealSheafData} {x : X.S}
    {s t : X.S.presheaf.stalk x} (hs : IdealSheafData.stalk I x = Ideal.span {s})
    (ht : IdealSheafData.stalk K x = Ideal.span {t}) :
    IdealSheafData.stalk (I ⊔ K) x = Ideal.span {s,t} := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx,Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,
    Ideal.map_sup,← IdealSheafData.stalk_eq_map_germ I,← IdealSheafData.stalk_eq_map_germ K,hs,ht,
    ← Ideal.span_union,Set.singleton_union]

theorem pencil_presents (J : PencilWeights C) {I K : X.S.IdealSheafData}
    (hI : Represents I (J.m • D.S.divisor)) (hK : Represents K (J.l • D.A.divisor)) :
    Presents (I ⊔ K) J.μ := by
  intro x
  have hx := D.dlt.1.2.1.1
  obtain ⟨s,hs,hs',_⟩ := valueInRing hx J.cartier.1 x
  obtain ⟨t,ht,ht',_⟩ := valueInRing hx J.cartier.2 x
  have hsi := hI.stalk hs
  have hti := hK.stalk ht
  obtain ⟨U,hU,hs0,hs⟩ := hs
  obtain ⟨V,hV,ht0,ht⟩ := ht
  obtain ⟨h0,hμ⟩ := divisor_mu J
  let g := algebraMap (X.S.presheaf.stalk x) X.S.functionField
  have h : ∀ P : Prime X, P.val ∈ U ⊓ V → ord P (J.μ*g s/g t) = 0 := by
    intro P hP
    have he := hμ P
    rw [Finsupp.sub_apply,hs P hP.1,ht P hP.2] at he
    unfold ord at *
    rw [Scheme.ord_div _ (mul_ne_zero h0 hs0) ht0,Scheme.ord_mul h0 hs0]
    exact_mod_cast (show (ord P J.μ : ℝ) + ord P (g s) - ord P (g t) = 0 by
      unfold ord g
      linarith)
  obtain ⟨w,hw,hw'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hx
    (show x ∈ U ⊓ V from ⟨hU,hV⟩) _ (div_ne_zero (mul_ne_zero h0 hs0) ht0) h
  refine ⟨t*w,s,mul_ne_zero ht' hw.ne_zero,hs',?_,?_⟩
  · rw [sup_comm]
    apply sum_stalk _ hsi
    rwa [Ideal.span_singleton_mul_right_unit hw]
  rw [map_mul,hw']
  field_simp

structure Blown (J : PencilWeights C) (a : Modification Y X) : Prop where
  graph : GraphOf J.μ a
  charts : ∀ (y : Y.S) (s t : X.S.presheaf.stalk (a.f y)),
    LocalEquation (J.m • D.S.divisor) (a.f y) (algebraMap _ X.S.functionField s) →
    LocalEquation (J.l • D.A.divisor) (a.f y) (algebraMap _ X.S.functionField t) →
    FanBlowup.Initial (a.f.stalkMap y).hom (Ideal.span {s,t})

theorem blow_pencil (J : PencilWeights C) : ∃ (Y : Variety k) (a : Modification Y X), Blown J a := by
  obtain ⟨I,hI⟩ := supported D.dlt.1.2.1.1 D.S J.m
  obtain ⟨K,hK⟩ := supported D.dlt.1.2.1.1 D.A J.l
  have hp := pencil_presents J hI hK
  obtain ⟨Y,a,hy,ha⟩ := universal _ hp.ne
  refine ⟨Y,a,hp.graph hy ha,fun y s t hs ht => ?_⟩
  rw [← sum_stalk (hI.stalk hs) (hK.stalk ht)]
  exact initial a hy _ ha y

end BCHM.Comparison.PencilBlowup
end
end

