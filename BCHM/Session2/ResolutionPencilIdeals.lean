module

public import BCHM.Session2.ResolutionFanDirections
public import BCHM.Session2.ResolutionFanPair
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart

/-! Normalized graphs from a two-generator system. The local
presentation can be changed by any common factor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


def Presents (I : X.S.IdealSheafData) (z : X.F) : Prop :=
  ∀ x : X.S, ∃ s t : X.S.presheaf.stalk x, s ≠ 0 ∧ t ≠ 0 ∧
    IdealSheafData.stalk I x = Ideal.span {s,t} ∧
    algebraMap _ X.S.functionField s / algebraMap _ X.S.functionField t = z

theorem pull_stalk (I : X.S.IdealSheafData) (a : Modification Y X) (y : Y.S) :
    IdealSheafData.stalk (I.comap a.f) y =
      (IdealSheafData.stalk I (a.f y)).map (a.f.stalkMap y).hom := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f y))
  obtain ⟨V,hV,hy,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  erw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx,Ideal.map_map,← CommRingCat.hom_comp,
    Resolution.Chart.comap_germ I a.f ⟨U,hU⟩ y hx ⟨V,hV⟩ hy,
    IdealSheafData.stalk_eq_map_germ _ y ⟨V,hV⟩ hy]

theorem effective (I : Y.S.IdealSheafData) (h : ∀ y : Y.S, Simple (IdealSheafData.stalk I y)) :
    IsEffectiveCartierDivisor I := by
  apply isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro y
  obtain ⟨t,ht,he⟩ := h y
  obtain ⟨U,hU,⟨s,hs⟩⟩ := exists_affineOpens_isPrincipal_of_stalk_isPrincipal I y ⟨t,he⟩
  have : Nonempty U.val := ⟨⟨y,hU⟩⟩
  change I.ideal U = Ideal.span {s} at hs
  have hs' : s ≠ 0 := by
    intro e
    rw [IdealSheafData.stalk_eq_map_germ _ _ U hU,hs,e,Ideal.span_singleton_eq_bot.mpr rfl,
      Ideal.map_bot] at he
    exact ht (Ideal.span_singleton_eq_bot.mp he.symm)
  exact ⟨U.val,U.property,hU,s,IsRegular.of_ne_zero hs',hs⟩

theorem divide_reg {y : Y.S} {s t : Y.S.presheaf.stalk y} (ht : t ≠ 0) :
    Reg y (algebraMap _ Y.S.functionField s / algebraMap _ Y.S.functionField t) ↔ t ∣ s := by
  refine ⟨fun ⟨w,hw⟩ => ⟨w,IsFractionRing.injective _ Y.S.functionField ?_⟩,regularRatio ht⟩
  rw [map_mul,hw,mul_div_cancel₀ _ (Scheme.algebraMap_functionField_ne_zero ht)]

variable {I : X.S.IdealSheafData} {z : X.F}

theorem Presents.ne (h : Presents I z) : I ≠ ⊥ := by
  let x := genericPoint X.S
  obtain ⟨s,t,hs,_,he,_⟩ := h x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hm : s ∈ IdealSheafData.stalk I x := he.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
  intro e
  rw [e,IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx,Scheme.IdealSheafData.ideal_bot,
    Pi.bot_apply,Ideal.map_bot] at hm
  exact hs hm

theorem Presents.compare (h : Presents I z) (a : Modification Y X) (y : Y.S) :
    (Reg y (a.pull z) ∨ Reg y (a.pull z)⁻¹) ↔
      Simple (IdealSheafData.stalk (I.comap a.f) y) := by
  obtain ⟨s,t,hs,ht,he,rfl⟩ := h (a.f y)
  let f := (a.f.stalkMap y).hom
  have hs' : f s ≠ 0 := (map_ne_zero_iff _ (stalk_injective a y)).mpr hs
  have ht' : f t ≠ 0 := (map_ne_zero_iff _ (stalk_injective a y)).mpr ht
  have hst (u) : a.pull (algebraMap _ X.S.functionField u) =
      algebraMap _ Y.S.functionField (f u) := (a.pull_stalk y u).symm
  rw [map_div₀,hst,hst,inv_div,divide_reg ht',divide_reg hs',pull_stalk,he,Ideal.map_span,
    Set.image_insert_eq,Set.image_singleton]
  refine ⟨?_,fun h => h.divide.symm⟩
  rintro (h|h)
  · exact ⟨_,ht',by rw [Set.pair_comm];exact Ideal.span_pair_eq_span_left_iff_dvd.mpr h⟩
  exact ⟨_,hs',Ideal.span_pair_eq_span_left_iff_dvd.mpr h⟩

theorem Presents.graph (h : Presents I z) (hy : IsNormal Y.S) (ha : Universal I a) :
    GraphOf z a := by
  refine ⟨hy,fun y => (h.compare a y).mpr ?_,fun Z hz g hg => ?_⟩
  · rw [pull_stalk]
    exact (initial a hy I ha y).1
  · have := (Resolution.birational g).isDominant
    exact ha.2 Z.S g.f (((tfae_isDominant_of_isIntegral g.f).out 1 2).mp this)
      (effective _ (fun x => (h.compare g x).mp (hg x)))

end BCHM.Comparison.PencilBlowup
end
end

