module
public import BCHM.Session2.ResolutionPencilModel
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.AmpleModels
import BCHM.Session3.SpreadGeometry
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise

/-! A normalized graph commutes with restriction to any nonempty
open of the base. The universal property of the normalized blowup
applies to dominant morphisms from normal schemes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Comparison Comparison.PencilBlowup Comparison.FanBlowup
variable {k : Type u} [Field k] {X W Y T : Variety k}
    {I : X.S.IdealSheafData} {z : X.F}

theorem stalk_comap (I : X.S.IdealSheafData) (f : Y.S ⟶ X.S) (y : Y.S) :
    IdealSheafData.stalk (I.comap f) y =
      (IdealSheafData.stalk I (f y)).map (f.stalkMap y).hom := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f y))
  obtain ⟨V,hV,hy,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  erw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx,Ideal.map_map,← CommRingCat.hom_comp,
    Resolution.Chart.comap_germ I f ⟨U,hU⟩ y hx ⟨V,hV⟩ hy,
    IdealSheafData.stalk_eq_map_germ _ y ⟨V,hV⟩ hy]

theorem simple_over (h : Presents I z) (a : Y.S ⟶ X.S) [IsDominant a] (y : Y.S)
    (hr : Reg y (dominantFunctionFieldMap a z) ∨ Reg y (dominantFunctionFieldMap a z)⁻¹) :
    Simple (IdealSheafData.stalk (I.comap a) y) := by
  obtain ⟨s,t,hs,ht,he,rfl⟩ := h (a y)
  let f := (a.stalkMap y).hom
  have hst (u) : dominantFunctionFieldMap a (algebraMap _ X.S.functionField u) =
      algebraMap _ Y.S.functionField (f u) := dominant_stalk a y u
  have hne (u) (hu : u ≠ 0) : f u ≠ 0 := by
    intro h0
    have hv := (map_ne_zero (dominantFunctionFieldMap a)).mpr
      (Scheme.algebraMap_functionField_ne_zero hu)
    exact hv (by rw [hst,h0,map_zero])
  have hs' := hne s hs
  have ht' := hne t ht
  rw [map_div₀,hst,hst,inv_div,divide_reg ht',divide_reg hs'] at hr
  rw [stalk_comap,he,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  rcases hr with h|h
  · exact ⟨_,ht',by rw [Set.pair_comm];exact Ideal.span_pair_eq_span_left_iff_dvd.mpr h⟩
  exact ⟨_,hs',Ideal.span_pair_eq_span_left_iff_dvd.mpr h⟩

theorem factor_dominant (h : Presents I z) (b : Modification W X) (hb : GraphOf z b)
    (a : Y.S ⟶ X.S) [IsDominant a] (hy : IsNormal Y.S)
    (hr : ∀ y, Reg y (dominantFunctionFieldMap a z) ∨ Reg y (dominantFunctionFieldMap a z)⁻¹) :
    ∃ i : Y.S ⟶ W.S, i ≫ b.f = a := by
  obtain ⟨Z,c,hz,hc⟩ := universal _ h.ne
  obtain ⟨i,hi,_⟩ := hb.2.2 Z hz c (h.graph hz hc).2.1
  obtain ⟨j,hj,_⟩ := hc.2 Y.S a
    (((tfae_isDominant_of_isIntegral a).out 1 2).mp (inferInstance : IsDominant a))
    (effective _ fun y => simple_over h a y (hr y))
  exact ⟨j ≫ i,by rw [Category.assoc,hi,hj]⟩

theorem reg_open (i : Y.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i] (y : Y.S) (f : X.F) :
    Reg y (dominantFunctionFieldMap i f) ↔ Reg (i y) f := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.stalkMap y)).2 u
    exact ⟨v,(dominantFunctionFieldMap i).injective ((dominant_stalk i y v).trans hu)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨i.stalkMap y u,(dominant_stalk i y u).symm⟩

theorem graph_open (h : Presents I z) (b : Modification W X) (hb : GraphOf z b)
    (a : Modification Y T) (i : T.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (hi : i ≫ X.toSpec = T.toSpec)
    (ha : GraphOf (dominantFunctionFieldMap i z) a) :
    ∃ j : Y.S ⟶ W.S, IsOpenImmersion j ∧ j ≫ W.toSpec = Y.toSpec ∧
      j ≫ b.f = a.f ≫ i ∧ Set.range j = b.f ⁻¹' Set.range i := by
  have : IsDominant a.f := ⟨(Resolution.surjective a).denseRange⟩
  have he : dominantFunctionFieldMap (a.f ≫ i) z = a.pull (dominantFunctionFieldMap i z) := by
    rw [dominantFunctionFieldMap_comp]
    exact Open.pull_eq a _
  obtain ⟨l,hl⟩ := factor_dominant h b hb (a.f ≫ i) ha.1 (by rw [he]; exact ha.2.1)
  obtain ⟨Z,c,j,hj,hj',hz,hc,hr⟩ := Glue.base_open b hb.1 i hi
  have := Open.dominant j
  have hreg (x : Z.S) :
      Reg x (c.pull (dominantFunctionFieldMap i z)) ∨
      Reg x (c.pull (dominantFunctionFieldMap i z))⁻¹ := by
    rw [Open.pull_square c b i j hc,← map_inv₀,reg_open,reg_open]
    exact hb.2.1 (j x)
  obtain ⟨m,hm,_⟩ := ha.2.2 Z hz c hreg
  have hs : Set.range l ⊆ Set.range j := by
    rw [hr]
    rintro _ ⟨y,rfl⟩
    exact ⟨a.f y,congrArg (fun q : Y.S ⟶ X.S => q y) hl.symm⟩
  let n := IsOpenImmersion.lift j l hs
  have hn : n ≫ j = l := IsOpenImmersion.lift_fac _ _ _
  have hn' : n ≫ c.f = a.f := by
    rw [← cancel_mono i,Category.assoc,← hc,← Category.assoc,hn,hl]
  have : IsIso n := ⟨m,Models.uniqueOver a a _ _
    (by rw [Category.assoc,hm,hn']) (Category.id_comp _),
    Models.uniqueOver c c _ _ (by rw [Category.assoc,hn',hm]) (Category.id_comp _)⟩
  refine ⟨n ≫ j,inferInstance,?_,by rw [hn,hl],?_⟩
  · rw [← b.projective.2,← Category.assoc,hn,hl,Category.assoc,hi,a.projective.2]
  · rw [← hr]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨n x,rfl⟩
    rintro ⟨x,rfl⟩
    refine ⟨inv n x,?_⟩
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply (inv n) n,IsIso.inv_hom_id]
    rfl

end BCHM.Graphs.Generic
end
