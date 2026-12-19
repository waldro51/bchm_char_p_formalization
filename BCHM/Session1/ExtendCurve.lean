module

public import BCHM.Session1.Restriction
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.Extension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Extension over a normal curve with fixed base map. This uses the
relative valuative extension lemma in the proof of Stacks 0BXZ. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U T : Variety k} {π : X.S ⟶ U.S}

private lemma curve_height (hd : topologicalKrullDim T.S = 1) (x : T.S)
    (hx : x ≠ genericPoint T.S) : Order.coheight x = 1 := by
  have hg (y : T.S) : y ≤ genericPoint T.S := (genericPoint_spec T.S).specializes trivial
  have h : Order.krullDim T.S = 1 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T.S))]
    exact hd
  have hle : Order.coheight x ≤ 1 :=
    WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans h.le)
  refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr ?_)
  rw [Ne,Order.coheight_eq_zero]
  intro hm
  exact hx (Specializes.antisymm (show x ⤳ genericPoint T.S from hm (hg x)) (hg x)).eq

private lemma separated_variety (Y : Variety k) : Y.S.IsSeparated := by
  have := Y.quasiProjective.isSeparated
  rw [Scheme.isSeparated_iff,← CategoryTheory.Limits.terminal.comp_from Y.toSpec]
  infer_instance

theorem extendCurve (hπ : ProjectiveOver π) (hn : IsNormal T.S)
    (hd : topologicalKrullDim T.S = 1) (_hpr : IsHProjective T.toSpec)
    (u : Spec (.of k) ⟶ U.S) (_hu : u ≫ U.toSpec = 𝟙 _)
    (f : Spec (.of T.F) ⟶ X.S)
    (hf : f ≫ π = T.S.fromSpecStalk (genericPoint T.S) ≫ T.toSpec ≫ u) :
    ∃ g : T.S ⟶ X.S, T.S.fromSpecStalk (genericPoint T.S) ≫ g = f ∧
      g ≫ π = T.toSpec ≫ u := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  have := separated_variety X
  have := separated_variety U
  have := T.compact
  have : IsNoetherian T.S := AlgebraicGeometry.IsNoetherian.mk
  let b := T.toSpec ≫ u
  let r := Scheme.RationalMap.ofFunctionField b π f hf
  have : r.IsOver b π := (Scheme.RationalMap.equivFunctionFieldOver b π ⟨f,hf⟩).property
  let p := r.toPartialMap
  have hp : p.IsOver b π := inferInstance
  have hg : genericPoint T.S ∈ p.domain :=
    (genericPoint_spec T.S).mem_open_set_iff p.domain.is_open' |>.mpr
      (by obtain ⟨x,hx⟩ := p.dense_domain.nonempty; exact ⟨x,trivial,hx⟩)
  have ht : p.domain = ⊤ := by
    refine top_unique fun x _ => ?_
    by_contra hx
    have hx' : x ≠ genericPoint T.S := by rintro rfl; exact hx hg
    have : IsDiscreteValuationRing (T.S.presheaf.stalk x) :=
      primeStalkDVR hn ⟨x,curve_height hd x hx'⟩
    obtain ⟨W,hW,hw,g,_,he⟩ := exists_open_extension_of_valuationRing_stalk
      b π x p.domain p.hom (p.over b π) (by simp [p.dense_domain.closure_eq])
      (Or.inr inferInstance)
    let q : T.S.PartialMap X.S := ⟨W,p.dense_domain.mono hW,g⟩
    have he' : q.toRationalMap = p.toRationalMap := by
      refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨p.domain,p.dense_domain,hW,le_rfl,?_⟩
      change T.S.homOfLE hW ≫ g = T.S.homOfLE le_rfl ≫ p.hom
      simp [he]
    have hm := Scheme.RationalMap.mem_domain.mpr
      (show ∃ z, x ∈ Scheme.PartialMap.domain z ∧ z.toRationalMap = q.toRationalMap from ⟨q,hw,rfl⟩)
    rw [he'.trans (Scheme.RationalMap.toRationalMap_toPartialMap r)] at hm
    exact hx hm
  let e := T.S.isoOfEq ht ≪≫ T.S.topIso
  let g := e.inv ≫ p.hom
  have he : e.inv ≫ p.domain.ι = 𝟙 T.S := by
    simp [e]
  have hg' : p = g.toPartialMap := by
    refine Scheme.PartialMap.ext p g.toPartialMap ht ?_
    change p.hom = e.hom ≫ e.inv ≫ p.hom
    simp only [Iso.hom_inv_id_assoc]
  refine ⟨g,?_,?_⟩
  · have heq := (congrArg Scheme.PartialMap.toRationalMap hg').symm.trans
      (Scheme.RationalMap.toRationalMap_toPartialMap r)
    have hh := congrArg Scheme.RationalMap.fromFunctionField heq
    exact (Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap g (genericPoint T.S)).symm.trans
      (hh.trans (Scheme.RationalMap.fromFunctionField_ofFunctionField b π f hf))
  · change e.inv ≫ p.hom ≫ π = b
    rw [p.over b π,← Category.assoc,he,Category.id_comp]

end BCHM.Session1
end
