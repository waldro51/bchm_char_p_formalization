module

public import BCHM.Session2.ResolutionFanRatios
public import BCHM.Session2.ResolutionFanLifts
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization

/-! Separatedness identifies the centres of two copies of the same
local chart in the common function field. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {C : Crossing D} {E P : Prime Y}

theorem samePrime (e : P.val ⤳ E.val) : E = P := by
  have hlo := Scheme.le_iff_specializes.mpr e
  by_contra hn
  have hlt := lt_of_le_not_ge hlo (fun h => hn (Subtype.ext
    ((Scheme.le_iff_specializes.mp h).antisymm e).eq))
  have hc := Order.coheight_add_one_le hlt
  rw [P.property,E.property] at hc
  norm_num at hc

theorem sameOfInclusion (h : ∀ z : Y.S.presheaf.stalk E.val, ∃ z' : Y.S.presheaf.stalk P.val,
    algebraMap _ Y.S.functionField z = algebraMap _ Y.S.functionField z') : E = P := by
  let A := Y.S.presheaf.stalk E.val
  let B := Y.S.presheaf.stalk P.val
  let i := algebraMap A Y.S.functionField
  let j := algebraMap B Y.S.functionField
  choose f hf using h
  have hJ : Function.Injective j := IsFractionRing.injective B Y.S.functionField
  let φ : A →+* B :=
    { toFun := f
      map_zero' := hJ (by rw [← hf,map_zero,map_zero])
      map_one' := hJ (by rw [← hf,map_one,map_one])
      map_add' := fun a b => hJ (by rw [← hf,map_add,map_add,← hf,← hf])
      map_mul' := fun a b => hJ (by rw [← hf,map_mul,map_mul,← hf,← hf]) }
  let m : A ⟶ B := CommRingCat.ofHom φ
  let b : B ⟶ Y.S.functionField := CommRingCat.ofHom j
  have he : m ≫ b = Y.S.presheaf.stalkSpecializes (genericPoint_specializes E.val) :=
    CommRingCat.hom_ext (RingHom.ext fun z => (hf z).symm)
  have hsep : Y.S.IsSeparated := by
    obtain ⟨n,c,_,hc,eq⟩ := Y.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [Scheme.isSeparated_iff,← CategoryTheory.Limits.terminal.comp_from Y.toSpec,← eq]
    infer_instance
  have hd : IsDominant (Spec.map b) := by
    constructor
    change DenseRange (PrimeSpectrum.comap j)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,(RingHom.injective_iff_ker_eq_bot _).mp hJ]
    exact bot_le
  have heq : Spec.map m ≫ Y.S.fromSpecStalk E.val = Y.S.fromSpecStalk P.val := by
    apply ext_of_isDominant (Spec.map b)
    rw [← Spec.map_comp_assoc,he,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes P.val)).symm
  apply samePrime
  have hm : P.val ∈ Set.range (Y.S.fromSpecStalk E.val) :=
    ⟨Spec.map m (closedPoint B),by erw [← Scheme.Hom.comp_apply,heq,Scheme.fromSpecStalk_closedPoint]⟩
  rw [Scheme.range_fromSpecStalk] at hm
  exact hm

theorem RegularRay.unique {r p : Ray} (h : RegularRay C a E r p) (e : a.f E.val = C.x)
    (h' : RegularRay C a P r p) (e' : a.f P.val = C.x) : E = P := by
  obtain ⟨s,t,hp⟩ := pair C
  obtain ⟨u,v,hu,hv,hm,_,_,hg,_⟩ := h e s t hp
  obtain ⟨u',v',hu',hv',hm',_,_,_,_,hf⟩ := h' e' s t hp
  let i := algebraMap (Y.S.presheaf.stalk E.val) Y.S.functionField
  let j := algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField
  have he (z) : i (centreMap a e z) = j (centreMap a e' z) :=
    (centreMap.comm e z).trans (centreMap.comm e' z).symm
  apply sameOfInclusion
  refine hg.inclusion hm hm' hf i j he ?_ ?_
  · apply mul_left_cancel₀ (pow_ne_zero p.1 (Scheme.algebraMap_functionField_ne_zero
      ((map_ne_zero_iff _ (centreMap.inj e)).mpr hp.axes.2.2.2)))
    change i (centreMap a e t)^p.1 * i u = i (centreMap a e t)^p.1 * j u'
    rw [← map_pow,← map_mul,← hu,map_pow,he,map_pow,he,← map_pow j (centreMap a e' s),← map_pow j (centreMap a e' t),← map_mul,← hu']
  · apply mul_left_cancel₀ (pow_ne_zero r.2 (Scheme.algebraMap_functionField_ne_zero
      ((map_ne_zero_iff _ (centreMap.inj e)).mpr hp.axes.2.2.1)))
    change i (centreMap a e s)^r.2 * i v = i (centreMap a e s)^r.2 * j v'
    rw [← map_pow,← map_mul,← hv,map_pow,he,map_pow,he,← map_pow j (centreMap a e' t),← map_pow j (centreMap a e' s),← map_mul,← hv']

theorem Model.unique (h : Model D F a N) (e : a.f E.val = C.x) (e' : a.f P.val = C.x)
    {i : Fin (m+1)} (hi : i ≠ Fin.last m)
    (hr : Weight D a E (F.v i)) (hr' : Weight D a P (F.v i)) : E = P := by
  let j : Fin m := ⟨i.val,lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => hi (Fin.ext e))⟩
  have hij : i = j.castSucc := rfl
  rw [hij] at hr hr'
  exact (h.regularRay j hr).unique e (h.regularRay j hr') e'

end BCHM.Comparison.FanBlowup
end
end

