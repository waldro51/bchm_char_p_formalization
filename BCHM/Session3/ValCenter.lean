module

public import BCHM.ValuationsSteps
public import Mathlib.RingTheory.Valuation.ValuationSubring
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A centre is determined by the valuative map to a separated variety.
On affine charts, membership of the centre is given by closed inequalities. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}

lemma Weight.inverse (h : Weight X v) (f : X.F) : v f⁻¹ = -v f := by
  by_cases hf : f = 0
  · simp [hf,h.1]
  have he := h.2.2.1 _ _ (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf,h.one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

def Weight.ring (h : Weight X v) : ValuationSubring X.F where
  carrier := {x | 0 ≤ v x}
  zero_mem' := h.1.symm.le
  one_mem' := h.one.symm.le
  neg_mem' := by intro x hx; change 0 ≤ v (-x); rw [h.neg]; exact hx
  add_mem' := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · rwa [hx0,zero_add]
    by_cases hy0 : y = 0
    · rwa [hy0,add_zero]
    by_cases hxy : x + y = 0
    · rw [hxy]; exact h.1.symm.le
    exact le_trans (le_min hx hy) (h.2.2.2 _ _ hx0 hy0 hxy)
  mul_mem' := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · rw [hx0,zero_mul]; exact h.1.symm.le
    by_cases hy0 : y = 0
    · rw [hy0,mul_zero]; exact h.1.symm.le
    change 0 ≤ v (x*y)
    rw [h.2.2.1 _ _ hx0 hy0]
    exact add_nonneg hx hy
  mem_or_inv_mem' := by
    intro x
    change 0 ≤ v x ∨ 0 ≤ v x⁻¹
    rw [h.inverse,neg_nonneg]
    exact le_total _ _

lemma Weight.unit_zero (h : Weight X v) (x : h.ring) (hx : IsUnit x) : v x = 0 := by
  obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp hx
  have hxy : (1:X.F) = x.val*y.val := congrArg Subtype.val hy
  have he := h.2.2.1 _ _ (left_ne_zero_of_mul (hxy ▸ one_ne_zero : x.val*y.val ≠ 0))
    (right_ne_zero_of_mul (hxy ▸ one_ne_zero : x.val*y.val ≠ 0))
  rw [← hxy,h.one] at he
  linarith [(show 0 ≤ v x from x.property),(show 0 ≤ v y from y.property)]

lemma Center.nonneg (h : Weight X v) {x : X.S} (hc : Center X v x)
    (a : X.S.presheaf.stalk x) : 0 ≤ v (germ X x a) := by
  by_cases ha : a = 0
  · simp [ha,h.1]
  exact (hc a ha).1

lemma Center.valuative_map (h : Weight X v) {x : X.S} (hc : Center X v x) :
    ∃ f : Spec (CommRingCat.of h.ring) ⟶ X.S,
      f (IsLocalRing.closedPoint h.ring) = x ∧
      Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ f =
        X.S.fromSpecStalk (genericPoint X.S) := by
  let g := (germ X x).codRestrict h.ring (hc.nonneg h)
  have : IsLocalHom g := by
    constructor
    intro a ha
    by_contra hnu
    have ha0 : a ≠ 0 := fun e => ha.ne_zero (by rw [e,map_zero])
    exact ((hc a ha0).2.mpr hnu).ne' (h.unit_zero (g a) ha)
  let φ := CommRingCat.ofHom g
  refine ⟨Spec.map φ ≫ X.S.fromSpecStalk x,?_,?_⟩
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  · have hx : genericPoint X.S ⤳ x := (genericPoint_spec X.S).specializes trivial
    rw [← Spec.map_comp_assoc]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk hx

lemma Weight.unique_map (h : Weight X v) (f g : Spec (CommRingCat.of h.ring) ⟶ X.S)
    (he : Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F)) ≫ g) : f = g := by
  have hsep : X.S.IsSeparated := by
    obtain ⟨n, i, _, hi, e⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from X.toSpec, ← e]
    infer_instance
  have hd : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap h.ring X.F))) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap h.ring X.F))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le
  exact ext_of_isDominant _ he

lemma Weight.center_unique (h : Weight X v) {x y : X.S} (hx : Center X v x) (hy : Center X v y) :
    x = y := by
  obtain ⟨f,hf,he⟩ := hx.valuative_map h
  obtain ⟨g,hg,he'⟩ := hy.valuative_map h
  rw [h.unique_map f g (he.trans he'.symm)] at hf
  exact hf.symm.trans hg

lemma Center.affine_iff (h : Weight X v) {x : X.S} (hc : Center X v x)
    (U : X.S.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    x ∈ U ↔ ∀ s : Γ(X.S,U), 0 ≤ v (algebraMap Γ(X.S,U) X.S.functionField s) := by
  constructor
  · intro hx s
    have he := hc.nonneg h (X.S.presheaf.germ U x hx s)
    unfold germ at he
    rw [X.S.algebraMap_germ_eq_germToFunctionField hx] at he
    exact he
  intro hs
  obtain ⟨f,hf,hf'⟩ := hc.valuative_map h
  let g := (algebraMap Γ(X.S,U) X.S.functionField).codRestrict h.ring hs
  have e : f = Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec := by
    apply h.unique_map
    rw [hf',← Spec.map_comp_assoc]
    exact (hU.fromSpecStalk_eq_fromSpecStalk (((genericPoint_spec X.S).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U)))).symm
  erw [e,Scheme.Hom.comp_apply] at hf
  change x ∈ (U : Set X.S)
  rw [← hU.range_fromSpec]
  exact ⟨_,hf⟩

end BCHM.Graphs
end
end
