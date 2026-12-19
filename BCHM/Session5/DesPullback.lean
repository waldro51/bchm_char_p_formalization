module

public import BCHM.Adjunction
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Coefficients of actual divisor pullbacks at points over the generic point
and over codimension one. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {W V : Variety k}
variable {g : W.S ⟶ V.S}

lemma properLinear {D E : Divisor V} {G H : Divisor W}
    (hd : ProperRestriction g D G) (he : ProperRestriction g E H) (t : ℝ) :
    ProperRestriction g (D + t • E) (G + t • H) := by
  obtain ⟨m, c, A, hc, rfl, h⟩ := hd
  obtain ⟨n, d, B, hd, rfl, h'⟩ := he
  refine ⟨m+n, Fin.append c (fun i => t*d i), Fin.append A B, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hc, hd]
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_smul]
  · intro F
    obtain ⟨a, b, hab, hG⟩ := h F
    obtain ⟨a', b', hab', hH⟩ := h' F
    refine ⟨Fin.append a a', Fin.append b b', ?_, ?_⟩
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      · exact hab _
      · exact hab' _
    · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hG, hH, Fin.sum_univ_add,
        Finset.mul_sum]
      simp only [Fin.append_left, Fin.append_right, mul_assoc]

lemma properSum {ι : Type*} {A : ι → Divisor V} {B : ι → Divisor W}
    (h : ∀ i, ProperRestriction g (A i) (B i)) (c : ι → ℝ) (s : Finset ι) :
    ProperRestriction g (∑ i ∈ s, c i • A i) (∑ i ∈ s, c i • B i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp, ?_⟩
    exact fun _ => ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • B i)]
    exact properLinear ih (h i) (c i)

private lemma genericAlgebraMap (W : Variety k)
    (a : W.S.presheaf.stalk (genericPoint W.S)) :
    W.S.presheaf.stalkSpecializes (specializes_refl (genericPoint W.S)) a = a := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- Pullback at the generic point, written so no transport along an equality
of points is needed in the compatibility with local rings. -/
lemma inducedFieldMap (hg : Function.Surjective g) :
    ∃ φ : V.F →+* W.F, (∀ t s, RestrictsFunction g t s → φ t = s) ∧
      ∀ (x : W.S) (a : V.S.presheaf.stalk (g x)),
        φ (algebraMap (V.S.presheaf.stalk (g x)) V.S.functionField a) =
          algebraMap (W.S.presheaf.stalk x) W.S.functionField (g.stalkMap x a) := by
  let η := genericPoint W.S
  have hη : g η ⤳ genericPoint V.S := by
    obtain ⟨x, hx⟩ := hg (genericPoint V.S)
    rw [← hx]
    exact (genericPoint_specializes x).map g.continuous
  let φ : V.F →+* W.F := (V.S.presheaf.stalkSpecializes hη ≫ g.stalkMap η).hom
  have hc (x : W.S) (a : V.S.presheaf.stalk (g x)) :
      φ (algebraMap (V.S.presheaf.stalk (g x)) V.S.functionField a) =
        algebraMap (W.S.presheaf.stalk x) W.S.functionField (g.stalkMap x a) := by
    have h : V.S.presheaf.stalkSpecializes (genericPoint_specializes (g x)) ≫
        V.S.presheaf.stalkSpecializes hη ≫ g.stalkMap η =
        g.stalkMap x ≫ W.S.presheaf.stalkSpecializes (genericPoint_specializes x) := by
      rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
      exact g.stalkSpecializes_stalkMap η x (genericPoint_specializes x)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  refine ⟨φ, ?_, hc⟩
  rintro t s ⟨a, rfl, rfl⟩
  exact (hc _ a).trans (genericAlgebraMap W (g.stalkMap η a))

lemma properHorizontal (hg : Function.Surjective g) {D : Divisor V} {G : Divisor W}
    (hd : ProperRestriction g D G) (F : Prime W) (hf : g F.val = genericPoint V.S) :
    G F = 0 := by
  obtain ⟨φ, hφ, hc⟩ := inducedFieldMap hg
  obtain ⟨n, c, A, _, _, h⟩ := hd
  obtain ⟨a, b, hab, hG⟩ := h F
  rw [hG]
  apply Finset.sum_eq_zero
  intro i _
  have he : ∃ t : V.S.presheaf.stalk (g F.val),
      IsUnit t ∧ algebraMap (V.S.presheaf.stalk (g F.val)) V.S.functionField t = a i := by
    rw [hf]
    refine ⟨a i, ?_, genericAlgebraMap V (a i)⟩
    exact (isUnit_iff_ne_zero (G₀ := V.F)).mpr (show a i ≠ 0 from fun hz =>
      (hab i).2.2 ((hφ _ _ (hab i).2.1).symm.trans (by rw [hz, map_zero])))
  obtain ⟨t, ht, he⟩ := he
  rw [ord, ← hφ _ _ (hab i).2.1, ← he, hc,
    Scheme.ord_algebraMap_eq_zero_of_isUnit (ht.map (g.stalkMap F.val).hom), Int.cast_zero,
    mul_zero]

private lemma ordOverPrime (hg : Function.Surjective g) (hv : IsNormal V.S)
    (F : Prime W) (hf : Order.coheight (g F.val) = 1) :
    ∃ e : ℤ, ∀ (a : V.F) (b : W.F), RestrictsFunction g a b → b ≠ 0 →
      ord F b = e * Scheme.ord a (g F.val) := by
  obtain ⟨φ, hφ, hc⟩ := inducedFieldMap hg
  have : IsDiscreteValuationRing (V.S.presheaf.stalk (g F.val)) := primeStalkDVR hv ⟨_, hf⟩
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (V.S.presheaf.stalk (g F.val))
  let f := algebraMap (V.S.presheaf.stalk (g F.val)) V.S.functionField
  have ht0 : f t ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  refine ⟨ord F (φ (f t)), ?_⟩
  intro a b hab hb
  rw [← hφ _ _ hab] at hb ⊢
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht
    ((map_ne_zero φ).mp hb)
  rw [Units.smul_def, Algebra.smul_def] at hu
  have hu0 : f u ≠ 0 := Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero
  have hup : Scheme.ord (φ (f u)) F.val = 0 := by
    rw [show φ (f u) = _ from hc F.val u]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (u.isUnit.map (g.stalkMap F.val).hom)
  rw [hu, map_mul, map_zpow₀, ord, Scheme.ord_mul ((map_ne_zero φ).mpr hu0)
    (zpow_ne_zero _ ((map_ne_zero φ).mpr ht0)), hup, zero_add, Scheme.ord_zpow,
    Scheme.ord_mul hu0 (zpow_ne_zero _ ht0),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit, zero_add,
    Scheme.ord_zpow_algebraMap_irreducible ht, mul_comm]
  rfl

lemma properOffPrime (hg : Function.Surjective g) (hv : IsNormal V.S)
    {D : Divisor V} {G : Divisor W} (hd : ProperRestriction g D G)
    (F : Prime W) (Q : Prime V) (hf : g F.val = Q.val) (hq : D Q = 0) :
    G F = 0 := by
  obtain ⟨e, he⟩ := ordOverPrime hg hv F (by rw [hf, Q.property])
  obtain ⟨n, c, A, _, rfl, h⟩ := hd
  obtain ⟨a, b, hab, hG⟩ := h F
  rw [Finsupp.finsetSum_apply] at hq
  rw [hG, ← mul_zero (e : ℝ), ← hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨⟨O, ho, _, hO⟩, hab, hb⟩ := hab i
  rw [he _ _ hab hb, hf, Finsupp.smul_apply, smul_eq_mul,
    hO Q (hf ▸ ho), Int.cast_mul, mul_left_comm]
  rfl

end BCHM.NV
end
end
