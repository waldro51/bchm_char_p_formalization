module

public import BCHM.Session5.DesProper
public import BCHM.Session5.DesFreePull
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Pulling base ideals through the comparison square. The base ideal of
the resolved system is locally contained in the principal fixed ideal. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {V W X Y : Variety k}

lemma effectiveGerm (hx : IsNormal X.S) {D : Divisor X} (hd : 0 ≤ D) (hc : Cartier D)
    (x : X.S) : ∃ t : X.S.presheaf.stalk x,
      LocalEquation D x (algebraMap (X.S.presheaf.stalk x) X.S.functionField t) := by
  obtain ⟨u, O, ho, hu, he⟩ := Session1.frames_of_cartier hc x
  have hh : ∀ P : Prime X, P.val ∈ O → 0 ≤ ord P u := fun P h =>
    Int.cast_nonneg_iff (R := ℝ) |>.mp ((show 0 ≤ D P from hd P).trans_eq (he P h))
  obtain ⟨t, ht⟩ := Session1.germ_of_order_nonneg hx ho _ hh
  exact ⟨t, by rw [ht]; exact ⟨O,ho,hu,he⟩⟩

lemma sectionScale {D : Divisor X} {s : X.F} {m : ℕ} :
    IsSection (m • D) ⊤ 1 s ↔ IsSection D ⊤ m s := by
  simp only [IsSection, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_one, one_mul]

lemma fixedCartier (hv : IsNormal V.S) {D : Divisor V} (R : Parts D) :
    Cartier (R.m • R.F) := by
  have ht := pullCartier hv R.normal R.cartier (pullsMultiple R.a R.total R.m)
  rw [smul_add] at ht
  simpa only [← sub_eq_add_neg, add_sub_cancel_left] using
    Session1.cartier_add ht (Session1.cartier_neg R.freeCartier)

lemma fixedDivides (hv : IsNormal V.S) {D : Divisor V} (R : Parts D)
    (x : R.Y.S) (b : R.Y.S.presheaf.stalk x)
    (hb : LocalEquation (R.m • R.F) x (algebraMap (R.Y.S.presheaf.stalk x) R.Y.S.functionField b))
    (z : V.S.presheaf.stalk (R.a.f x)) (hz : z ∈ baseGenerators (R.m • D) (R.a.f x)) :
    b ∣ R.a.f.stalkMap x z := by
  obtain ⟨t,s,ht,hs,he⟩ := hz
  have h := pullEquation hv R.normal R.cartier (pullsMultiple R.a R.total R.m) ht
  have h' := Session1.frame_mul h (Session1.frame_inv hb)
  rw [smul_add, ← sub_eq_add_neg, add_sub_cancel_right] at h'
  obtain ⟨v, hv⟩ := multiplyGerm R.normal trivial h'
    (R.allSections s (sectionScale.mp hs))
  let r := algebraMap (R.Y.S.presheaf.stalk x) R.Y.S.functionField b
  have hr : r ≠ 0 := by obtain ⟨_,_,h0,_⟩ := hb; exact h0
  refine ⟨v, ?_⟩
  apply FaithfulSMul.algebraMap_injective _ R.Y.S.functionField
  rw [map_mul, R.a.pull_stalk, he, map_mul, hv]
  change _ = r * (R.a.pull t * r⁻¹ * R.a.pull s)
  rw [← mul_assoc, mul_left_comm r, mul_inv_cancel₀ hr, mul_one]

lemma fixedDividesGraph (hv : IsNormal V.S) {D : Divisor V} (R : Parts D)
    (g : Y.S ⟶ R.Y.S) (q : Y.S ⟶ W.S) (f : W.S ⟶ V.S)
    (h : g ≫ R.a.f = q ≫ f) (y : Y.S)
    (b : R.Y.S.presheaf.stalk (g y))
    (hb : LocalEquation (R.m • R.F) (g y)
      (algebraMap (R.Y.S.presheaf.stalk (g y)) R.Y.S.functionField b))
    (z : W.S.presheaf.stalk (q y))
    (hz : z ∈ Ideal.span ((f.stalkMap (q y)) '' baseGenerators (R.m • D) (f (q y)))) :
    g.stalkMap y b ∣ q.stalkMap y z := by
  have hh : ∀ v ∈ baseGenerators (R.m • D) ((q ≫ f) y),
      g.stalkMap y b ∣ (q ≫ f).stalkMap y v := by
    rw [← h]
    intro v hv'
    rw [Scheme.Hom.stalkMap_comp]
    exact map_dvd (g.stalkMap y).hom (fixedDivides hv R _ b hb v hv')
  apply Ideal.mem_span_singleton.mp
  suffices hle : Ideal.span (f.stalkMap (q y) '' baseGenerators (R.m • D) (f (q y))) ≤
      (Ideal.span {g.stalkMap y b}).comap (q.stalkMap y).hom from hle hz
  apply Ideal.span_le.mpr
  rintro _ ⟨v,hv',rfl⟩
  specialize hh v hv'
  rw [Scheme.Hom.stalkMap_comp] at hh
  exact Ideal.mem_span_singleton.mpr hh

end BCHM.NV
end
end
