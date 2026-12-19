module

public import BCHM.Session5.DesModels
public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Actual pullback along a surjection, and the relative ampleness of a very
ample divisor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W V U : Variety k}

lemma VeryAmple.relative {A : Divisor X} (ha : VeryAmple A) (π : X.S ⟶ U.S) :
    Ample π A := by
  obtain ⟨hc, n, s, hs, hgen, hO⟩ := ha
  refine Session1.ampleOfCartier ⟨hc, fun V x hx => ?_⟩
  obtain ⟨i, hi⟩ := hgen x
  obtain ⟨O, _, ho, he, _⟩ := hO i
  refine ⟨1, s i, O ⊓ π ⁻¹ᵁ V.val, Nat.one_pos, ?_, ⟨(he _).mpr hi, hx⟩, ?_, fun y => ?_⟩
  · exact (hs i).2.imp_right fun h P _ => h P trivial
  · have : IsAffine O := ho
    have := U.quasiProjective.isSeparated
    have : IsAffineHom (O.ι ≫ π) := IsAffineHom.of_comp _ U.toSpec
    have ht : IsAffineOpen (O.ι ⁻¹ᵁ π ⁻¹ᵁ V.val) := V.property.preimage (O.ι ≫ π)
    rw [← O.ι.isAffineOpen_iff_of_isOpenImmersion, O.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι] at ht
    exact ht
  · exact and_comm.trans (and_congr_right fun _ => he y)

lemma surjectiveFieldMap {f : W.S ⟶ V.S} (hs : Function.Surjective f) :
    ∃ φ : V.F →+* W.F, (∀ t s, RestrictsFunction f t s ↔ φ t = s) ∧
      ∀ (x : W.S) (a : V.S.presheaf.stalk (f x)),
        φ (algebraMap (V.S.presheaf.stalk (f x)) V.S.functionField a) =
          algebraMap (W.S.presheaf.stalk x) W.S.functionField (f.stalkMap x a) := by
  obtain ⟨φ, hφ, hc⟩ := inducedFieldMap hs
  refine ⟨φ, fun t s => ⟨hφ t s, ?_⟩, hc⟩
  let η := genericPoint W.S
  have he : f η = genericPoint V.S := by
    obtain ⟨x, hx⟩ := hs (genericPoint V.S)
    exact ((show f η ⤳ genericPoint V.S from hx ▸ (genericPoint_specializes x).map
      f.continuous).antisymm (genericPoint_specializes _)).eq
  have ha : ∃ a : V.S.presheaf.stalk (f η),
      algebraMap (V.S.presheaf.stalk (f η)) V.S.functionField a = t := by
    rw [he]
    refine ⟨t, ?_⟩
    change V.S.presheaf.stalkSpecializes (specializes_refl (genericPoint V.S)) t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, ha⟩ := ha
  intro h
  exact ⟨a, ha, (hφ _ _ ⟨a, ha, rfl⟩).symm.trans h⟩

lemma properCartierExists {f : W.S ⟶ V.S} (hs : Function.Surjective f)
    (hv : IsNormal V.S) {D : Divisor V} (hd : Cartier D) :
    ∃ G : Divisor W, Cartier G ∧ ProperRestriction f D G := by
  obtain ⟨φ, hφ, _⟩ := surjectiveFieldMap hs
  obtain ⟨G, _, hg, t, s, ht, hs, hG⟩ := Session1.restrictCartier_exists hv f hd
  obtain ⟨O, _, ht, _⟩ := ht
  obtain ⟨H, hh, _⟩ := principalExists (X := W) _ (div_ne_zero ((map_ne_zero φ).mpr ht) hs)
  have hc : Cartier H := fun _ => ⟨⊤, _, trivial, hh.1, fun P _ => hh.2 P⟩
  refine ⟨G + H, Session1.cartier_add hg hc,
    1, fun _ => 1, fun _ => D, fun _ => hd, by simp, fun F => ?_⟩
  obtain ⟨a, b, ha, hb, hb0, he⟩ := hG F
  have h0 : a ≠ 0 := by obtain ⟨_, _, h, _⟩ := ha; exact h
  have hbt : b = φ a / φ t := by rw [← (hφ _ _).mp hb, map_div₀]
  refine ⟨fun _ => a, fun _ => φ a, fun _ => ⟨ha, (hφ _ _).mpr rfl,
    (map_ne_zero φ).mpr h0⟩, ?_⟩
  have heq : s * b * (φ t / s) = φ a := by
    rw [hbt, mul_comm s, mul_assoc, mul_div_cancel₀ _ hs, div_mul_cancel₀ _ ((map_ne_zero φ).mpr ht)]
  rw [Finsupp.add_apply, he, hh.2, Fin.sum_univ_one, one_mul, ← Int.cast_add, ord, ord,
    ← Scheme.ord_mul (mul_ne_zero hs hb0) hh.1, heq]
  rfl

lemma properExists {f : W.S ⟶ V.S} (hs : Function.Surjective f)
    (hv : IsNormal V.S) {D : Divisor V} (hd : RCartier D) :
    ∃ G : Divisor W, RCartier G ∧ ProperRestriction f D G := by
  obtain ⟨n, c, A, ha, rfl⟩ := hd
  choose B hb hB using fun i => properCartierExists hs hv (ha i)
  exact ⟨_, ⟨n, c, B, hb, rfl⟩, properSum hB c Finset.univ⟩

end BCHM.NV
end
end
