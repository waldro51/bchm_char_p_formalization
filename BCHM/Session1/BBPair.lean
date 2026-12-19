module

public import BCHM.Intersection
import Mathlib.Tactic.Linarith

/-! Elementary operations on the surface intersection pairing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Session1

variable {k : Type u} [Field k] {X : Variety k} {D L M A : Divisor X}

private theorem restrictSelf (hd : RCartier D) : Restricts (𝟙 X.S) D D := by
  obtain ⟨r, c, B, hb, he⟩ := hd
  refine ⟨r, c, B, B, fun i => ?_, he, he⟩
  obtain ⟨V, a, hv, ha, hq⟩ := hb i (genericPoint X.S)
  refine ⟨hb i, hb i, a, a, ⟨V, hv, ha, hq⟩, ha, fun Q => ?_⟩
  obtain ⟨U, b, hu, hb', hP⟩ := hb i Q.val
  refine ⟨b, b/a, ⟨U, hu, hb', hP⟩, ?_, div_ne_zero hb' ha, ?_⟩
  · refine ⟨b/a, ?_, ?_⟩
    · change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) (b / a) = b / a
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    · rw [Scheme.Hom.stalkMap_id]
      rfl
  · rw [mul_div_cancel₀ _ ha]
    exact hP Q hu

theorem surfZero (I : IntersectionForm X 2) (hd : RCartier D) (ha : RCartier A) :
    I.pair D 0 A = 0 := by
  have h := I.pair_linear hd realZero realZero ha 1
  simpa using h.symm

theorem surfAdd (I : IntersectionForm X 2) (hd : RCartier D)
    (hl : RCartier L) (hm : RCartier M) (ha : RCartier A) :
    I.pair D (L+M) A = I.pair D L A + I.pair D M A := by
  simpa using I.pair_linear hd hl hm ha 1

theorem surfSub (I : IntersectionForm X 2) (hd : RCartier D)
    (hl : RCartier L) (hm : RCartier M) (ha : RCartier A) :
    I.pair D (L-M) A = I.pair D L A - I.pair D M A := by
  simpa [sub_eq_add_neg] using I.pair_linear hd hl hm ha (-1)

theorem surfNat (I : IntersectionForm X 2) (hd : RCartier D)
    (hl : RCartier L) (ha : RCartier A) (b : ℕ) :
    I.pair D (b • L) A = (b : ℝ) * I.pair D L A := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simpa [surfZero I hd ha] using I.pair_linear hd realZero hl ha b

theorem surfSum (I : IntersectionForm X 2) (hd : RCartier D)
    {ι : Type*} (s : Finset ι) (F : ι → Divisor X) (hf : ∀ i, RCartier (F i)) (ha : RCartier A) :
    I.pair D (∑ i ∈ s, F i) A = ∑ i ∈ s, I.pair D (F i) A := by
  induction s using Finset.induction_on with
  | empty => simp [surfZero I hd ha]
  | @insert a s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, surfAdd I hd (hf a) (realSum s F hf) ha, ih]

/-- The projection formula for the identity morphism shows invariance under
changing the frame by a principal divisor. -/
theorem surfLinEq [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (hd : RCartier D) (hl : RCartier L)
    (hm : RCartier M) (ha : RCartier A) (he : LinEq L M) :
    I.pair D L A = I.pair D M A := by
  obtain ⟨a, ha0, hp'⟩ := he
  have hc : Cartier (L-M) := fun _ => ⟨⊤, a, trivial, ha0, fun P _ => hp' P⟩
  have hz : RestrictsCartier (𝟙 X.S) (L-M) 0 := by
    have h0 : Cartier (0 : Divisor X) := fun _ =>
      ⟨⊤, 1, trivial, one_ne_zero, fun _ _ => by simp [ord]⟩
    have hq (x : X.S) : LocalEquation (L-M) x a := ⟨⊤, trivial, ha0, fun P _ => hp' P⟩
    exact ⟨hc, h0, a, 1, hq _, one_ne_zero, fun P =>
      ⟨a, 1, hq _, ⟨1, by rw [map_one, div_self ha0], map_one ((𝟙 X.S : X.S ⟶ X.S).stalkMap _).hom⟩,
        one_ne_zero, by simp [ord]⟩⟩
  let B : Divisor X → Fin 2 → Divisor X := fun L => Fin.cons L (Fin.cons A (fun _ => D))
  have hr (i : Fin 2) : Restricts (𝟙 X.S) (B (L-M) i) (B 0 i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [B, Fin.cons_zero]
      exact ⟨1, fun _ => 1, fun _ => L-M, fun _ => 0, fun _ => hz, by simp, by simp⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      simpa [B, hj] using restrictSelf ha
  have hf := finiteTopDegree hx hp I I hx hp (𝟙 X.S) (by infer_instance)
    (Category.id_comp _) (RingHom.id X.F) (by simp) (B (L-M)) (B 0) hr
  change I.pair D 0 A = (Module.finrank X.F X.F : ℝ) * I.pair D (L-M) A at hf
  rw [surfZero I hd ha, Module.finrank_self, Nat.cast_one, one_mul, surfSub I hd hl hm ha] at hf
  exact sub_eq_zero.mp hf.symm

end BCHM.BB
