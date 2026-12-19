module

public import BCHM.Session1.IntersectionData
public import BCHM.Numerical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing from positive integral directions to all nef classes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {n : ℕ}

theorem ample_at_point (π : X.S ⟶ U.S) (hu : IsIso U.toSpec) {D : Divisor X}
    (h : AbsAmple D) : Ample π D := by
  obtain ⟨T,f,hi,hf,r,c,A,ha,he⟩ := h
  have := IsAffine.of_isIso T.toSpec
  have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
  refine ⟨r,c,A,fun i => ⟨(ha i).1,(ha i).2.1,?_⟩,he⟩
  intro V x hx
  obtain ⟨m,t,W,hm,ht,hxw,hw,hh⟩ := (ha i).2.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
  have hv (y : X.S) : π y ∈ V.val := by rwa [Subsingleton.elim (π y) (π x)]
  exact ⟨m,t,W,hm,ht.imp_right (fun ht P _ => ht P trivial),hxw,hw,
    fun y => (hh y).trans ⟨fun h => ⟨hv y,h.2⟩,fun h => ⟨trivial,h.2⟩⟩⟩

lemma nonnegative_on_ample (g : Divisor X → ℝ)
    (hl : ∀ D H t, RCartier D → RCartier H → g (D+t • H) = g D + t * g H)
    (h : ∀ D, IntegralAmple π D → 0 ≤ g D) (B : Divisor X) (hb : Ample π B) :
    0 ≤ g B := by
  obtain ⟨r,c,A,ha,rfl⟩ := hb
  have h0 : g 0 = 0 := by
    have he := hl 0 0 1 realZero realZero
    simp at he
    exact he
  have hg (i) := realCartier (ha i).2.1
  suffices h' : ∀ s : Finset (Fin (r+1)), 0 ≤ g (∑ i ∈ s, c i • A i) from h' _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,hl _ _ _ (realSum _ _ (fun i => realSmul (hg i) (c i))) (hg i)]
    exact add_nonneg ih (mul_nonneg (ha i).1.le (h _ ⟨(ha i).2.1,ampleOfCartier (ha i).2⟩))

lemma nonnegative_on_nef [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (g : Divisor X → ℝ) (hl : ∀ D H t, RCartier D → RCartier H → g (D+t • H) = g D + t * g H)
    (h : ∀ D, IntegralAmple π D → 0 ≤ g D) (B : Divisor X) (hb : AbsNef B) :
    0 ≤ g B := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hx hπ
  have hn := (nefCurveCriterion π hπ hx B hb.1).mpr (fun C _ => hb.2 C)
  have hg := h A ⟨ha.1,ampleOfCartier ha⟩
  by_contra! hn'
  let t := -g B / (g A + 1)
  have ht : 0 < t := div_pos (neg_pos.mpr hn') (by positivity)
  have hle := nonnegative_on_ample g hl h _ (hn.2 A (ampleOfCartier ha) t ht)
  rw [hl B A t hb.1 (realCartier ha.1)] at hle
  have he : t * (g A + 1) = -g B := div_mul_cancel₀ _ (by positivity)
  linarith

theorem nonnegative_on_tuples [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (f : (Fin n → Divisor X) → ℝ)
    (hl : ∀ (A : Fin n → Divisor X) (i : Fin n) (D G : Divisor X) (c : ℝ),
      (∀ j, RCartier (A j)) → RCartier D → RCartier G →
      f (Function.update A i (D+c • G)) =
        f (Function.update A i D) + c * f (Function.update A i G))
    (h : ∀ D, (∀ j, IntegralAmple π (D j)) → 0 ≤ f D)
    (D : Fin n → Divisor X) (hd : ∀ i, AbsNef (D i)) : 0 ≤ f D := by
  have aux (T : Finset (Fin n)) (A : Fin n → Divisor X)
      (ha : ∀ i ∈ T, AbsNef (A i)) (hb : ∀ i, i ∉ T → IntegralAmple π (A i)) :
      0 ≤ f A := by
    induction T using Finset.induction_on generalizing A with
    | empty => exact h _ (fun i => hb i (by simp))
    | @insert i T hi ih =>
      have hr (j : Fin n) : RCartier (A j) := by
        by_cases hj : j ∈ insert i T
        · exact (ha j hj).1
        exact realCartier (hb j hj).1
      let g := fun B => f (Function.update A i B)
      have hg (B) (hB : IntegralAmple π B) : 0 ≤ g B := by
        apply ih
        · intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
          exact ha j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases e : j = i
          · subst j; simpa
          rw [Function.update_of_ne e]
          exact hb _ (by simp [e,hj])
      simpa only [g,Function.update_eq_self] using nonnegative_on_nef hx hπ g
        (fun D G c => hl A i D G c hr) hg _ (ha i (Finset.mem_insert_self ..))
  exact aux Finset.univ D (fun i _ => hd i) (by simp)

end BCHM.Session1
end
