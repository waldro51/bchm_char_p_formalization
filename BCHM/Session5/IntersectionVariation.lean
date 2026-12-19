module

public import BCHM.Session5.DesMixed
import Mathlib.Tactic.Ring

/-! Elementary variation of the polarized intersection form on a finite
span of real Cartier divisors. No regularity of the variety is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private lemma expand (I : IntersectionForm X n) {J : Divisor X} (hj : RCartier J)
    (S : Finset (Fin n)) (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = ∑ i ∈ S, I.value (Function.update A i J) ∧
      ∀ t : ℝ, I.value (fun i => if i ∈ S then A i + t • J else A i) =
        I.value A + t * g t := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,h₀,h⟩ := ih A ha
    obtain ⟨u,hu,h₁,h'⟩ := ih (Function.update A i J) (by
      intro j
      by_cases he : j = i
      · simpa [he] using hj
      simpa [Function.update_of_ne he] using ha j)
    refine ⟨fun t => I.value (Function.update A i J) + t*u t + g t,
      (continuous_const.add (continuous_id.mul hu)).add hg,by simp [h₀,hi],fun t => ?_⟩
    let B := fun j => if j ∈ S then A j + t • J else A j
    have hb : ∀ j, RCartier (B j) := by
      intro j
      unfold B
      split
      · exact realAdd (ha j) (realSmul hj t)
      exact ha j
    have hin : Function.update B i (A i + t • J) =
        fun j => if j ∈ insert i S then A j + t • J else A j := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [B,hj]
    have hbase : Function.update B i (A i) = B := by
      funext j
      by_cases hj : j = i
      · simp [hj,hi,B]
      · rw [Function.update_of_ne hj]
    have hright : Function.update B i J =
        fun j => if j ∈ S then Function.update A i J j + t • J else Function.update A i J j := by
      funext j
      by_cases hj : j = i
      · simp [hj,hi]
      · simp [Function.update_of_ne hj,B]
    rw [← hin,I.linear B i _ _ t hb (ha i) hj,hbase,hright,h',show I.value B = _ from h t]
    ring

lemma expandTop (I : IntersectionForm X (n+1)) {D A : Divisor X}
    (hd : RCartier D) (ha : RCartier A) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = (n+1 : ℕ) * q I D A ∧
      ∀ t : ℝ, I.value (fun _ => A+t • D) = I.value (fun _ => A) + t * g t := by
  obtain ⟨g,hg,h₀,h⟩ := expand I hd Finset.univ (fun _ => A) (fun _ => ha)
  have hall (i : Fin (n+1)) : I.value (Function.update (fun _ => A) i D) = q I D A := by
    refine Eq.trans ?_ (I.symmetric _ (Equiv.swap i 0))
    apply congrArg
    funext j
    have hcons (a : Fin (n+1)) : (Fin.cons D (fun _ => A) : Fin (n+1) → Divisor X) a = if a = 0 then D else A :=
      Fin.cases (by simp) (fun _ => by simp) a
    by_cases hj : j = i
    · simp [hj,hcons]
    have he : Equiv.swap i 0 j ≠ 0 := by
      simpa using (Equiv.swap i 0).injective.ne hj
    simp [hcons,Function.update_of_ne hj,he]
  refine ⟨g,hg,?_,fun t => by simpa using h t⟩
  simp only [h₀,hall,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma expandQ (I : IntersectionForm X (n+2)) {D A E : Divisor X}
    (hd : RCartier D) (ha : RCartier A) (he : RCartier E) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = (n+1 : ℕ) * I.pair A D E ∧
      ∀ t : ℝ, q I D (A+t • E) = q I D A + t * g t := by
  let B : Fin (n+2) → Divisor X := Fin.cons D (fun _ => A)
  let S := (Finset.univ : Finset (Fin (n+2))).erase 0
  have hs : S.card = n+1 := by simp [S,Finset.card_erase_of_mem]
  have hb : ∀ i, RCartier (B i) := by simp [B,Fin.forall_fin_succ,hd,ha]
  obtain ⟨g,hg,h₀,h⟩ := expand I he S B hb
  have hall (i : Fin (n+2)) (hi : i ∈ S) :
      I.value (Function.update B i E) = I.pair A D E := by
    have hi' := (Finset.mem_erase.mp hi).1
    unfold IntersectionForm.pair
    refine Eq.trans ?_ (I.symmetric _ (Equiv.swap i 1))
    apply congrArg
    funext j
    let T : Fin (n+2) → Divisor X := Fin.cons D (Fin.cons E (fun _ => A))
    have hcons (a : Fin (n+2)) : T a = if a = 0 then D else if a = 1 then E else A := by
      refine Fin.cases ?_ (fun b => ?_) a
      · simp [T]
      refine Fin.cases ?_ (fun c => ?_) b
      · simp [T]
      have h1 : c.succ.succ ≠ 1 := fun e => Fin.succ_ne_zero c (Fin.succ_inj.mp e)
      simp [T,h1]
    have hB (a : Fin (n+2)) : B a = if a = 0 then D else A :=
      Fin.cases (by simp [B]) (fun _ => by simp [B]) a
    change Function.update B i E j = T (Equiv.swap i 1 j)
    by_cases hj : j = i
    · simp [hj,hcons]
    have hj' : Equiv.swap i 1 j ≠ 1 := by simpa using (Equiv.swap i 1).injective.ne hj
    have h0 : Equiv.swap i 1 0 = 0 := Equiv.swap_apply_of_ne_of_ne hi'.symm zero_ne_one
    have hj0 : Equiv.swap i 1 j = 0 ↔ j = 0 := by
      exact (congrArg (Equiv.swap i 1 j = ·) h0).symm.to_iff.trans (Equiv.swap i 1).injective.eq_iff
    simp only [Function.update_of_ne hj,hB,hcons,hj',ite_false,hj0]
  refine ⟨g,hg,?_,fun t => ?_⟩
  · rw [h₀,Finset.sum_congr rfl hall,Finset.sum_const,hs,nsmul_eq_mul]
  have heq : (fun i => if i ∈ S then B i+t • E else B i) =
      Fin.cons D (fun _ => A+t • E) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [S,B]
  rw [q,← heq,h]
  rfl

variable {A B E : Divisor X}

lemma qContinuous (I : IntersectionForm X (n+2)) (ha : RCartier A)
    (hb : RCartier B) (he : RCartier E) : Continuous fun t : ℝ => q I E (A+t • B) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g,hg,_,hg'⟩ := expandQ I he (realAdd ha (realSmul hb x)) hb
  have hh : (fun t : ℝ => q I E (A+t • B)) =
      fun t : ℝ => q I E (A+x • B) + (t-x) * g (t-x) := by
    funext t
    rw [← hg',add_assoc,← add_smul,add_sub_cancel]
  rw [hh]
  have hc : Continuous (fun t : ℝ => t-x) := continuous_id.sub continuous_const
  exact (continuous_const.add (hc.mul (hg.comp hc))).continuousAt

end BCHM.NV.Increment
end
