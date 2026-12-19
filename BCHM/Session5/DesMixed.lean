module

public import BCHM.Intersection
import Mathlib.Tactic.Ring

/-! Homogeneity and monotonicity for nef mixed intersections. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private lemma scaling (I : IntersectionForm X n) (A : Fin n → Divisor X)
    (ha : ∀ i, RCartier (A i)) (S : Finset (Fin n)) (t : ℝ) :
    I.value (fun i => if i ∈ S then t • A i else A i) = t^S.card * I.value A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let B := fun j => if j ∈ S then t • A j else A j
    have hb : ∀ j, RCartier (B j) := by
      intro j
      unfold B
      split
      · exact realSmul (ha j) t
      exact ha j
    have h0 := realCartier (X := X) (show Cartier (0 : Divisor X) from
      fun _ => ⟨⊤,1,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩)
    have hz : I.value (Function.update B i 0) = 0 := by
      simpa using (I.linear B i 0 0 1 hb h0 h0).symm
    have hbase : Function.update B i (A i) = B := by
      funext j
      by_cases hj : j = i
      · simp [hj,hi,B]
      · rw [Function.update_of_ne hj]
    have hin : Function.update B i (0 + t • A i) =
        fun j => if j ∈ insert i S then t • A j else A j := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [B,hj]
    rw [← hin,I.linear B i 0 _ t hb h0 (ha i),hz,hbase,
      show I.value B = _ from ih,Finset.card_insert_of_notMem hi,pow_succ']
    ring

def q (I : IntersectionForm X (n+1)) (D A : Divisor X) :=
  I.value (Fin.cons D (fun _ => A))

lemma qLinear (I : IntersectionForm X (n+1)) {D E A : Divisor X}
    (hd : RCartier D) (he : RCartier E) (ha : RCartier A) (t : ℝ) :
    q I (D+t • E) A = q I D A + t * q I E A := by
  let B : Fin (n+1) → Divisor X := Fin.cons D (fun _ => A)
  have hb : ∀ i, RCartier (B i) := by simp [B,Fin.forall_fin_succ,hd,ha]
  simpa only [q,B,Fin.update_cons_zero] using I.linear B 0 D E t hb hd he

lemma scaleTop (I : IntersectionForm X n) {A : Divisor X} (ha : RCartier A) (t : ℝ) :
    I.value (fun _ => t • A) = t^n * I.value (fun _ => A) := by
  simpa using scaling I (fun _ => A) (fun _ => ha) Finset.univ t

private lemma scaleTail (I : IntersectionForm X (n+1)) {D A : Divisor X}
    (hd : RCartier D) (ha : RCartier A) (t : ℝ) :
    q I D (t • A) = t^n * q I D A := by
  let B : Fin (n+1) → Divisor X := Fin.cons D (fun _ => A)
  have hb : ∀ i, RCartier (B i) := by simp [B,Fin.forall_fin_succ,hd,ha]
  let S := (Finset.univ : Finset (Fin (n+1))).erase 0
  have hs : S.card = n := by simp [S,Finset.card_erase_of_mem]
  have h := scaling I B hb S t
  have he : (fun i => if i ∈ S then t • B i else B i) = Fin.cons D (fun _ => t • A) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [S,B]
  rw [hs,he] at h
  exact h

lemma qScale (I : IntersectionForm X (n+1)) {D A : Divisor X}
    (hd : RCartier D) (ha : RCartier A) (t : ℝ) :
    q I D (t • A) = t^n * q I D A := scaleTail I hd ha t

variable {A B D E : Divisor X}

lemma absReal (ha : AbsAmple A) : RCartier A := by
  obtain ⟨_,_,_,_,h⟩ := ha
  exact ampleReal h

variable [IsAlgClosed k]

lemma absNef (hx : IsNormal X.S) (ha : AbsAmple A) : AbsNef A := by
  have hc := absReal ha
  obtain ⟨T,f,hi,hf,h⟩ := ha
  have : Subsingleton T.S := T.toSpec.homeomorph.injective.subsingleton
  refine ⟨hc,fun C => ?_⟩
  have hv : C.Vertical f := fun _ _ => Subsingleton.elim _ _
  have h' : 0 ≤ C.cls A := by
    by_cases hz : C.cls = 0
    · simp [hz]
    exact ((ampleConeCriterion f hf hx A hc).mp h _ (curve_mem hv) hz).le
  simpa [Curve.cls,hc] using h'

lemma monoNef (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (ha : AbsNef A) (hb : AbsNef B)
    (hc : AbsNef (A+B)) (he : AbsNef E) : q I E A ≤ q I E (A+B) := by
  let V : Fin (n+1) → Divisor X := Fin.cons E (fun _ => A)
  let F (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ s then A+B else V i
  have hV (i) : AbsNef (V i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [V,he,ha]
  have hF (s i) : AbsNef (F s i) := by
    unfold F
    split
    · exact hc
    exact hV i
  have aux (s : Finset (Fin (n+1))) (hs : 0 ∉ s) : q I E A ≤ I.value (F s) := by
    induction s using Finset.induction_on with
    | empty => simp [F,V,q]
    | @insert i s hi ih =>
      obtain ⟨hi₀,hs₀⟩ : (0 : Fin (n+1)) ≠ i ∧ 0 ∉ s := by simpa using hs
      have hbase : Function.update (F s) i A = F s := by
        funext j
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          obtain ⟨u,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hi₀)
          simp [F,V,hi]
        rw [Function.update_of_ne hj]
      have hstep : Function.update (F s) i (A+B) = F (insert i s) := by
        funext j
        by_cases hj : j = i
        · simp [F,hj]
        simp [F,hj]
      have h := I.linear (F s) i A B 1 (fun j => (hF s j).1) ha.1 hb.1
      rw [one_smul,one_mul,hstep,hbase] at h
      rw [h]
      apply (ih hs₀).trans
      apply le_add_of_nonneg_right
      apply mixedNef hx hp I
      intro j
      by_cases hj : j = i
      · simpa [hj] using hb
      rw [Function.update_of_ne hj]
      exact hF s j
  let S := (Finset.univ : Finset (Fin (n+1))).erase 0
  have he' : F S = Fin.cons E (fun _ => A+B) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [S,F,V]
  have h := aux S (Finset.notMem_erase _ _)
  rw [he'] at h
  exact h

end BCHM.NV.Increment
end
