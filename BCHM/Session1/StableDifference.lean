module

public import BCHM.Session1.PositiveGrid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Top differences on a semigroup whose elements dominate one another.
Moving the base far enough along any fixed ray gives the same answer. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Session1.Polar
variable {E : Type*} [AddCommGroup E] {n r : ℕ} {V : E → ℝ} {S : E → Prop}

def combine (A : Fin r → E) (p : Fin r → ℕ) : E := ∑ i, p i • A i

lemma combine_add (A : Fin r → E) (p q : Fin r → ℕ) :
    combine A (p+q) = combine A p + combine A q := by
  simp [combine,add_smul,Finset.sum_add_distrib]

lemma combine_single (A : Fin r → E) (i : Fin r) (m : ℕ) :
    combine A (Pi.single i m) = m • A i := by
  unfold combine
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

structure Grid (S : E → Prop) (V : E → ℝ) (n : ℕ) : Prop where
  add : ∀ a b, S a → S b → S (a+b)
  dominates : ∀ x y, S x → S y → ∀ᶠ m : ℕ in atTop, S (m • x - y)
  positive : ∀ {r : ℕ} [NeZero r] (A : Fin r → E), (∀ i, S (A i)) →
    Multi.Positive n (V ∘ combine A)

namespace Grid
variable (h : Grid S V n)
include h

lemma in_grid [NeZero r] (A : Fin r → E) (ha : ∀ i, S (A i)) (D : Fin n → Fin r → ℕ) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ p : Fin r → ℕ, (∀ i, 0 < p i) →
      diff V (combine A ∘ D) (combine A p) = z := by
  obtain ⟨M,hm,hp,he⟩ := h.positive A ha
  refine ⟨symSum M D,symSum_nonneg (S := fun _ => True) (fun B _ => hp B) (fun _ => trivial),?_⟩
  intro p hpos
  rw [← diff_comp V (combine A) (combine_add A)]
  refine (diff_congr (P := fun a => ∀ i, 0 < a i) he ?_ D hpos).trans ?_
  · exact fun x y h i => Nat.add_pos_left (h i) (y i)
  exact diff_diagonal (S := fun _ => True) (fun _ _ _ _ => trivial) hm
    (fun _ => trivial) trivial

lemma shift {x y : E} (hx : S x) (hy : S y) {D : Fin n → E} (hd : ∀ i, S (D i)) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ diff V D (m • x) ∧
      ∀ t : ℕ, diff V D (m • x + t • y) = diff V D (m • x) := by
  have hg : S (y + ∑ i, D i) := by
    suffices g : ∀ s : Finset (Fin n), S (y + ∑ i ∈ s, D i) from g _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hy
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_left_comm,add_comm (D i)]
      exact h.add _ _ ih (hd i)
  filter_upwards [h.dominates _ _ hx hg] with m hm
  let R := m • x - (y + ∑ i, D i)
  let A : Fin (n+2) → E := Fin.cons R (Fin.cons y D)
  have ha : ∀ i, S (A i) := by
    simpa only [A,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hm ⟨hy,hd⟩
  let B : Fin n → Fin (n+2) → ℕ := fun i => Pi.single i.succ.succ 1
  have he : combine A ∘ B = D := by
    funext i
    rw [Function.comp_apply,show B i = _ from rfl,combine_single]
    simp [A]
  obtain ⟨z,hz,hq⟩ := h.in_grid A ha B
  rw [he] at hq
  let p : Fin (n+2) → ℕ := fun _ => 1
  have hbase : combine A p = m • x := by
    simp only [combine,p,one_smul,A,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,R]
    abel
  have h0 := hq p (fun _ => Nat.one_pos)
  rw [hbase] at h0
  refine ⟨h0.symm ▸ hz,fun t => ?_⟩
  have ht := hq (p + Pi.single (0 : Fin (n+1)).succ t)
    (fun i => Nat.add_pos_left (show 0 < p i from Nat.one_pos) _)
  rw [combine_add,hbase,combine_single,← h0] at ht
  simpa only [A,Fin.cons_succ,Fin.cons_zero] using ht

lemma same {x y : E} (hx : S x) (hy : S y) {D : Fin n → E} (hd : ∀ i, S (D i)) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ᶠ m : ℕ in atTop, diff V D (m • x) = c) ∧
      ∀ᶠ m : ℕ in atTop, diff V D (m • y) = c := by
  obtain ⟨a,ha,ha'⟩ := (h.shift hx hy hd).exists
  have hb : ∀ᶠ b : ℕ in atTop, diff V D (b • y) = diff V D (a • x) := by
    filter_upwards [h.shift hy hx hd] with b h'
    rw [← h'.2 a,add_comm,ha']
  refine ⟨_,ha,?_,hb⟩
  obtain ⟨b,hb,hb'⟩ := (hb.and (h.shift hy hx hd)).exists
  filter_upwards [h.shift hx hy hd] with m hm
  rw [← hm.2 b,add_comm,hb'.2,hb]

omit h in
def mixed (V : E → ℝ) (x : E) (D : Fin n → E) :=
  limUnder atTop (fun m : ℕ => diff V D (m • x))

lemma stable {x y : E} (hx : S x) (hy : S y) {D : Fin n → E} (hd : ∀ i, S (D i)) :
    ∀ᶠ m : ℕ in atTop, diff V D (m • y) = mixed V x D := by
  obtain ⟨c,_,h1,h2⟩ := h.same hx hy hd
  have hl : Tendsto (fun m : ℕ => diff V D (m • x)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (h1.mono fun _ he => he.symm)
  unfold mixed
  rwa [hl.limUnder_eq]

lemma nonneg {x : E} (hx : S x) {D : Fin n → E} (hd : ∀ i, S (D i)) :
    0 ≤ mixed V x D := by
  obtain ⟨m,hm,he⟩ := ((h.shift hx hx hd).and (h.stable hx hx hd)).exists
  exact he ▸ hm.1

omit h in
lemma symmetric (V : E → ℝ) (x : E) (D : Fin n → E) (e : Equiv.Perm (Fin n)) :
    mixed V x (D ∘ e) = mixed V x D := by simp only [mixed,diff_perm]

lemma additive {x : E} (hx : S x) : Separate S (mixed V x : (Fin n → E) → ℝ) := by
  cases n with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ n =>
    intro D hd i a b ha hb
    have ok (y : E) (hy : S y) : ∀ j, S (Function.update D i y j) := by
      intro j
      by_cases h : j = i
      · subst j; simpa
      rw [Function.update_of_ne h]
      exact hd _
    obtain ⟨m,h1,h2,h3,h4⟩ := ((h.stable hx hx (ok _ (h.add _ _ ha hb))).and
      ((h.stable hx hx (ok _ ha)).and ((h.stable hx hx (ok _ hb)).and
        (h.shift hx ha (ok _ hb))))).exists
    rw [← h1,← h2,← h3,diff_split]
    simpa using congrArg (diff V (Function.update D i a) (m • x) + ·) (h4.2 1)

lemma diagonal {x y : E} (hx : S x) (hy : S y) :
    mixed V x (fun _ : Fin n => y) = n.factorial * V y := by
  let A : Fin 1 → E := fun _ => y
  let d : Fin 1 → ℕ := fun _ => 1
  let D : Fin n → Fin 1 → ℕ := fun _ => d
  have hd : combine A d = y := by simp [combine,A,d]
  obtain ⟨z,_,hz⟩ := h.in_grid A (fun _ => hy) D
  have he : combine A ∘ D = fun _ : Fin n => y := funext fun _ => hd
  obtain ⟨m,hm,hm'⟩ := ((h.stable hx hy (D := fun _ => y) (fun _ => hy)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have hv := hz (fun _ => m) (fun _ => hm')
  rw [he,show combine A (fun _ => m) = m • y by simp [combine,A],hm] at hv
  rw [hv,← hz d (fun _ => Nat.one_pos),← diff_comp V (combine A) (combine_add A)]
  obtain ⟨M,hM,_,hq⟩ := h.positive A (fun _ => hy)
  have hq' := hq d (fun _ => Nat.one_pos)
  rw [Function.comp_apply,hd] at hq'
  refine (diff_congr (P := fun a => ∀ i, 0 < a i) hq ?_ D
    (show ∀ i, 0 < d i from fun _ => Nat.one_pos)).trans ?_
  · exact fun x y h i => Nat.add_pos_left (h i) (y i)
  rw [diff_diagonal (S := fun _ => True) (fun _ _ _ _ => trivial) hM
    (fun _ => trivial) trivial]
  exact symSum_eq fun _ => hq'.symm

end Grid
end BCHM.Session1.Polar
end
