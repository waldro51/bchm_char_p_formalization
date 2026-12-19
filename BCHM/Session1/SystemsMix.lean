module

public import BCHM.Session1.SystemsMarked
import BCHM.Session1.SystemsPlace
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convex combinations of initial segments, with a prescribed threshold
gap for each combined row. The weights are independent of the final length. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
open Session1
variable {k : Type u} [Field k] {X : Variety k} {K B C : Divisor X}
    {m : ℕ} {ls : ℕ → ℚ} {R : Fin m → Divisor X}

private theorem mixLC [IsAlgClosed k] (hB : LC K B) (hC : LC K C)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : LC K (s • B + (1-s) • C) := by
  have hx := hB.2.1.1
  have hn := sub_nonneg.mpr hs'
  refine ⟨add_nonneg (smul_nonneg hs hB.1) (smul_nonneg hn hC.1),⟨hx,hB.2.1.2.1,?_⟩,?_⟩
  · have h := realAdd (realSmul hB.2.1.2.2 s) (realSmul hC.2.1.2.2 (1-s))
    rwa [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,one_smul] at h
  intro W hw a E
  obtain ⟨d,⟨L,hL,hp,he⟩,hd⟩ := hB.2.2 W hw a E
  obtain ⟨g,⟨M,hM,hq,hf⟩,hg⟩ := hC.2.2 W hw a E
  obtain rfl := (canonicalLift a hx hw K hB.2.1.2.1).unique ⟨hL,hp⟩ ⟨hM,hq⟩
  refine ⟨_,⟨L,hL,hp,?_⟩,add_nonneg (mul_nonneg hs hd) (mul_nonneg hn hg)⟩
  have h := coeffAdd (coeffSmul he s) (coeffSmul hf (1-s))
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,one_smul,
    show s*(1+L E-d)+(1-s)*(1+L E-g) = 1+L E-(s*d+(1-s)*g) by ring] at h

abbrev GapFunction := ℕ → (ℕ → ℚ) → ℚ
variable (g : GapFunction) (e : ℕ → ℕ → ℚ)

def state : ℕ → (ℕ → ℚ) × ℚ
  | 0 => (e 0,g 0 (e 0))
  | i+1 =>
    let a := state i
    let b (j : ℕ) := (a.2/2)*e (i+1) j + (1-a.2/2)*(if j ≤ i then a.1 j else 0)
    (b,min (a.2/2) (g (i+1) b))

def blend (i : ℕ) : ℕ → ℚ := (state g e i).1

private def budget (i : ℕ) : ℚ := (state g e i).2

private theorem budget_le (i : ℕ) : budget g e i ≤ g i (blend g e i) := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_right _ _

private theorem budget_half (i : ℕ) : budget g e (i+1) ≤ budget g e i / 2 :=
  min_le_left _ _

private theorem blend_succ (i j : ℕ) :
    blend g e (i+1) j = budget g e i/2 * e (i+1) j +
      (1-budget g e i/2)*(if j ≤ i then blend g e i j else 0) := rfl

variable {g e}
variable (hg : ∀ i a, 0 < g i a ∧ g i a < 1)

include hg in
private theorem budget_pos (e : ℕ → ℕ → ℚ) (i : ℕ) :
    0 < budget g e i ∧ budget g e i < 1 := by
  refine ⟨?_,(budget_le g e i).trans_lt (hg _ _).2⟩
  induction i with
  | zero => exact (hg _ _).1
  | succ i ih => exact lt_min (half_pos ih) (hg _ _).1


include hg in
theorem triangularBlend (ht : Triangular ls e) : Triangular ls (blend g e) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · induction i with
    | zero => exact ht.1 _ _
    | succ i ih =>
      obtain ⟨hp,hl⟩ := budget_pos hg e i
      rw [blend_succ]
      exact add_nonneg (mul_nonneg (half_pos hp).le (ht.1 _ _))
        (mul_nonneg (by linarith) (ite_nonneg ih le_rfl))
  · cases i with
    | zero => exact ht.2.1 _
    | succ i =>
      rw [blend_succ,if_neg (Nat.not_succ_le_self i),mul_zero,add_zero]
      exact mul_pos (half_pos (budget_pos hg _ _).1) (ht.2.1 _)
  induction i with
  | zero => exact ht.2.2 0
  | succ i ih =>
    have he : ∑ j ∈ Finset.range (i+1+1),
        (if j ≤ i then blend g e i j else 0)*ls j = 1 := by
      rw [Finset.sum_range_succ,if_neg (Nat.not_succ_le_self i),zero_mul,add_zero]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) ih
      rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    simp only [blend_succ g e i,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
      ht.2.2 (i+1),he,mul_one,add_sub_cancel]

private theorem mix_step (g : GapFunction) (e : ℕ → ℕ → ℚ) (R : Fin m → Divisor X)
    (B : Divisor X) {i : ℕ} (hi : i+1 < m) :
    B + row (blend g e) ⟨i+1,hi⟩ R =
      ((budget g e i : ℝ)/2) • (B + row e ⟨i+1,hi⟩ R) +
      (1-(budget g e i : ℝ)/2) • (B + row (blend g e) ⟨i,by omega⟩ R) := by
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,add_sub_cancel,one_smul]
  simp only [row_eq,Finset.smul_sum,← Finset.sum_add_distrib]
  refine congrArg (B+·) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : j.val ≤ i
  · have h : j.val ≤ i+1 := hj.trans (Nat.le_succ _)
    simp only [coeffs,Fin.le_def,h,hj,if_true,blend_succ,Rat.cast_add,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,add_smul,smul_smul]
  by_cases hj' : j.val ≤ i+1
  · simp [coeffs,Fin.le_def,hj',hj,blend_succ,smul_smul]
  simp [coeffs,Fin.le_def,hj',hj]

include hg in
theorem blendLC [IsAlgClosed k] (h : ∀ i, LC K (B+row e i R)) :
    ∀ i, LC K (B+row (blend g e) i R) := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => exact h ⟨0,hi⟩
  | succ i ih =>
    rw [mix_step]
    have hp : 0 < (budget g e i : ℝ) := by exact_mod_cast (budget_pos hg e i).1
    have hl : (budget g e i : ℝ) < 1 := by exact_mod_cast (budget_pos hg e i).2
    exact mixLC (h _) (ih (by omega)) (by positivity) (by linarith)


include hg in
private theorem budget_mono (e : ℕ → ℕ → ℚ) : Antitone (budget g e) :=
  antitone_nat_of_succ_le (fun i => (budget_half g e i).trans
    (half_le_self (budget_pos hg e i).1.le))

include hg in
/-- A later combined row dominates any earlier one up to its own threshold gap. -/
theorem blendLe (ht : Triangular ls e) (hB : 0 ≤ B) (hR : ∀ j, 0 ≤ R j)
    {i j : Fin m} (hij : i ≤ j) :
    (1-(g i.val (blend g e i.val) : ℝ)) • (B + row (blend g e) i R) ≤
      B + row (blend g e) j R := by
  let t : ℝ := 1 - g i.val (blend g e i.val)
  have hn (j) : 0 ≤ B + row (blend g e) j R :=
    add_nonneg hB (rowNonneg (triangularBlend hg ht) hR j)
  suffices h : (t+(budget g e j.val : ℝ)) • (B + row (blend g e) i R) ≤
      B + row (blend g e) j R by
    exact le_trans (smul_le_smul_of_nonneg_right
      (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (budget_pos hg e j.val).1.le)) (hn i)) h
  obtain ⟨n,hn'⟩ := j
  change i.val ≤ n at hij
  change (t+(budget g e n : ℝ)) • (B + row (blend g e) i R) ≤
    B + row (blend g e) ⟨n,hn'⟩ R
  induction n, hij using Nat.le_induction with
  | base =>
    have hle : (budget g e i.val : ℝ) ≤ g i.val (blend g e i.val) :=
      Rat.cast_le.mpr (budget_le ..)
    exact smul_le_of_le_one_left (hn i) (by unfold t;linarith)
  | succ n h ih =>
    have hle : (budget g e n : ℝ) ≤ g i.val (blend g e i.val) :=
      Rat.cast_le.mpr ((budget_mono hg e h).trans (budget_le ..))
    have hpos : 0 < (budget g e n : ℝ) := Rat.cast_pos.mpr (budget_pos hg _ _).1
    have hlt : (budget g e n : ℝ) < 1 := by exact_mod_cast (budget_pos hg e n).2
    have hhalf : (budget g e (n+1) : ℝ) ≤ (budget g e n : ℝ)/2 := by
      exact_mod_cast budget_half g e n
    have hmul : t+(budget g e (n+1) : ℝ) ≤ (1-(budget g e n : ℝ)/2)*(t+budget g e n) := by
      have hh : t+(budget g e n : ℝ) ≤ 1 := by unfold t;linarith
      nlinarith
    rw [mix_step]
    refine le_add_of_nonneg_of_le
      (smul_nonneg (by positivity) (add_nonneg hB (rowNonneg ht hR _))) ?_
    refine (smul_le_smul_of_nonneg_right hmul (hn i)).trans ?_
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left (ih (by omega)) (by linarith)




theorem bareWitness [IsAlgClosed k] {U : Variety k} {π : X.S ⟶ U.S}
    (h : FanoType π) (hq : QFactorial X) (hk : IsCanonical K) : KltPair K 0 := by
  obtain ⟨L,D,hd,_⟩ := h
  have hx := hd.1.1
  obtain ⟨t,ht⟩ := canonicalFrames hx K L hk hd.1.2.1
  refine ⟨⟨hx,hk,realCartierOfFactorial hq _⟩,le_rfl,fun W hw a => ?_⟩
  obtain ⟨M,hM,hp,hlt⟩ := hd.2.2 W hw a
  obtain ⟨F,hF,_⟩ := principalExists (a.pull t) ((map_ne_zero_iff _ a.pull.injective).mpr ht.1)
  refine ⟨M+F,hM.changeFrame hF,?_,fun E => ?_⟩
  · intro P E he
    rw [Finsupp.add_apply,hp P E he,hF.2,a.ord_pull hx hw E P he,← ht.2 P,
      Finsupp.sub_apply,add_sub_cancel]
  obtain ⟨d,hd',hpos⟩ := hlt E
  obtain ⟨r,hr,_⟩ := pullbackCoeffUnique hx hw a E D (realCartierOfFactorial hq _)
  have hnn := coeffNonneg hx hw (realCartierOfFactorial hq _) hd.2.1 hr
  have he := coeffAdd (coeffLinear hd' hr (-1)) (coeffPrincipal ht)
  rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_right,add_sub_cancel] at he
  rw [add_zero]
  refine ⟨_,he,?_⟩
  rw [Finsupp.add_apply,hF.2]
  linarith

def rowFamily (i : ℕ) (a : ℕ → ℚ) : Set ℚ :=
  codes (fun _ (j : Fin (i+1)) => a j.val)

theorem rowFamily_eq (e : ℕ → ℕ → ℚ) (i : ℕ) :
    rowFamily i (e i) = rowSet e (Fin.last i) := by
  unfold rowFamily rowSet
  congr 1
  funext x j
  simp [coeffs,Fin.le_last]

def Handles (p d : ℕ) (g : GapFunction) : Prop :=
  (∀ i a, 0 < g i a ∧ g i a < 1) ∧
  ∀ (i : ℕ) (a : ℕ → ℚ), DCC (rowFamily i a) →
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
      (K B : Divisor X), topologicalKrullDim X.S ≤ d → QFactorial X → KltPair K 0 →
      Coefficients B (rowFamily i a) → 0 ≤ B →
      LC K ((1 - (g i a : ℝ)) • B) → LC K B

theorem chooseGaps {p d : ℕ} (h : ∀ I, DCC I →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
        (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        QFactorial X → KltPair K 0 → Coefficients B I →
        LC K ((1 - r) • B) → LC K B) : ∃ g, Handles.{u} p d g := by
  have aux (i) (a) : ∃ q : ℚ, (0 < q ∧ q < 1) ∧
      (DCC (rowFamily i a) →
        ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
          (K B : Divisor X), topologicalKrullDim X.S ≤ d →
          QFactorial X → KltPair K 0 → Coefficients B (rowFamily i a) → 0 ≤ B →
          LC K ((1 - (q : ℝ)) • B) → LC K B) := by
    by_cases hI : DCC (rowFamily i a)
    · obtain ⟨r,hr,hr',hgap⟩ := h _ hI
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hr
      refine ⟨q,⟨Rat.cast_pos.mp hq,by exact_mod_cast hq'.trans hr'⟩,
        fun _ k _ _ _ X K B hd hf hk hc hB hl => hgap k X K B hd hf hk hc ?_⟩
      exact Computing.lowerLC hl hf (smul_nonneg (sub_nonneg.mpr hr'.le) hB)
        (smul_le_smul_of_nonneg_right (sub_le_sub_left hq'.le 1) hB)
    exact ⟨1/2,by norm_num,fun he => (hI he).elim⟩
  choose g hg ha using aux
  exact ⟨g,hg,ha⟩

theorem recoverRows {p d : ℕ} [IsAlgClosed k] [CharP k p] (h : Handles.{u} p d g)
    (ht : Triangular ls e) (hd : topologicalKrullDim X.S ≤ d) (hf : QFactorial X)
    (hk : KltPair K 0) (hB : 0 ≤ B) (hR : ∀ j, 0 ≤ R j)
    (hc : ∀ i : Fin m, Coefficients (B+row (blend g e) i R)
      (rowFamily i.val (blend g e i.val)))
    {j : Fin m} (hl : LC K (B+row (blend g e) j R)) :
    ∀ i ≤ j, LC K (B+row (blend g e) i R) := by
  intro i hi
  have hD : DCC (rowFamily i.val (blend g e i.val)) := by
    rw [rowFamily_eq]
    exact rowDCC (triangularBlend h.1 ht) _
  have hnn := add_nonneg hB (rowNonneg (triangularBlend h.1 ht) hR i)
  refine h.2 _ _ hD k X K _ hd hf hk (hc i) hnn ?_
  have hlt : (g i.val (blend g e i.val) : ℝ) < 1 := by exact_mod_cast (h.1 _ _).2
  exact Computing.lowerLC hl hf (smul_nonneg (sub_nonneg.mpr hlt.le) hnn)
    (blendLe h.1 ht hB hR hi)

end BCHM.Bounded.Marked
end
