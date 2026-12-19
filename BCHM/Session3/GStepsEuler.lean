module

public import BCHM.Session3.GStepsPolynomial
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The common Euler operator of the projective charts

On a chart, multiplying the input by the product of its coordinates
and dividing the output by the same product turns the common Euler
operator into the usual top coefficient. Divisibility by p on all
the exponents of a balanced Laurent monomial is independent of the chart.
-/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Foundations.Projection Comparison.Frobenius

variable {L E : Type u} [Field L] [Field E] [Algebra L E] {r s p : ℕ}
    {t : Fin (s+2) → E}

def volume (L : Type u) [Field L] [Algebra L E] (t : Fin (s+2) → E) (i : Fin (s+2)) :
    LaurentField L t := ⟨Laurent t (twist i),Laurent_in_field _ _ _⟩

theorem volume_ne (L : Type u) [Field L] [Algebra L E] (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) :
    volume L t i ≠ 0 := fun h => Laurent_ne ha (twist i) (congrArg Subtype.val h)

private theorem monomial (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) (e : balanced (s+2)) :
    (⟨Laurent t e,Laurent_in_field L t e⟩ : LaurentField L t) =
    ∏ j, lifted L ha i j ^ e.val (i.succAbove j) := by
  apply (LaurentField L t).val.injective
  rw [map_prod]
  simp only [map_zpow₀]
  exact Laurent_chart ha i e

private theorem volume_prod (L : Type u) [Field L] [Algebra L E]
    (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) :
    volume L t i = ∏ l, lifted L ha i l := by
  unfold volume
  rw [monomial ha i]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [twist,weight_ne i _ (i.succAbove_ne _),zpow_one]

private theorem volume_monomial (L : Type u) [Field L] [Algebra L E]
    (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) (γ : Fin (s+1) → Fin p) :
    ∃ e : balanced (s+2), (∀ l, e.val (i.succAbove l) = (γ l).val + (1 : ℤ)) ∧
      volume L t i * (∏ l, lifted L ha i l ^ (γ l).val) =
        ⟨Laurent t e,Laurent_in_field L t e⟩ := by
  let v : Fin (s+2) → ℤ :=
    Fin.insertNth i (0 : ℤ) (fun l => ((γ l).val : ℤ)+1)
  let e := weight i v
  have h (l) : e.val (i.succAbove l) = (γ l).val + (1 : ℤ) := by
    unfold e
    rw [weight_ne i _ (i.succAbove_ne _)]
    exact Fin.insertNth_apply_succAbove _ _ _ _
  refine ⟨e,h,?_⟩
  rw [volume_prod L ha,monomial ha i,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [h,← Nat.cast_succ,zpow_natCast,pow_succ']

private theorem all_dvd (i : Fin (s+2)) (e : balanced (s+2))
    (h : ∀ l, (p : ℤ) ∣ e.val (i.succAbove l)) : ∀ a, (p : ℤ) ∣ e.val a := by
  intro a
  by_cases hi : a = i
  · subst a
    have hs := balanced_sum e
    rw [Fin.sum_univ_succAbove _ i] at hs
    rw [eq_neg_of_add_eq_zero_left hs,dvd_neg]
    exact Finset.dvd_sum fun l _ => h l
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
  exact h _

private theorem separate {j : Fin p} (hj : j.val + 1 = p) (γ : Fin (s+1) → Fin p)
    (hγ : γ ≠ fun _ => j) (e : balanced (s+2)) (i : Fin (s+2))
    (h : ∀ l, e.val (i.succAbove l) = (γ l).val + (1 : ℤ)) :
    ¬ (∀ l, (p : ℤ) ∣ e.val ((0 : Fin (s+2)).succAbove l)) := by
  intro he
  apply hγ
  funext l
  apply Fin.ext
  have hd := all_dvd 0 e he (i.succAbove l)
  rw [h] at hd
  have hd' : p ∣ (γ l).val + 1 := by exact_mod_cast hd
  have := Nat.le_of_dvd (Nat.succ_pos _) hd'
  have := (γ l).isLt
  omega

variable {b : Fin r → L} {j : Fin p} {ha : ∀ i, t i ≠ 0}
    {A : LaurentField L t →+ LaurentField L t}

private def baseTerm (b : Fin r → L) (t : Fin (s+2) → E) (β : Fin r → Fin p) :
    LaurentField L t := ∏ l, (algebraMap L (LaurentField L t) (b l)) ^ (β l).val

private theorem top_product (h : PicksTop (combined b ha 0) j A) (β : Fin r → Fin p)
    (γ : Fin (s+1) → Fin p) :
    A (baseTerm b t β * ∏ l, lifted L ha 0 l ^ (γ l).val) =
      if β = (fun _ => j) ∧ γ = (fun _ => j) then 1 else 0 := by
  have he : Fin.append β γ = (fun _ => j) ↔ β = (fun _ => j) ∧ γ = (fun _ => j) := by
    constructor
    · intro h
      exact ⟨funext fun l => (Fin.append_left β γ l).symm.trans (congrFun h _),
        funext fun l => (Fin.append_right β γ l).symm.trans (congrFun h _)⟩
    · rintro ⟨rfl,rfl⟩
      funext l
      cases l using Fin.addCases <;> simp
  simpa only [combined,baseTerm,Fin.prod_univ_add,Fin.append_left,Fin.append_right,he] using
    h (Fin.append β γ)

private theorem annihilate (hj : j.val+1 = p) (h : PicksTop (combined b ha 0) j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) (β : Fin r → Fin p) (e : balanced (s+2))
    (hne : ¬ (∀ l, (p : ℤ) ∣ e.val ((0 : Fin (s+2)).succAbove l))) :
    A (baseTerm b t β *
      ((⟨Laurent t e,Laurent_in_field L t e⟩ : LaurentField L t) / volume L t 0)) = 0 := by
  let x := lifted L ha 0
  let v (l) := e.val ((0 : Fin (s+2)).succAbove l) - 1
  have hp : 0 < (p : ℤ) := by omega
  let γ : Fin (s+1) → Fin p := fun l => ⟨(v l % p).toNat,by
    have hlt := Int.emod_lt_of_pos (v l) hp
    omega⟩
  let q (l) := v l / p
  have eq (l) : ((γ l).val : ℤ) + (p : ℤ)*q l = v l := by
    simp only [γ,q,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
    exact Int.emod_add_mul_ediv _ _
  have hn : γ ≠ fun _ => j := by
    intro hγ
    apply hne
    intro l
    have hl : (j.val : ℤ) + (p : ℤ) * q l = v l := by
      simpa only [hγ] using eq l
    have hj' : (j.val : ℤ) + 1 = p := by exact_mod_cast hj
    refine ⟨q l + 1,?_⟩
    rw [mul_add,mul_one]
    unfold v at hl
    linarith only [hl,hj']
  have he : (⟨Laurent t e,Laurent_in_field L t e⟩ : LaurentField L t) / volume L t 0 =
      (∏ l, x l ^ q l) ^ p * (∏ l, x l ^ (γ l).val) := by
    rw [monomial ha 0,volume_prod L ha,← Finset.prod_pow,← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    change x l ^ e.val ((0 : Fin (s+2)).succAbove l) / x l = _
    have hx : x l ≠ 0 := lifted_ne ha 0 _
    rw [← zpow_natCast (x l ^ q l),← zpow_mul,← zpow_natCast (x l) (γ l).val,
      ← zpow_add₀ hx,mul_comm (q l),add_comm ((p : ℤ)*q l),eq l]
    simp only [v,zpow_sub₀ hx,zpow_one]
  rw [he,mul_left_comm,rule]
  change _ * A (baseTerm b t β * ∏ l, lifted L ha 0 l ^ (γ l).val) = _
  rw [top_product h,if_neg (fun hh => hn hh.2),mul_zero]

def rescaled {F : Type u} [Field F] (A : F →+ F) (w : F) : F →+ F where
  toFun z := A (w*z) / w
  map_zero' := by simp
  map_add' x y := by rw [mul_add,map_add,add_div]

theorem rescaled_rule {F : Type u} [Field F] {A : F →+ F}
    (rule : ∀ a z, A (a^p*z) = a * A z) (w a z : F) :
    rescaled A w (a^p*z) = a * rescaled A w z := by
  change A (w*(a^p*z))/w = a * (A (w*z)/w)
  rw [mul_left_comm,rule,mul_div_assoc]

theorem rescaled_top (hj : j.val+1 = p) (h : PicksTop (combined b ha 0) j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) (i : Fin (s+2)) :
    PicksTop (combined b ha i) j (rescaled A ((volume L t 0)⁻¹ * volume L t i)) := by
  intro α
  let β := fun l => α (Fin.castAdd (s+1) l)
  let γ := fun l => α (Fin.natAdd r l)
  let q := volume L t i
  let q₀ := volume L t 0
  let w := q₀⁻¹*q
  have hq : q ≠ 0 := volume_ne L ha _
  have h₀ : q₀ ≠ 0 := volume_ne L ha _
  have hw : w ≠ 0 := mul_ne_zero (inv_ne_zero h₀) hq
  rw [Fin.prod_univ_add]
  simp only [combined,Fin.append_left,Fin.append_right]
  change A (w*(baseTerm b t β * ∏ l, lifted L ha i l ^ (γ l).val)) / w =
    if α = (fun _ => j) then 1 else 0
  by_cases hg : γ = fun _ => j
  · have he : α = (fun _ => j) ↔ β = (fun _ => j) := by
      constructor
      · intro ha'; simp [β,ha']
      intro hb
      funext l
      cases l using Fin.addCases with
      | left l => exact congrFun hb l
      | right l => exact congrFun hg l
    have hv : w * q ^ j.val = w ^ p * q₀ ^ j.val := by
      rw [show w ^ p = w ^ j.val * w from
        (congrArg (fun a : ℕ => w ^ a) hj.symm).trans (pow_succ _ _)]
      unfold w
      rw [mul_pow,inv_pow]
      field_simp
    have ht := top_product h β (fun _ => j)
    rw [Finset.prod_pow,← volume_prod L ha] at ht
    simp only [eq_self_iff_true,and_true] at ht
    rw [hg,Finset.prod_pow,← volume_prod L ha,mul_left_comm,hv,
      mul_left_comm _ (w ^ p),rule,ht]
    simp only [he]
    split <;> simp [hw]
  have hn : α ≠ fun _ => j := by intro hh;apply hg;simp [γ,hh]
  obtain ⟨e,he,hg'⟩ := volume_monomial L ha i γ
  have he' : w * (baseTerm b t β * ∏ l, lifted L ha i l ^ (γ l).val) =
      baseTerm b t β * ((⟨Laurent t e,Laurent_in_field L t e⟩ : LaurentField L t) / q₀) := by
    rw [← hg']
    unfold w q
    rw [div_eq_mul_inv];ring
  rw [he',annihilate hj h rule _ e (separate hj γ hg e i he),zero_div,if_neg hn]

end BCHM.Graphs.Canonical
end
