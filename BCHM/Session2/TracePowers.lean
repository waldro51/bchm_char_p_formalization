module
public import BCHM.Session2.TraceCoordinates
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! Iteration of coefficient extraction. Split each exponent into its
lowest base-p digit and its quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k F : Type u} [Field k] [Field F] {n p q : ℕ} {X : Variety k}
attribute [local instance] Variety.scalars

def join (n p q : ℕ) : (Fin n → Fin p) × (Fin n → Fin q) ≃ (Fin n → Fin (q*p)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q) (fun _ => Fin p)).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv))

theorem join_val (i : Fin n → Fin p) (j : Fin n → Fin q) (l : Fin n) :
    (join n p q (i,j) l).val = (i l).val + p*(j l).val := rfl

theorem evaluate_mul [Fact p.Prime] [CharP F p] (x : Fin n → F)
    (c : (Fin n → Fin (q*p)) → F) :
    evaluate x (q*p) c = evaluate x p (fun i =>
      evaluate x q (fun j => c (join n p q (i,j)))) := by
  unfold evaluate
  rw [← (join n p q).sum_comp (fun i => c i ^ (q*p) * ∏ l, x l ^ (i l).val),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [join_val, pow_add, pow_mul, Finset.prod_mul_distrib, mul_pow]
  have he : (∏ l, (x l ^ p) ^ (j l).val) = (∏ l, x l ^ (j l).val) ^ p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [he]
  ring

theorem iterateCoordinates [Fact p.Prime] [CharP F p] (x : Fin n → F)
    (h : Function.Bijective (evaluate x p)) (e : ℕ) :
    Function.Bijective (evaluate x (p^e)) := by
  induction e with
  | zero =>
    rw [pow_zero]
    have ev (c : (Fin n → Fin 1) → F) : evaluate x 1 c = c default := by
      simp [evaluate, Fin.eq_zero]
    exact ⟨fun a b he => funext fun i => by
      rw [Subsingleton.elim i default, ← ev a, ← ev b]; exact he,
      fun z => ⟨fun _ => z, ev _⟩⟩
  | succ e ih =>
    rw [pow_succ]
    constructor
    · intro c d he
      rw [evaluate_mul, evaluate_mul] at he
      funext i
      obtain ⟨⟨l,j⟩, rfl⟩ := (join n p (p^e)).surjective i
      exact congrFun (ih.1 (congrFun (h.1 he) l)) j
    · intro z
      obtain ⟨c, rfl⟩ := h.2 z
      choose d hd using fun i => ih.2 (c i)
      refine ⟨fun i => d ((join n p (p^e)).symm i).1 ((join n p (p^e)).symm i).2, ?_⟩
      rw [evaluate_mul]
      exact congrArg _ (funext fun i => by simp only [Equiv.symm_apply_apply]; exact hd i)

variable [PerfectField k] [CharP k p] [CharP X.F p] [Fact p.Prime]

theorem fullCoordinates (K : Frame X n) (x : Fin n → X.F) (a : X.F)
    (ha : K.ω = a • wedge X x) (e : ℕ) :
    Function.Bijective (evaluate x (p^e)) :=
  iterateCoordinates x (baseCoordinates K x a ha) e

theorem traceExists (K : Frame X n) (e : ℕ) (f : X.F) :
    ∃ g : X.F, Trace K (p^e) f g := by
  obtain ⟨x,a,ha⟩ := chooseCoordinates K
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  obtain ⟨c,hc⟩ := (fullCoordinates (p := p) K x a ha e).2 (a*f)
  have hp : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  let j : Fin (p^e) := ⟨p^e-1, by omega⟩
  exact ⟨c (fun _ => j) / a,x,a,c,j,Nat.sub_add_cancel hp, ha, hc.symm, mul_div_cancel₀ _ ha0⟩

theorem traceStep (K : Frame X n) {f g : X.F} {e : ℕ} (h : Trace K (p^(e+1)) f g) :
    ∃ z, Trace K p f z ∧ Trace K (p^e) z g := by
  rw [pow_succ] at h
  obtain ⟨x,a,c,j,hj,ha,hf,hg⟩ := h
  have hp := (Fact.out : p.Prime).pos
  have hq := pow_pos hp e
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  let i : Fin p := ⟨p-1, by omega⟩
  let l : Fin (p^e) := ⟨p^e-1, by omega⟩
  let b (u : Fin n → Fin p) (v : Fin n → Fin (p^e)) := c (join n p (p^e) (u,v))
  let d (u : Fin n → Fin p) := evaluate x (p^e) (b u)
  let z := d (fun _ => i) / a
  have hz : a*z = d (fun _ => i) := mul_div_cancel₀ _ ha0
  refine ⟨z, ⟨x,a,d,i,Nat.sub_add_cancel hp,ha, Eq.trans hf (evaluate_mul x c), hz⟩,
    x,a,b (fun _ => i),l,Nat.sub_add_cancel hq,ha,hz,?_⟩
  rw [hg]
  apply congrArg c
  funext t
  apply Fin.ext
  rw [join_val]
  have hi : i.val + 1 = p := Nat.sub_add_cancel hp
  have hl : l.val + 1 = p^e := Nat.sub_add_cancel hq
  have hcalc : i.val + p * l.val + 1 = j.val + 1 := by
    calc
      _ = p * (l.val + 1) := by rw [mul_add, mul_one]; omega
      _ = j.val + 1 := by rw [hl,hj,Nat.mul_comm]
  exact Nat.add_right_cancel hcalc.symm

theorem traceOne (K : Frame X n) {f g : X.F} (h : Trace K 1 f g) : g = f := by
  obtain ⟨x,a,c,j,_,ha,hf,hg⟩ := h
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  apply mul_left_cancel₀ ha0
  rw [hf,hg,Fintype.sum_unique]
  rw [Subsingleton.elim (fun _ : Fin n => j) default]
  simp [Fin.eq_zero]

theorem traceUniquePower (K : Frame X n) (e : ℕ) {f g h : X.F} (hg : Trace K (p^e) f g)
    (hh : Trace K (p^e) f h) : g = h := by
  induction e generalizing f with
  | zero =>
    rw [pow_zero] at hg hh
    exact (traceOne K hg).trans (traceOne K hh).symm
  | succ e ih =>
    obtain ⟨u,hu,hg⟩ := traceStep K hg
    obtain ⟨v,hv,hh⟩ := traceStep K hh
    obtain rfl := primeUnique K hu hv
    exact ih hg hh

end BCHM.Comparison.Frobenius
end
