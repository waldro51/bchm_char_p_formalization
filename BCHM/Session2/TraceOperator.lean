module

public import BCHM.Session2.TracePowers
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! Additivity, semilinearity and composition of the rational trace.
The coefficient calculation follows Session1.BBTraceOperator, using
rational coordinates so no choice of a closed point is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k : Type u} [Field k] [PerfectField k] {X : Variety k} {n : ℕ}
  (K : Frame X n) (p : ℕ) [CharP k p] [Fact p.Prime]
attribute [local instance] Variety.scalars

theorem operatorExists (e : ℕ) :
    ∃ T : X.F →+ X.F, (∀ b, Trace K (p^e) b (T b)) ∧
      ∀ s t, T (s^(p^e)*t) = s*T t := by
  have hp := (Fact.out : p.Prime)
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  let q := p^e
  have hq : 0 < q := pow_pos hp.pos e
  choose T hT using fun s => traceExists (p := p) K e s
  obtain ⟨z,a,ha⟩ := chooseCoordinates K
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  have hz := (fullCoordinates (p := p) K z a ha e).2
  let j : Fin q := ⟨q-1,by omega⟩
  have rule (s : X.F) (b : (Fin n → Fin q) → X.F) (hb : evaluate z q b = a*s) :
      a*T s = b (fun _ => j) := by
    have ht : Trace K q s (b (fun _ => j)/a) :=
      ⟨z,a,b,j,Nat.sub_add_cancel hq,ha,hb.symm,mul_div_cancel₀ _ ha0⟩
    rw [traceUniquePower K e (hT s) ht,mul_div_cancel₀ _ ha0]
  have hadd (s t : X.F) : T (s+t) = T s + T t := by
    obtain ⟨b,hb⟩ := hz (a*s)
    obtain ⟨c,hc⟩ := hz (a*t)
    apply mul_left_cancel₀ ha0
    rw [mul_add,rule s b hb,rule t c hc]
    apply rule (s+t) (fun i => b i+c i)
    rw [mul_add,← hb,← hc]
    simp only [evaluate,q,add_pow_char_pow,add_mul,Finset.sum_add_distrib]
  let U : X.F →+ X.F := {
    toFun := T
    map_add' := hadd
    map_zero' := by simpa using (add_left_cancel (show T 0 + T 0 = T 0 + 0 by
      rw [← hadd,zero_add,add_zero])) }
  refine ⟨U,hT,?_⟩
  intro s t
  change T (s^q*t) = s*T t
  obtain ⟨b,hb⟩ := hz (a*t)
  apply mul_left_cancel₀ ha0
  rw [mul_left_comm a s,rule t b hb]
  apply rule _ (fun i => s*b i)
  rw [mul_left_comm,← hb]
  simp only [evaluate,q,Finset.mul_sum,mul_pow,mul_assoc]

def operator (e : ℕ) : X.F →+ X.F := (operatorExists K p e).choose

theorem operator_trace (e : ℕ) (s : X.F) :
    Trace K (p^e) s (operator K p e s) :=
  (operatorExists K p e).choose_spec.1 s

theorem operator_mul (e : ℕ) (s t : X.F) :
    operator K p e (s^(p^e)*t) = s*operator K p e t :=
  (operatorExists K p e).choose_spec.2 s t

theorem trace_iff (e : ℕ) (s t : X.F) :
    Trace K (p^e) s t ↔ operator K p e s = t := by
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p
    (Fact.out : p.Prime).ne_zero
  exact ⟨traceUniquePower K e (operator_trace K p e s),
    fun h => h ▸ operator_trace K p e s⟩

theorem operator_iterate (e : ℕ) (s : X.F) :
    operator K p e s = (⇑(operator K p 1))^[e] s := by
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p
    (Fact.out : p.Prime).ne_zero
  induction e generalizing s with
  | zero =>
    have h := operator_trace K p 0 s
    rw [pow_zero] at h
    exact traceOne K h
  | succ e ih =>
    obtain ⟨t,ht,hs⟩ := traceStep K (operator_trace K p (e+1) s)
    have h : operator K p 1 s = t := (trace_iff K p 1 _ _).mp (by simpa using ht)
    rw [Function.iterate_succ_apply,h,← ih]
    exact ((trace_iff K p e t _).mp hs).symm

theorem operator_comp (e d : ℕ) (s : X.F) :
    operator K p (e+d) s = operator K p e (operator K p d s) := by
  simp only [operator_iterate,Function.iterate_add_apply]

theorem operator_comp_mul (e j : ℕ) (s : X.F) :
    operator K p (e*j) s = (⇑(operator K p e))^[j] s := by
  induction j generalizing s with
  | zero => simp [operator_iterate]
  | succ j ih => rw [Nat.mul_succ,operator_comp,Function.iterate_succ_apply,ih]

end BCHM.Comparison.Frobenius
end
