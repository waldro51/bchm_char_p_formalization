module

public import BCHM.Intersection
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the Euler polynomial of a Cartier twist by comparison on three ample rays. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Topology
open scoped Classical
universe u
namespace BCHM.Foundations.Surface

private def Quadratic (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ q r s u v w : ℝ, ∀ a b : ℕ, T a b =
    q*a^2 + r*a*b + s*b^2 + u*a + v*b + w

private theorem Quadratic.add {T T' : ℕ → ℕ → ℝ} (h : Quadratic T) (h' : Quadratic T') :
    Quadratic (fun a b => T a b + T' a b) := by
  obtain ⟨q,r,s,u,v,w,e⟩ := h
  obtain ⟨q',r',s',u',v',w',e'⟩ := h'
  refine ⟨q+q',r+r',s+s',u+u',v+v',w+w',fun a b => ?_⟩
  simp only [e,e']
  ring

private theorem monomial (c : ℝ) (i j : ℕ) (h : i+j ≤ 2) :
    Quadratic (fun a b => c*((a:ℝ)^i*(b:ℝ)^j)) := by
  have hh : i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨
      i = 2 ∧ j = 0 ∨ i = 1 ∧ j = 1 ∨ i = 0 ∧ j = 2 := by omega
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,0,0,0,0,c,fun a b => by ring⟩
  · exact ⟨0,0,0,c,0,0,fun a b => by ring⟩
  · exact ⟨0,0,0,0,c,0,fun a b => by ring⟩
  · exact ⟨c,0,0,0,0,0,fun a b => by ring⟩
  · exact ⟨0,c,0,0,0,0,fun a b => by ring⟩
  · exact ⟨0,0,c,0,0,0,fun a b => by ring⟩

private theorem quadratic (P : MvPolynomial (Fin 2) ℚ) (hp : P.totalDegree ≤ 2) :
    Quadratic (fun a b => (MvPolynomial.eval ![(a:ℚ),(b:ℚ)] P : ℚ)) := by
  simp only [MvPolynomial.eval_eq',Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  have aux (S : Finset (Fin 2 →₀ ℕ)) (hs : S ⊆ P.support) :
      Quadratic (fun a b => ∑ d ∈ S, ((P.coeff d : ℚ) : ℝ) * ((a : ℝ)^(d 0)*(b : ℝ)^(d 1))) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,0,0,0,0,0,fun _ _ => by simp⟩
    | @insert d S hd ih =>
      simp only [Finset.insert_subset_iff] at hs
      simp only [Finset.sum_insert hd]
      have h := (MvPolynomial.le_totalDegree hs.1).trans hp
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
      exact (monomial _ _ _ h).add (ih hs.2)
  exact aux P.support (Finset.Subset.refl _)

private theorem leading (f : ℕ → ℕ) (a b c d : ℝ)
    (he : ∀ᶠ n : ℕ in atTop, 2 * (f n : ℝ) = a*n^2+b*n+c)
    (hl : Tendsto (fun n : ℕ => 2 * (f n : ℝ) / (n : ℝ)^2) atTop (𝓝 d)) : a = d := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have h₂ : Tendsto (fun n : ℕ => c/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  have h₃ : Tendsto (fun n : ℕ => a+b/(n:ℝ)+c/(n:ℝ)^2) atTop (𝓝 a) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := a)).add h₁).add h₂
  refine tendsto_nhds_unique (h₃.congr' ?_) hl
  filter_upwards [he,eventually_gt_atTop 0] with n hn hpos
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hn]
  field_simp

variable {k : Type u} [Field k] {X : Variety k}

theorem from_three_rays (I : IntersectionForm X 2) (H D : Divisor X)
    (hr : ∀ E : Divisor X, RCartier E)
    (T : ℕ → ℕ → ℤ) (P : MvPolynomial (Fin 2) ℚ) (hp : P.totalDegree ≤ 2)
    (he : ∀ a b : ℕ, MvPolynomial.eval ![(a:ℚ),(b:ℚ)] P = (T a b : ℚ))
    (hn : ∀ E ∈ ({H,H+D,H+H+D} : Set (Divisor X)), Cartier E ∧ AbsAmple E)
    (h₁ : ∀ᶠ m : ℕ in atTop, T m 0 = (hZero (m • H) : ℤ))
    (h₂ : ∀ᶠ m : ℕ in atTop, T m m = (hZero (m • (H+D)) : ℤ))
    (h₃ : ∀ᶠ m : ℕ in atTop, T (2*m) m = (hZero (m • (H+H+D)) : ℤ)) :
    ∃ b c : ℤ, ∀ m : ℕ, 2*(T 0 m : ℝ) = (m : ℝ)^2 * I.pair D D D + (m : ℝ)*b + c := by
  obtain ⟨q,r,s,u,v,w,e⟩ := quadratic P hp
  simp only [he,Rat.cast_intCast] at e
  have lim (E : Divisor X) (h : E ∈ ({H,H+D,H+H+D} : Set (Divisor X))) :
      Tendsto (fun m : ℕ => 2 * (hZero (m • E) : ℝ) / (m:ℝ)^2) atTop (𝓝 (I.pair H E E)) := by
    have hf : (fun _ : Fin 2 => E) = Fin.cons E (Fin.cons E (fun _ => H)) := by
      funext i; fin_cases i <;> rfl
    simpa only [hf,IntersectionForm.pair,show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
      using I.normalized E (hn E h).1 (hn E h).2
  have hq : 2*q = I.pair H H H := by
    refine leading _ _ (2*u) (2*w) _ ?_ (lim H (by simp))
    filter_upwards [h₁] with n hn
    have h := e n 0
    rw [hn] at h
    push_cast at h
    rw [h]
    ring
  have hq' : 2*(q+r+s) = I.pair H (H+D) (H+D) := by
    refine leading _ _ (2*(u+v)) (2*w) _ ?_ (lim (H+D) (by simp))
    filter_upwards [h₂] with n hn
    have h := e n n
    rw [hn] at h
    push_cast at h
    rw [h]
    ring
  have hq'' : 2*(4*q+2*r+s) = I.pair H (H+H+D) (H+H+D) := by
    refine leading _ _ (2*(2*u+v)) (2*w) _ ?_ (lim (H+H+D) (by simp))
    filter_upwards [h₃] with n hn
    have h := e (2*n) n
    rw [hn] at h
    push_cast at h
    rw [h]
    ring
  have hadd (A B C : Divisor X) :
      I.pair H (A+B) C = I.pair H A C + I.pair H B C := by
    simpa using I.pair_linear (hr H) (hr A) (hr B) (hr C) 1
  have hadd' (A B C : Divisor X) :
      I.pair H A (B+C) = I.pair H A B + I.pair H A C := by
    rw [I.pair_comm,hadd,I.pair_comm H B,I.pair_comm H C]
  have h : I.pair D D D = I.pair H D D := by
    unfold IntersectionForm.pair
    congr 1; funext i; fin_cases i <;> rfl
  simp only [hadd,hadd'] at hq' hq''
  have hs : I.pair D D D = 2*s := by linarith
  refine ⟨4*T 0 1 - 3*T 0 0 - T 0 2,2*T 0 0,fun m => ?_⟩
  push_cast
  rw [hs,e,e,e,e]
  push_cast
  ring

end BCHM.Foundations.Surface
