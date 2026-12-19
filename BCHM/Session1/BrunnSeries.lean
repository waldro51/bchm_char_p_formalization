module

public import BCHM.Session1.DegreeForm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! The first two terms of the diagonal polynomial of a symmetric form.
We keep the remainders continuous at zero to avoid differentiability
assumptions on the ambient space of divisors. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Brunn
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ} {D H : Divisor X}

structure Form (I : (Fin n → Divisor X) → ℝ) : Prop where
  linear : Degree.LinearSlots I
  symm : ∀ A, ∀ σ : Equiv.Perm (Fin n), I (A ∘ σ) = I A

def fix (I : (Fin (n+1) → Divisor X) → ℝ) (D : Divisor X) (A : Fin n → Divisor X) :=
  I (Fin.cons D A)

def diag (I : (Fin n → Divisor X) → ℝ) (H : Divisor X) := I (fun _ => H)

variable {I : (Fin (n+1) → Divisor X) → ℝ}

lemma Form.freeze (hi : Form I) (hd : RCartier D) : Form (fix I D) := by
  constructor
  · intro A i E G c ha he hg
    unfold Brunn.fix
    rw [Fin.cons_update,Fin.cons_update,Fin.cons_update]
    apply hi.linear _ _ _ _ _ _ he hg
    simp [Fin.forall_fin_succ,hd,ha]
  intro A σ
  have he : Fin.cons D (A ∘ σ) = (Fin.cons D A : Fin (n+1) → Divisor X) ∘
      Equiv.Perm.decomposeFin.symm (0,σ) := by
    funext j
    cases j using Fin.cases <;> simp [Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_zero]
  exact (congrArg I he).trans (hi.symm _ _)

lemma Form.swap {J : (Fin (n+2) → Divisor X) → ℝ} (hj : Form J) (H D : Divisor X) :
    fix (fix J H) D = fix (fix J D) H := by
  funext A
  let B : Fin (n+2) → Divisor X := Fin.cons H (Fin.cons D A)
  have he : B ∘ Equiv.swap 0 1 = Fin.cons D (Fin.cons H A) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [B]
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [B]
    have h0 : a.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : a.succ.succ ≠ 1 := fun e => Fin.succ_ne_zero a (Fin.succ_inj.mp e)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1,B]
  exact (hj.symm B _).symm.trans (congrArg J he)

lemma diag_fix (I : (Fin (n+1) → Divisor X) → ℝ) (H : Divisor X) :
    diag (fix I H) H = diag I H := by
  exact congrArg I (show Fin.cons H (fun _ : Fin n => H) = (fun _ => H) by
    funext j; cases j using Fin.cases <;> simp)

lemma Form.step (hi : Form I) (hh : RCartier H) (hd : RCartier D) (t : ℝ) :
    diag I (H+t • D) = diag (fix I H) (H+t • D) + t * diag (fix I D) (H+t • D) := by
  rw [← diag_fix I (H+t • D)]
  let A := fun _ : Fin n => H+t • D
  have hr := realAdd hh (realSmul hd t)
  have ha : ∀ i, RCartier ((Fin.cons H A : Fin (n+1) → Divisor X) i) := by simp [Fin.forall_fin_succ,A,hh,hr]
  simpa only [Fin.update_cons_zero,diag,fix,A] using hi.linear _ 0 H D t ha hh hd

theorem Form.cont {I : (Fin n → Divisor X) → ℝ} (hi : Form I)
    (hh : RCartier H) (hd : RCartier D) :
    Tendsto (fun t : ℝ => diag I (H+t • D)) (𝓝 0) (𝓝 (diag I H)) := by
  induction n with
  | zero =>
    apply (tendsto_const_nhds (x := diag I H)).congr
    intro t
    exact congrArg I (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    have ht := (ih (hi.freeze hh)).add (tendsto_id.mul (ih (hi.freeze hd)))
    rw [diag_fix,zero_mul,add_zero] at ht
    exact ht.congr (fun t => (hi.step hh hd t).symm)

theorem Form.first (hi : Form I) (hh : RCartier H) (hd : RCartier D) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝 0) (𝓝 (((n:ℝ)+1) * diag (fix I D) H)) ∧
      ∀ t, diag I (H+t • D) = diag I H + t * f t := by
  induction n with
  | zero =>
    refine ⟨fun t => diag (fix I D) (H+t • D),by simpa using (hi.freeze hd).cont hh hd,fun t => ?_⟩
    rw [hi.step hh hd,← diag_fix I H]
    exact congrArg (· + _) (congrArg (fix I H) (funext (fun i => Fin.elim0 i)))
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih (hi.freeze hh)
    rw [hi.swap H D,diag_fix] at hf
    refine ⟨fun t => f t + diag (fix I D) (H+t • D),?_,fun t => ?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact hf.add ((hi.freeze hd).cont hh hd)
    rw [hi.step hh hd,he,diag_fix]
    ring

theorem Form.second {J : (Fin (n+2) → Divisor X) → ℝ} (hj : Form J)
    (hh : RCartier H) (hd : RCartier D) :
    ∃ f : ℝ → ℝ,
      Tendsto f (𝓝 0) (𝓝 ((((n:ℝ)+2)*(n+1)/2) * diag (fix (fix J D) D) H)) ∧
      ∀ t, diag J (H+t • D) = diag J H + t * (((n:ℝ)+2) * diag (fix J D) H) + t^2 * f t := by
  induction n with
  | zero =>
    obtain ⟨f,hf,he⟩ := (hj.freeze hd).first hh hd
    refine ⟨f,?_,fun t => ?_⟩
    · convert hf using 2
      push_cast
      ring
    have hl : diag (fix J H) (H+t • D) = diag J H + t * diag (fix J D) H := by
      rw [(hj.freeze hh).step hh hd,← diag_fix J H,hj.swap H D]
      have hz (I : (Fin 0 → Divisor X) → ℝ) : diag I (H+t • D) = diag I H :=
        congrArg I (funext fun i => Fin.elim0 i)
      rw [hz,hz,diag_fix,diag_fix,diag_fix]
    rw [hj.step hh hd,hl,he]
    push_cast
    ring
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih (hj.freeze hh)
    obtain ⟨g,hg,he'⟩ := (hj.freeze hd).first hh hd
    rw [hj.swap H D,(hj.freeze hd).swap H D,diag_fix] at hf
    refine ⟨fun t => f t + g t,?_,fun t => ?_⟩
    · convert hf.add hg using 2
      push_cast
      ring
    rw [hj.step hh hd,he,he',diag_fix,hj.swap H D,diag_fix]
    push_cast
    ring

end BCHM.Session1.Brunn
end
