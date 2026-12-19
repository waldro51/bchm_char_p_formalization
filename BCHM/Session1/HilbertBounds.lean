module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Degree growth in a field of finite transcendence degree. This generalizes
the linear bound in Session5.DesGrowth by keeping a box of exponents. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Series
variable (L : Type u) [Field L] {K : Type u} [Field K] [Algebra L K]

def word {s n : ℕ} (y : Fin s → K) (e : Fin s → Fin (n+1)) : K :=
  ∏ i, y i ^ (e i).val

private def powers {r s : ℕ} (b : Fin r → K) (y : Fin s → K) (n : ℕ) :=
  Submodule.span L (Set.range fun i : Fin r × (Fin s → Fin (n+1)) => b i.1 * word y i.2)

variable {L} {r s : ℕ} {b : Fin r → K} {y : Fin s → K} {x : K} {m n : ℕ}

private lemma powers_le (h : m ≤ n) : powers L b y m ≤ powers L b y n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨i, fun t => Fin.castLE (Nat.succ_le_succ h) (j t)⟩,rfl⟩

private lemma powers_mul (h : x ∈ powers L b y m) (e : Fin s → Fin (n+1)) :
    x * word y e ∈ powers L b y (m+n) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    let f (t : Fin s) : Fin (m+n+1) :=
      ⟨(j t).val+(e t).val, by have := (j t).isLt; have := (e t).isLt; omega⟩
    refine Submodule.subset_span ⟨⟨i,f⟩,?_⟩
    simp [word,f,pow_add,Finset.prod_mul_distrib,mul_assoc]
  | zero => simp
  | add x y _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

private lemma powers_step {S : Set K} (h : ∀ a ∈ S, ∀ i, a * b i ∈ powers L b y m) :
    Submodule.span L S * powers L b y n ≤ powers L b y (m+n) := by
  unfold powers
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,_,⟨⟨i,j⟩,rfl⟩,rfl⟩
  change z * (b i * word y j) ∈ _
  rw [← mul_assoc]
  exact powers_mul (h z hz i) j

private lemma powers_cover (A : Subalgebra L K) [Algebra.FiniteType L A] {D : ℕ}
    (hd : Algebra.trdeg L K ≤ D) :
    ∃ (r s : ℕ) (b : Fin r → K) (y : Fin s → K), s ≤ D ∧
      (∀ i, b i ∈ A) ∧ ∀ z ∈ A, ∃ m, z ∈ powers L b y m := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg L A
  let f := A.val.comp g
  have hi : Function.Injective f := Subtype.val_injective.comp hg
  have hc := ((MvPolynomial.algebraicIndependent_X (Fin s) L).map' hi).lift_cardinalMk_le_trdeg
  have hs : s ≤ D := by
    have h := hc.trans (Cardinal.lift_le.mpr hd)
    simpa using h
  let y (i : Fin s) := f (MvPolynomial.X i)
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) L) A := hf
  obtain ⟨r,b,hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) L) (M := A)
  let B := fun i => A.val (b i)
  refine ⟨r,s,B,y,hs,fun i => (b i).property,fun z hz => ?_⟩
  have hp (i : Fin r) (p : MvPolynomial (Fin s) L) : ∃ n, f p * B i ∈ powers L B y n := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hu : B i ∈ powers L B y 0 := Submodule.subset_span ⟨(i,fun _ => 0),by simp [word]⟩
      rw [show f (MvPolynomial.C a) = algebraMap L K a from f.commutes a, ← Algebra.smul_def]
      exact ⟨_, Submodule.smul_mem _ a hu⟩
    | add p q h₁ h₂ =>
      obtain ⟨n,h₁⟩ := h₁
      obtain ⟨m,h₂⟩ := h₂
      rw [map_add,add_mul]
      exact ⟨max n m, Submodule.add_mem _ (powers_le (le_max_left _ _) h₁)
        (powers_le (le_max_right _ _) h₂)⟩
    | mul_X p j h =>
      obtain ⟨n,h⟩ := h
      let e (i : Fin s) : Fin (1+1) := if i = j then 1 else 0
      have he : word y e = f (MvPolynomial.X j) := by
        unfold word
        rw [Finset.prod_eq_single j]
        · simp [e,y]
        · intro i _ hij
          simp [e,hij]
        · simp
      rw [map_mul,mul_right_comm,← he]
      exact ⟨n+1,powers_mul h e⟩
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (show (⟨z,hz⟩ : A) ∈ Submodule.span (MvPolynomial (Fin s) L) (Set.range b) from
      hb.symm ▸ Submodule.mem_top)
  choose n hn using fun i => hp i (c i)
  have h : ∑ i, (f (c i) * B i) = z := by
    have h' := congrArg A.val he
    rw [map_sum] at h'
    exact h'
  refine ⟨Finset.univ.sup n,h ▸ ?_⟩
  exact Submodule.sum_mem _ fun i hi => powers_le (Finset.le_sup hi) (hn i)


theorem finrank_powers_le {A : Submodule L K} (ha : A.FG) {D : ℕ}
    (hd : Algebra.trdeg L K ≤ D) :
    ∃ r c d : ℕ, ∀ m : ℕ, Module.finrank L (A^m : Submodule L K) ≤ r*(m*c+d+1)^D := by
  obtain ⟨S,hs,rfl⟩ := Submodule.fg_def.mp ha
  let A := Algebra.adjoin L S
  have : Algebra.FiniteType L A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨r,s,b,y,hsD,hb,h⟩ := powers_cover A hd
  have := hs.fintype
  obtain ⟨d,h₁⟩ := h 1 (one_mem _)
  choose t ht using fun i : S × Fin r => h (i.1.val * b i.2)
    (mul_mem (Algebra.subset_adjoin i.1.property) (hb _))
  let c := Finset.univ.sup t
  have hc (s : K) (hs : s ∈ S) (i : Fin r) : s * b i ∈ powers L b y c :=
    powers_le (Finset.le_sup (f := t) (Finset.mem_univ (⟨s,hs⟩,i))) (ht _)
  have hh (m : ℕ) : (Submodule.span L S)^m ≤ powers L b y (m*c+d) := by
    induction m with
    | zero => simpa only [zero_mul,zero_add,pow_zero,Submodule.one_le] using h₁
    | succ m ih =>
      rw [pow_succ',show (m+1)*c+d = c+(m*c+d) by ring]
      exact Submodule.mul_le.mpr fun x hx z hz =>
        powers_step hc (Submodule.mul_mem_mul hx (ih hz))
  refine ⟨r,c,d,fun m => ?_⟩
  let n := m*c+d
  have ha : Module.Finite L (powers L b y n) := Module.Finite.span_of_finite L (Set.finite_range _)
  apply le_trans (Submodule.finrank_mono (hh m))
  apply le_trans (finrank_range_le_card (R := L)
    (fun i : Fin r × (Fin s → Fin (n+1)) => b i.1 * word y i.2))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by omega) hsD)

lemma independent_words (h : AlgebraicIndependent L y) (n : ℕ) :
    LinearIndependent L (word (n := n) y) := by
  let e : (Fin s → Fin (n+1)) → (Fin s →₀ ℕ) := fun a =>
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have he : Function.Injective e := by
    intro a b h
    funext i
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  let v := MvPolynomial.basisMonomials (Fin s) L
  have hl := (v.linearIndependent.comp e he).map' (MvPolynomial.aeval (R := L) y).toLinearMap
    (LinearMap.ker_eq_bot.mpr h)
  convert hl using 1
  funext z
  change _ = MvPolynomial.aeval y (MvPolynomial.monomial (e z) (1 : L))
  rw [MvPolynomial.aeval_monomial,map_one,one_mul,Finsupp.prod_fintype (e z) _
    (fun _ => pow_zero _)]
  rfl

end BCHM.Session1.Series
