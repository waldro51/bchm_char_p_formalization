module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! Linear growth for the spaces of bounded degree polynomials in finitely
many elements of a field of transcendence degree at most one. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NV
variable (L : Type u) [Field L] {K : Type u} [Field K] [Algebra L K]

private def powers {r : ℕ} (b : Fin r → K) (y : K) (n : ℕ) :=
  Submodule.span L (Set.range fun i : Fin r × Fin (n+1) => b i.1 * y ^ i.2.val)

variable {L} {r : ℕ} {b : Fin r → K} {y x : K} {m n : ℕ}

private lemma powers_le (h : m ≤ n) : powers L b y m ≤ powers L b y n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨i,⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ h)⟩⟩,rfl⟩

private lemma powers_mul (h : x ∈ powers L b y m) (n : ℕ) :
    x * y^n ∈ powers L b y (m+n) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hz
    refine Submodule.subset_span ⟨⟨i,⟨j.val+n, by omega⟩⟩,?_⟩
    simp [pow_add,mul_assoc]
  | zero => simp
  | add x y _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

private lemma powers_step {S : Set K} (h : ∀ s ∈ S, ∀ i, s * b i ∈ powers L b y m) :
    Submodule.span L S * powers L b y n ≤ powers L b y (m+n) := by
  refine Submodule.mul_le.mpr fun z hz x hx => ?_
  induction hz using Submodule.span_induction with
  | mem z hz =>
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨i,j⟩,rfl⟩ := hw
      rw [← mul_assoc]
      exact powers_le (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) m) (powers_mul (h z hz i) _)
    | zero => simp
    | add w v _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a w _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
  | zero => simp
  | add w v _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul a w _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

private lemma powers_cover (A : Subalgebra L K) [Algebra.FiniteType L A]
    (hd : Algebra.trdeg L K ≤ 1) :
    ∃ (r : ℕ) (b : Fin r → K) (y : K), (∀ i, b i ∈ A) ∧ ∀ z ∈ A, ∃ m, z ∈ powers L b y m := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg L A
  let f := A.val.comp g
  have hi : Function.Injective f := Subtype.val_injective.comp hg
  have hc := ((MvPolynomial.algebraicIndependent_X (Fin s) L).map' hi).lift_cardinalMk_le_trdeg
  have hs : s ≤ 1 := by
    have h := hc.trans (Cardinal.lift_le.mpr hd)
    simpa using h
  obtain ⟨y,hy⟩ : ∃ y : K, ∀ i, f (MvPolynomial.X i) = y := by
    cases s with
    | zero => exact ⟨0,fun i => Fin.elim0 i⟩
    | succ s =>
      obtain rfl : s = 0 := by omega
      exact ⟨f (MvPolynomial.X 0),fun i => by rw [show i = 0 by omega]⟩
  let := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) L) A := hf
  obtain ⟨r,b,hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) L) (M := A)
  let B := fun i => A.val (b i)
  refine ⟨r,B,y,fun i => (b i).property,fun z hz => ?_⟩
  have hp (i : Fin r) (p : MvPolynomial (Fin s) L) : ∃ n, f p * B i ∈ powers L B y n := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hu : B i ∈ powers L B y 0 := Submodule.subset_span ⟨(i,0),by simp⟩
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
      rw [map_mul,hy,mul_right_comm]
      exact ⟨n+1, by simpa using powers_mul h 1⟩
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

lemma polynomialGrowth {S : Set K} (hs : S.Finite) (hd : Algebra.trdeg L K ≤ 1) :
    ∃ C : ℕ, ∀ (m : ℕ) (ι : Type) [Fintype ι] (z : ι → K), LinearIndependent L z →
      (∀ i, z i ∈ (Submodule.span L S) ^ m) → Fintype.card ι ≤ C * (m+1) := by
  let A := Algebra.adjoin L S
  have : Algebra.FiniteType L A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨r,b,y,hb,h⟩ := powers_cover A hd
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
  refine ⟨r * (c+d+1),fun m ι _ z hz hmem => ?_⟩
  let n := m*c+d
  let w : ι → powers L b y n := fun i => ⟨z i,hh m (hmem i)⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp
    (powers L b y n).subtype (show LinearIndependent L ((powers L b y n).subtype ∘ w) from hz)
  have ha : Module.Finite L (powers L b y n) := Module.Finite.span_of_finite L (Set.finite_range _)
  refine hw.fintype_card_le_finrank.trans ?_
  apply le_trans (finrank_range_le_card (R := L)
    (fun i : Fin r × Fin (n+1) => b i.1 * y ^ i.2.val))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold n
  rw [mul_add,mul_one,Nat.mul_comm m c,add_assoc (c*m)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

end BCHM.NV
