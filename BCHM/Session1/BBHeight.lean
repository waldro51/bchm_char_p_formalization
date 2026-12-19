module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A family defined by fewer local equations than parameters has a
positive dimensional component through the given point. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BB
open MvPolynomial
variable {k : Type u} [Field k] {ι : Type} [Fintype ι] (z : ι → k)

/-- Successively specialize the variables in a finite set to obtain
a chain of distinct prime ideals up to the evaluation kernel. -/
private theorem heightEval : (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (eval z)).height := by
  let f := fun s : Finset ι => eval₂Hom (C : k →+* MvPolynomial ι k)
    (fun i => if i ∈ s then C (z i) else X i)
  have hle (s : Finset ι) : RingHom.ker (f s) ≤ RingHom.ker (eval z) := by
    have he : (eval z).comp (f s) = eval z := by
      ext i <;> simp [f, apply_ite (eval z)]
    intro P hP
    rw [RingHom.mem_ker, ← he, RingHom.comp_apply, RingHom.mem_ker.mp hP, map_zero]
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      RingHom.ker (f s) < RingHom.ker (f (insert i s)) := by
    constructor
    · have he : (f (insert i s)).comp (f s) = f (insert i s) := by
        ext x
        · simp [f]
        by_cases hx : x ∈ s <;> simp [f, hx]
      intro P hP
      rw [RingHom.mem_ker, ← he, RingHom.comp_apply, RingHom.mem_ker.mp hP, map_zero]
    · intro h
      have hm : X i - C (z i) ∈ RingHom.ker (f (insert i s)) := by
        rw [RingHom.mem_ker, map_sub]
        simp [f]
      have hh := RingHom.mem_ker.mp (h hm)
      rw [map_sub] at hh
      simp [f, hi] at hh
      have eq := congrArg (eval (fun j => z j + 1)) hh
      simp at eq
  have hs (s : Finset ι) : (s.card : ℕ∞) ≤ (RingHom.ker (f s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have : (RingHom.ker (f s)).IsPrime := RingHom.ker_isPrime _
      have : (RingHom.ker (f (insert i s))).IsPrime := RingHom.ker_isPrime _
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact le_trans (add_le_add_left ih _) (Ideal.height_add_one_le_of_lt_of_isPrime (hstep s i hi))
  exact (hs Finset.univ).trans (Ideal.height_mono (hle _))

theorem primeOfLocalEquations (I : Ideal (MvPolynomial ι k))
    (hi : I ≤ RingHom.ker (eval z)) {r : ℕ} (hr : r < Fintype.card ι)
    (g : MvPolynomial ι k) (f : Fin r → MvPolynomial ι k) (hg : eval z g ≠ 0)
    (hf : ∀ i, f i ∈ I) (hl : ∀ a ∈ I, g*a ∈ Ideal.span (Set.range f)) :
    ∃ P : Ideal (MvPolynomial ι k), P.IsPrime ∧ I ≤ P ∧ P < RingHom.ker (eval z) := by
  have : (RingHom.ker (eval z)).IsPrime := RingHom.ker_isPrime _
  have h : Ideal.span (Set.range f) ≤ I :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hf)
  obtain ⟨P,hP,hPz⟩ := Ideal.exists_minimalPrimes_le (h.trans hi)
  refine ⟨P, hP.isPrime, fun a ha => ?_, lt_of_le_of_ne hPz ?_⟩
  · exact (hP.isPrime.mem_or_mem (hP.le (hl a ha))).resolve_left
      (fun h' => hg (RingHom.mem_ker.mp (hPz h')))
  · intro e
    have hp := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) hP
    have hn : (Set.range f).ncard ≤ r := by
      simpa using (Set.ncard_image_le (f := f) Set.finite_univ)
    rw [e] at hp
    exact (not_lt_of_ge ((heightEval z).trans hp)) (by exact_mod_cast hn.trans_lt hr)

end BCHM.BB
