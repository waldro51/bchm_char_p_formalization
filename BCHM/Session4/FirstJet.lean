module

public import BCHM.Session4.AffineBertini
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Height

@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4
variable {k R A : Type u} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
  [Algebra k R] [Algebra.FiniteType k R] [CommRing A] [IsLocalRing A]
  [IsDomain A] [IsNoetherianRing A] [Algebra R A]

theorem jetConditionProper {S : Set R} {m : Ideal R} [m.IsPrime]
    (h : Ideal.span S = m) (hh : 2 ≤ m.height)
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra R A] [IsLocalization.AtPrime A m] :
    ∃ x ∈ S, algebraMap R A x ∉ maximalIdeal A ^ 2 := by
  by_contra! he
  have hle : maximalIdeal A ≤ maximalIdeal A • maximalIdeal A := by
    rw [Ideal.smul_eq_mul,← pow_two]
    conv_lhs => rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m A,← h,Ideal.map_span]
    rw [Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact he x hx
  have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) (maximalIdeal A)
    (IsNoetherian.noetherian _) hle (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  have hz : m = ⊥ := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal A m,hb]
    exact Ideal.comap_bot_of_injective (algebraMap R A) (IsLocalization.injective A m.primeCompl_le_nonZeroDivisors)
  rw [hz,Ideal.height_bot] at hh
  exact (by decide : ¬ (2 : ℕ∞) ≤ 0) hh

/-- The selected member avoids both the square of the maximal ideal at
the marked point and the given finitely many proper linear subspaces. -/
theorem selectWithJet {S : Set R} (hS : S.Finite) {e a b : R}
    (heS : e ∈ S) (haeS : a * e ∈ S) (hbeS : b * e ∈ S)
    (r : Ideal R) (hr : r ∈ (Ideal.span {a,b}).minimalPrimes)
    (her : e ∉ r) (hr2 : r.height = 2)
    (m : Ideal R) [hm : m.IsMaximal] (h : Ideal.span S = m) (hh : 2 ≤ m.height)
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra R A] [IsLocalization.AtPrime A m]
    {ι : Type*} [Fintype ι] (P : ι → Submodule k (Submodule.span k S))
    (hP : ∀ i, P i ≠ ⊤) :
    ∃ f : Submodule.span k S, (∀ i, f ∉ P i) ∧ f.val ∈ m ∧
      algebraMap R A f.val ∉ maximalIdeal A ^ 2 ∧
      IsIrreducible (PrimeSpectrum.zeroLocus {f.val}) := by
  have hcodim (q : Ideal R) (hq : q.IsPrime) (hle : Ideal.span S ≤ q) : 2 ≤ q.height := by
    rw [h] at hle
    rwa [← hm.eq_of_le hq.ne_top hle]
  let V := Submodule.span k S
  let J := ((maximalIdeal A ^ 2 : Ideal A).comap (algebraMap R A)).restrictScalars k
  let Q : Option ι → Submodule k V := fun i => Option.elim i (J.comap V.subtype) P
  have hQ (i : Option ι) : Q i ≠ ⊤ := by
    cases i with
    | some i => exact hP i
    | none =>
      obtain ⟨x,hx,hx'⟩ := jetConditionProper h hh A
      intro ht
      exact hx' (show (⟨x,Submodule.subset_span hx⟩ : V) ∈ Q none by rw [ht]; trivial)
  obtain ⟨f,hf,hi⟩ := affineBertiniMemberAvoids S hS heS haeS hbeS r hr her hr2 hcodim Q hQ
  have hle : V ≤ m.restrictScalars k :=
    Submodule.span_le.mpr fun _ hx => show _ ∈ m by rw [← h]; exact Ideal.subset_span hx
  exact ⟨f,fun i => hf (some i),hle f.property,hf none,hi⟩

end BCHM.Session4
end
