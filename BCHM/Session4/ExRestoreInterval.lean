module

public import BCHM.ExceptionalSteps
import BCHM.Session4.ExGraph

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

def LostPrime (φ : BirationalContraction π) (E : Prime φ.W) : Prop :=
  ¬ Exceptional φ.a E ∧ Exceptional φ.b E

/-- On a fixed graph starting with positive coefficients at the lost
source primes, stop at the first simultaneous zero or the lower endpoint. -/
theorem firstLostPrimeZero (φ : BirationalContraction π) (A F : Divisor φ.W) (s t : ℝ)
    (hst : s < t) (ht : ∀ E, LostPrime φ E → 0 < (A+t • F) E) :
    ∃ w ∈ Set.Ico s t, (∀ E, LostPrime φ E → 0 ≤ (A+w • F) E) ∧
      (∀ u ∈ Set.Ioc w t, ∀ E, LostPrime φ E → 0 < (A+u • F) E) ∧
      (w = s ∨ ∃ E, LostPrime φ E ∧ (A+w • F) E = 0) := by
  let I := (A+t • F).support.filter (LostPrime φ)
  have hmem (E : Prime φ.W) (hE : LostPrime φ E) : E ∈ I :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (ht E hE).ne',hE⟩
  let a (E : I) := A E.val
  let b (E : I) := F E.val
  have hcoef (u : ℝ) (E : I) : (A+u • F) E.val = a E+u*b E := by
    simp only [a,b,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have hpos (E : I) : 0 < a E+t*b E := (hcoef t E) ▸ ht E.val (Finset.mem_filter.mp E.property).2
  obtain ⟨w,hw,h₀,h₁,h₂⟩ := ExceptionalSteps.firstZero a b s t hst hpos
  refine ⟨w,hw,fun E hE => ?_,fun u hu E hE => ?_,?_⟩
  · exact (hcoef w ⟨E,hmem E hE⟩).symm ▸ h₀ ⟨E,hmem E hE⟩
  · exact (hcoef u ⟨E,hmem E hE⟩).symm ▸ h₁ u hu ⟨E,hmem E hE⟩
  · rcases h₂ with h₂ | ⟨E,h₂⟩
    · exact Or.inl h₂
    · exact Or.inr ⟨E.val,(Finset.mem_filter.mp E.property).2,(hcoef w E).trans h₂⟩

/-- At a zero hit from above, an effective transformed scaling divisor
implies that the restored source prime has positive scaling support. -/
theorem restoredPrimeAtGraphZero [IsAlgClosed k] (φ : BirationalContraction π)
    (hx : IsNormal X.S) (hy : QFactorial φ.Y) (C : Divisor X) (hC : RCartier C)
    {A F : Divisor φ.W} (hF : GraphDifference φ C F) (hCeff : 0 ≤ C) {s t : ℝ} (hst : s < t)
    (E : Prime φ.W) (P : Prime X) (hP : φ.a.f E.val = P.val)
    (hs : (A+s • F) E = 0) (ht : 0 < (A+t • F) E) : P ∈ C.support := by
  obtain ⟨G,M,N,hG,hM,hN,rfl⟩ := hF
  have hGeff : 0 ≤ G := by
    intro Q
    obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
    let Q₀ : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (hJ.symm ▸ Q.property)⟩
    rw [hG J Q₀ Q rfl hJ]
    exact hCeff Q₀
  have hN' : 0 ≤ N := effectivePullback φ.b φ.normal φ.normalW G N
    (realCartierOfFactorial hy G) hGeff hN
  have hm := hM.pushesTo hx φ.normalW P E hP
  have hcoeff (u : ℝ) : (A+u • (M-N)) E = A E+u*(C P-N E) := by
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul,hm]
  exact ExceptionalSteps.restoredPrime C P (A E) (N E) s t (hN' E) hst
    ((hcoeff s).symm.trans hs) ((hcoeff t) ▸ ht)

/-- Finite incidence of restored primes rules out an infinite sequence of
restarts with a strictly positive comparison before each restoration. -/
theorem noInfiniteRestarts [IsAlgClosed k] (hπ : ProjectiveOver π) (D C H : Divisor X)
    (u v : ℕ → ℝ) (P : ℕ → Prime X) (hMono : Antitone u)
    (hInterval : ∀ i, u (i+1) < v i ∧ v i < u i)
    (hSupport : ∀ i, P i ∈ C.support)
    (hAvoid : ∀ i, Avoidable π (D+u (i+1) • C) H (P i))
    (hStrict : ∀ i, ¬ Avoidable π (D+v i • C) H (P i)) : False := by
  apply ExceptionalSteps.finiteRestorations C P hSupport
  intro i j hij heq
  have hRight : v j < u (i+1) := (hInterval j).2.trans_le (hMono (Nat.succ_le_of_lt hij))
  have hOld : Avoidable π (D+u (i+1) • C) H (P j) := heq ▸ hAvoid i
  exact hStrict j (ExceptionalSteps.avoidBetween hπ D C H (P j)
    (u (j+1)) (v j) (u (i+1)) (hInterval j).1 hRight (hAvoid j) hOld)

/-- If every nonterminal state has a genuine restoration successor, a
finite-support scaling argument gives a terminal state. -/
theorem terminalOfRestarts [IsAlgClosed k] (hπ : ProjectiveOver π) (D C H : Divisor X)
    {S : Type*} (u : S → ℝ) (terminal : S → Prop) (s₀ : S)
    (next : ∀ s, ¬ terminal s → ∃ (t : S) (v : ℝ) (P : Prime X),
      u t < v ∧ v < u s ∧ P ∈ C.support ∧
      Avoidable π (D+u t • C) H P ∧ ¬ Avoidable π (D+v • C) H P) : ∃ s, terminal s := by
  by_contra! hn
  choose F v P ht₀ ht₁ hs ha hp using fun s => next s (hn s)
  let s : ℕ → S := Nat.rec s₀ (fun _ x => F x)
  exact noInfiniteRestarts hπ D C H (u ∘ s) (v ∘ s) (P ∘ s)
    (antitone_nat_of_succ_le fun i => ((ht₀ (s i)).trans (ht₁ (s i))).le)
    (fun i => ⟨ht₀ (s i),ht₁ (s i)⟩) (fun i => hs (s i))
    (fun i => ha (s i)) (fun i => hp (s i))

end BCHM.Session4
end
end
