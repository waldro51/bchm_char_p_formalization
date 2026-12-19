module

public import BCHM.Session3.GStepsNormalizeFloor
public import BCHM.Session1.ThroughChar
import BCHM.Session1.SystemsMarkAdjunction
import BCHM.Session2.Lower
import BCHM.Induction
import BCHM.Session4.AdjointPush
import BCHM.Cone
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.OrdinaryMarks
open Graphs
open Session1 Session4
variable {k : Type u} [Field k] {X U : Variety k} {p n : ℕ}

/-- Adjunction identifies the two intersection numbers, independently of
the choice of compatible canonical representatives. -/
private lemma criticalAdjunction [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    (hx : QFactorial X) {K B : Divisor X} (h : Dlt K B)
    (E : Prime X) (he : B E = 1) (N : PrimeNormalization E)
    {γ : CurveClass N.T} {α : CurveClass X} (hα : α ∈ Cone π)
    (hpush : PushesClass N.ν γ α) :
    ∃ L Θ, LC L Θ ∧ γ (L+Θ) = α (K+B) := by
  let A := B-E.divisor
  have heq : E.divisor+A = B := by simp [A]
  have hb : A E = 0 := by simp [A,Prime.divisor,he]
  have hnn : 0 ≤ E.divisor := by
    intro P
    by_cases h : E = P <;> simp [Prime.divisor,h]
  have hle : E.divisor ≤ B := by
    intro P
    by_cases e : E = P
    · subst P; simp [Prime.divisor,he]
    simpa [Prime.divisor,e] using h.1.1 P
  have hplt := Comparison.Floors.plt hx h E.divisor hnn hle E
    (fun P hn => by simp [Prime.divisor,Ne.symm hn])
  obtain ⟨L,Θ,⟨_,K',⟨t,ht⟩,_,hres⟩,hlc,_⟩ :=
    Meeting.markedAdjunction hp K A (by rw [heq]; exact h.1) hplt hx (sub_nonneg.mpr hle) hb N
  have hn := h.1.2.1.1
  have hlin : RelLinEq π (K'+E.divisor+A) (K+B) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht π)).congrDiff (by rw [← heq]; abel)
  have hnum := numericalOfLinear π hπ hn _ _ hlin
  refine ⟨L,Θ,hlc,(hpush _ _ (restrictProper hn hres)).trans ?_⟩
  have h1 := realCartierOfFactorial hx (K'+E.divisor+A)
  have h2 := h.1.2.1.2.2
  exact cone_eq h1 h2 (fun C hv => degree_eq hn h1 h2 hnum hv) hα

/-- On a floor-negative ray only the normalization has to be in the
characteristic range. The dimension of the ambient space can equal p. -/
theorem criticalLength [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h5 : 5 < p) (hd : n ≤ p)
    (hn : topologicalKrullDim X.S = n) (hX : QFactorial X) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ C : Curve X, C.Vertical π ∧ C.Rational ∧ OnRay α C.cls ∧
      0 < -degree C (K+B) ∧ -degree C (K+B) ≤ 2*((n:ℝ)-1) := by
  have hx := h.1.2.1.1
  obtain ⟨S,hs,hneg⟩ := hf
  have hpos : 0 ≤ S.divisor := by
    intro P
    by_cases e : S = P <;> simp [Prime.divisor,e]
  obtain ⟨P,hP,hα⟩ := negativeSupport hx π hπ α he S.divisor
    (realCartierOfFactorial hX _) hpos hneg
  have hsp : S = P := by
    by_contra hne
    simp [Prime.divisor,hne] at hP
  subst P
  obtain ⟨N,hN,himage,hnd⟩ := normalizeFloor S
  have hν : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hN.1 hπ.1,by rw [Category.assoc,hπ.2,hN.2]⟩
  obtain ⟨γ,hγ,hpush⟩ := liftRay hx N.normal π hπ N.ν hN α he (by rw [himage]; exact hα)
  obtain ⟨L,Θ,hlc,hdeg⟩ := criticalAdjunction hp hπ hX h S hs N he.1 hpush
  obtain ⟨m,hm⟩ := dimensionNatural N.T
  have heq : n = m+1 := by
    have hdim : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 :=
      hn.symm.trans (hnd.trans (by rw [hm]))
    exact_mod_cast hdim
  have hmn : m < n := by omega
  have pr := byDimension p m hp (max_lt h5 (hmn.trans_le hd)) k m le_rfl
  have hu := (pr.rays _ hν hm L Θ hlc γ hγ (hdeg.trans_lt hnD)).1
  have hgen := pushLength hx N.normal hN h.1.2.1.2.2 hlc.2.1.2.2 he.1 hpush hnD hdeg.le hu
  rw [heq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact hgen

end BCHM.Bounded.OrdinaryMarks
end
