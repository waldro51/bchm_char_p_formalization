module

public import BCHM.Session3.GStepsNormalizeFloor
public import BCHM.Types.Induction
import BCHM.Cone
import BCHM.Adjunction
import Mathlib.Tactic.Abel

/-! Length on a negative floor via the cone theorem on its normalization.
The dimension parameter in the induction step is strictly smaller. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4
variable {k : Type u} [Field k] {X U : Variety k} {p n : ℕ}

/-- Adjunction identifies the two intersection numbers, independently of
the choice of compatible canonical representatives. -/
private lemma floor_adjunction [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : InRange p X) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
    (hx : QFactorial X) {K B : Divisor X} (h : Dlt K B)
    (E : Prime X) (he : B E = 1) (N : PrimeNormalization E)
    {γ : CurveClass N.T} {α : CurveClass X} (hα : α ∈ Cone π)
    (hpush : PushesClass N.ν γ α) :
    ∃ L Θ, LC L Θ ∧ γ (L+Θ) = α (K+B) := by
  let A := B-E.divisor
  have heq : E.divisor+A = B := by simp [A]
  have hb : A E = 0 := by simp [A,Prime.divisor,he]
  obtain ⟨L,Θ,⟨_,K',⟨t,ht⟩,_,hres⟩,hlc⟩ :=
    lcAdjunction hp hd K A (by rw [heq]; exact h.1) hb N
  have hn := h.1.2.1.1
  have hlin : RelLinEq π (K'+E.divisor+A) (K+B) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht π)).congrDiff (by rw [← heq]; abel)
  have hnum := numericalOfLinear π hπ hn _ _ hlin
  refine ⟨L,Θ,hlc,(hpush _ _ (restrictProper hn hres)).trans ?_⟩
  have h1 := realCartierOfFactorial hx (K'+E.divisor+A)
  have h2 := h.1.2.1.2.2
  exact cone_eq h1 h2 (fun C hv => degree_eq hn h1 h2 hnum hv) hα

theorem floorLengthOfLower [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hX : QFactorial X) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0)
    (ih : ∀ {T : Variety k} {v : T.S ⟶ U.S} {m : ℕ}, m < n → InRange p T →
      ProjectiveOver v → topologicalKrullDim T.S = m → ∀ L Θ : Divisor T, LC L Θ →
      ∀ γ : CurveClass T, Extremal v γ → γ (L+Θ) < 0 → RationalGenerator v (L+Θ) m γ) :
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
  obtain ⟨L,Θ,hlc,hdeg⟩ := floor_adjunction hp hd hπ hX h S hs N he.1 hpush
  obtain ⟨m,hm⟩ := dimensionNatural N.T
  have heq : n = m+1 := by
    have hdim : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 :=
      hn.symm.trans (hnd.trans (by rw [hm]))
    exact_mod_cast hdim
  have hmn : m < n := by omega
  have hrN : InRange p N.T := ⟨hd.1,by
    rw [hm]; exact (show (m : WithBot ℕ∞) < n by exact_mod_cast hmn).trans (hn.symm.trans_lt hd.2)⟩
  have hu := ih hmn hrN hν hm L Θ hlc γ hγ (hdeg.trans_lt hnD)
  have hgen := pushLength hx N.normal hN h.1.2.1.2.2 hlc.2.1.2.2 he.1 hpush hnD hdeg.le hu
  rw [heq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact hgen

/-- The induction hypothesis is used on the normalization only. -/
theorem floorLengthOfThrough [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (hX : QFactorial X) (π : X.S ⟶ U.S)
    (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ C : Curve X, C.Vertical π ∧ C.Rational ∧ OnRay α C.cls ∧
      0 < -degree C (K+B) ∧ -degree C (K+B) ≤ 2*((n:ℝ)-1) := by
  apply floorLengthOfLower hp hd hn hX π hπ K B h α he hf hnD
  intro T v m hmn _ hv hm L Θ hlc γ hγ hneg
  exact ((ih k m (by omega)).rays v hv hm L Θ hlc γ hγ hneg).1

end BCHM.Graphs
end
