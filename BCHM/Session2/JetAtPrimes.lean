module

public import BCHM.Session2.Sections
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The jet condition off the distinguished prime only needs checking at
non-DVR stalks. Even these stalks matter only on overlaps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}

private theorem differenceAtPrime (D : Divisor X) {x : X.S} {a b : X.F}
    (ha : Local D x a) (hb : Local D x b) (h : a - b ≠ 0)
    (Q : Prime X) (hq : Q.val ⤳ x) (hd : IsDiscreteValuationRing (X.S.presheaf.stalk Q.val)) :
    0 ≤ (ord Q (a - b) : ℝ) + D Q := by
  rcases ha with rfl | ha
  · rw [zero_sub] at h ⊢
    simpa only [ord,Scheme.ord_neg] using
      (hb.resolve_left (neg_ne_zero.mp h) Q hq)
  rcases hb with rfl | hb
  · simpa only [sub_zero] using ha Q hq
  rw [sub_eq_add_neg] at h ⊢
  have hm := Scheme.ord_add (x := Q.val) h
  rw [Scheme.ord_neg] at hm
  have h₁ := ha Q hq
  have h₂ := hb Q hq
  unfold ord at h₁ h₂ ⊢
  rcases min_le_iff.mp hm with hm | hm
  · exact h₁.trans (add_le_add (Int.cast_le.mpr hm) le_rfl)
  · exact h₂.trans (add_le_add (Int.cast_le.mpr hm) le_rfl)

/-- With the test at E given, the only remaining inequalities are those
at singular height-one points on overlaps away from E. -/
theorem jet_iff_at_singular_primes (U : BigOpen X r) (P : Divisor X) (E : Prime X)
    (m L : ℕ) (f : Fin r → X.F) (hf : ∀ i, IsSection P (U.V i).1 m (f i))
    (h : ∀ i j, E.val ∈ (U.V i).1 → E.val ∈ (U.V j).1 →
      Local (m • P - L • E.divisor) E.val (f i - f j)) :
    Jet U P E m L f ↔
      ∀ i j, f i - f j ≠ 0 → ∀ Q : Prime X, E ≠ Q →
        Q.val ∈ (U.V i).1 → Q.val ∈ (U.V j).1 →
        ¬ IsDiscreteValuationRing (X.S.presheaf.stalk Q.val) →
        0 ≤ (ord Q (f i - f j) : ℝ) + (m • P) Q := by
  constructor
  · intro hj i j hn Q he hi hj' _
    have hq := (hj.2 i j Q.val hi hj').resolve_left hn Q (specializes_refl _)
    simpa [Prime.divisor,he] using hq
  intro extra
  refine ⟨hf,fun i j x hi hj => ?_⟩
  by_cases hn : f i - f j = 0
  · exact .inl hn
  refine .inr fun Q hQ => ?_
  have hu := hQ.mem_open (U.V i).1.isOpen hi
  have hv := hQ.mem_open (U.V j).1.isOpen hj
  by_cases he : E = Q
  · subst Q
    exact (h i j hu hv).resolve_left hn E (specializes_refl _)
  have hq : 0 ≤ (ord Q (f i - f j) : ℝ) + (m • P) Q := by
    by_cases hd : IsDiscreteValuationRing (X.S.presheaf.stalk Q.val)
    · exact differenceAtPrime _ (sectionOn.mp (hf i) x hi) (sectionOn.mp (hf j) x hj) hn Q hQ hd
    exact extra i j hn Q he hu hv hd
  simpa [Prime.divisor,he] using hq

theorem transferToJetInCodimensionOne (U : BigOpen X r) (P : Divisor X) (E : Prime X)
    (m L : ℕ) (f : Fin r → X.F) (hf : ∀ i, IsSection P (U.V i).1 m (f i))
    (h : ∀ i j, E.val ∈ (U.V i).1 → E.val ∈ (U.V j).1 →
      Local (m • P - L • E.divisor) E.val (f i - f j))
    (hd : ∀ i j, i ≠ j → ∀ Q : Prime X, E ≠ Q →
      Q.val ∈ (U.V i).1 → Q.val ∈ (U.V j).1 →
      IsDiscreteValuationRing (X.S.presheaf.stalk Q.val)) :
    Jet U P E m L f := by
  apply (jet_iff_at_singular_primes U P E m L f hf h).2
  intro i j hn Q he hi hj hs
  exact (hs (hd i j (fun e => hn (sub_eq_zero.mpr (congrArg f e))) Q he hi hj)).elim

end BCHM.Comparison
end
