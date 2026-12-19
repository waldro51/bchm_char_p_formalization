module

public import BCHM.Session3.GStepsMarkedCofinal
public import BCHM.Session3.GStepsStrict

/-! The interval floor estimate and strict-row approximation for arbitrary
positive cutoffs. Their lower-dimensional inputs are stated explicitly,
so no threshold theorem is imported through the later flip construction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.MarkedTree
open SystemGap Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z Y X : Chart T} {B : Marks Z}
    {p n : ℕ} {I : Finset T.F} {c ρ : ℝ} {t : ℚ}

theorem close_rows (h : OneLift Y B I c) : CloseRows Y B I c := by
  intro ε hε
  obtain ⟨s,u,hs,hs',hnear,hu,hc,r,g,D,G,f,L,b,hr,hb,hD,hG,hf,hv,hL,he,ha⟩ := h ε hε
  refine ⟨s,u,hs,hs',hnear,hu,hc,r,1,g,fun _ => f,D,G,fun _ => L,b,hr,one_pos,hb,hD,hG,
    fun _ => ⟨hf,hv,hL⟩,?_,?_⟩
  · simpa only [Fin.sum_univ_one] using he
  · simpa only [Fin.sum_univ_one] using ha

theorem selected_nonnegative (h : Selected B X Y I t c ρ) : 0 ≤ idealOrder I Y.v := by
  let S := {s : ℝ | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ s = Y.v f}
  change 0 ≤ sInf S
  rcases S.eq_empty_or_nonempty with e|hne
  · rw [e,Real.sInf_empty]
  refine le_csInf hne ?_
  rintro _ ⟨f,hf,hf',rfl⟩
  exact (h.2.1.2.2.2.1 f (h.2.2.2.1.1 hf) hf').le

structure Lower (p n : ℕ) (B : Marks Z) : Prop where
  chart : ∀ Y : Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S
  snc : ∀ (X : Variety k), IsNormal X.S → ∀ (F : Divisor X) (R : Prime X),
      ∃ V : X.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x
  acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s
  bound : ∀ l < n, 0 < l → max 5 l < p → ∀ v : Fin B.count → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, SystemThreshold.{u} p l v s →
      s ≤ l ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ))
  average : ∀ (X : Variety k), topologicalKrullDim T.S = topologicalKrullDim X.S + 1 →
      ∀ L Θ : Divisor X, RationalPair L Θ → ∀ M : Fin (B.count+1) → Mark X,
        AdmitsAverages L Θ M
  compare : ∀ {d} (A : Setup k d), d < n → 2 ≤ d → InRange p A.X →
      ∃ U : Target A, FullComparison p U
  invert : ∀ (Y : Chart T), InRange p Y.Y → ∀ D,
      0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      IsDifferent N Y.K D L Θ → KltPair L Θ → Along Y.K (Y.S.divisor+D) Y.S.locus true

variable [IsAlgClosed k] [CharP k p]

theorem Lower.floor (H : Lower p n B) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      ∀ d, 0 < d → d ≤ c → FloorTest Y B I d := by
  obtain ⟨ρ,hρ,hρc,h⟩ := floor_gap_of_lower hp hd hn B hc H.chart H.snc H.acc H.average
  refine ⟨ρ,hρ,hρc,?_⟩
  rintro X Y I t ⟨_,_,_,_,ht,_,hp,_⟩
  exact h Y I t ht hp

theorem Lower.balance (H : Lower p n B) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      CloseRows Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, CloseRows Y B I d) := by
  obtain ⟨ρ,hρ,hρc,h⟩ := balance_of_lower hp hd hn B hc H.chart H.snc H.acc H.bound H.average
    H.compare H.invert
  refine ⟨ρ,hρ,hρc,fun X Y I t hs hq => ?_⟩
  have hm := selected_nonnegative hs
  obtain ⟨_,_,_,_,ht,_,hp,hle⟩ := hs
  obtain ⟨h1,h2⟩ := h Y I t ht hp hm hle hq
  refine ⟨close_rows h1,fun hirr => ?_⟩
  obtain ⟨d,hd',h'⟩ := h2 hirr
  exact ⟨d,hd',close_rows h'⟩

end BCHM.Graphs.MarkedTree
end
