module

public import BCHM.Session3.GStepsCorrection
public import BCHM.Session3.GStepsFloorGap
import Mathlib.Tactic.Linarith

/-! Strict order inequality at the limit allows a rational dilution
arbitrarily near one before applying the single conductor lift. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}
    {c ρ : ℝ}

private theorem approximate {q d a m ε : ℝ} (hd : 0 < d) (hq : 0 < q)
    (h : q < a+d*m) (hε : 0 < ε) :
    ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 1-ε < (t:ℝ) ∧ 0 < u ∧
      |(u:ℝ)-d| < ε ∧ (u:ℝ) < d ∧ q < (t:ℝ)*(a+u*m) := by
  have hc : Continuous (fun z : ℝ => a+z*m) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have he : ∀ᶠ z in 𝓝 d, q < a+z*m := hc.continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn
    (max_lt hd (sub_lt_self d (lt_min hε hδ)))
  obtain ⟨h0,hnear⟩ := max_lt_iff.mp hu
  have hdist : |(u:ℝ)-d| < min ε δ := by rw [abs_of_neg (sub_neg.mpr hu')]; linarith
  have hs : q < a+u*m := hclose (y := (u:ℝ))
    (by rw [Real.dist_eq]; exact (lt_min_iff.mp hdist).2)
  have hp := hq.trans hs
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn
    (max_lt (sub_lt_self 1 hε) ((div_lt_iff₀ hp).mpr (by simpa using hs : q < 1*(a+u*m))))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ht
  refine ⟨t,u,Rat.cast_pos.mp ((div_pos hq hp).trans h2),by exact_mod_cast ht',
    h1,Rat.cast_pos.mp h0,(lt_min_iff.mp hdist).1,hu',?_⟩
  exact (div_lt_iff₀ hp).mp h2

/-- A single function suffices to close the weighted row. -/
def OneLift (Y : Chart T) (B : Marks Z) (I : Finset T.F) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t u : ℚ, 0 < t ∧ t < 1 ∧ 1-ε < (t:ℝ) ∧ 0 < u ∧
    |(u:ℝ)-c| < ε ∧ ∃ (n : ℕ) (g : Fin n → T.F) (D : Fin B.count → Divisor Y.Y)
      (G : Fin n → Divisor Y.Y) (f : T.F) (L : Divisor Y.Y) (b : ℚ),
      0 < n ∧ 0 < b ∧ (∀ i, Residual Y (B.f i) (D i)) ∧
      (∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) ∧
      f ∈ Y.C ∧ Y.v f < 0 ∧ Residual Y f L ∧
      (t:ℝ)*(B.val Y.v + (u:ℝ)*idealOrder I Y.v) + (b:ℝ)*Y.v f = Y.q ∧
      Along Y.K (Y.S.divisor +
        (t:ℝ) • ((∑ i, (B.e i:ℝ) • D i) + ((u:ℝ)/n) • ∑ i, G i) +
        (b:ℝ) • L) Y.S.locus true

theorem Prepared.close [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hc : FullComparison p V) (R : Prepared C V B I)
    (invert : ∀ D, 0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ Θ,
      IsDifferent C.N Y.K D C.R.K Θ → KltPair C.R.K Θ →
      Along Y.K (Y.S.divisor+D) Y.S.locus true)
    (ha : AdmitsAverages V.K.K R.Λ R.M)
    (hpos : 0 < c) (hord : (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v)
    (hs : TestSystems V.K.K R.Λ R.M (Fin.cons c (fun i => (weights B i:ℝ))) false) :
    OneLift Y B I c := by
  intro ε hε
  obtain ⟨t,u,ht,ht',h1,hu,h2,huc,hstrict⟩ := approximate hpos
    (Rat.cast_pos.mpr Y.slope.1) hord hε
  have hs' : TestSystems V.K.K R.Λ R.M
      (Fin.cons (u:ℝ) (fun i => (weights B i:ℝ))) false := by
    refine hs.decrease V.normal ?_
    intro i
    cases i using Fin.cases <;> simp [huc.le]
  obtain ⟨r,A,hr,hA,hk⟩ := samples_of_test R.pair (fun i => (weight_pos B i).le)
    (Rat.cast_pos.mpr hu) (Rat.cast_pos.mpr ht) (by exact_mod_cast ht' : (t:ℝ) < 1)
    R.fixed hs' ha
  choose g G J hg hv hr' hG hJ using fun i => R.lift _ (hA i).2
  obtain ⟨f,L,b,hb,hf,hv',hL,he,hplt⟩ := R.correct hp hc invert ht hu hr
    (fun i => ⟨hv i,hr' i⟩) hG hJ hk hstrict
  exact ⟨t,u,ht,ht',h1,hu,h2,r,g,R.D,G,f,L,b,hr,hb,R.residual,
    fun i => ⟨hg i,hv i,hr' i⟩,hf,hv',hL,he,hplt⟩

theorem balance_of_lower [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : InRange p T) (hn : topologicalKrullDim T.S = n)
    (B : Marks Z) (hc : 0 < c)
    (chart : ∀ Y : Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (snc : ∀ (X : Variety k), IsNormal X.S → ∀ (F : Divisor X) (R : Prime X),
      ∃ V : X.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x)
    (acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s)
    (bound : ∀ l < n, 0 < l → max 5 l < p → ∀ v : Fin B.count → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, SystemThreshold.{u} p l v s →
      s ≤ l ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    (average : ∀ (X : Variety k), topologicalKrullDim T.S = topologicalKrullDim X.S + 1 →
      ∀ L Θ : Divisor X, RationalPair L Θ → ∀ M : Fin (B.count+1) → Mark X,
        AdmitsAverages L Θ M)
    (compare : ∀ {d} (A : Setup k d), d < n → 2 ≤ d → InRange p A.X →
      ∃ U : Target A, FullComparison p U)
    (invert : ∀ (Y : Chart T), InRange p Y.Y → ∀ D,
      0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      IsDifferent N Y.K D L Θ → KltPair L Θ → Along Y.K (Y.S.divisor+D) Y.S.locus true) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (Y : Chart T) (I : Finset T.F) (t : ℚ),
      c-ρ < (t:ℝ) → MarkedPair Y B I t → 0 ≤ idealOrder I Y.v →
      B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      OneLift Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, OneLift Y B I d) := by
  obtain ⟨ρ,hρ,hρc,hgap⟩ := gap_below hp hd hn B hc acc
  refine ⟨ρ,hρ,hρc,fun Y I t ht h hm hle hord => ?_⟩
  have hy : InRange p Y.Y := ⟨hd.1,by rw [chart]; exact hd.2⟩
  have hsnc := snc Y.Y Y.data.2.1.1.2.1.1
  obtain ⟨C⟩ := chart_frame hp hy (hsnc _)
  have hj : C.n + 1 = n := by
    have hj := C.K.dim.symm.trans ((chart Y).trans hn)
    exact_mod_cast hj
  obtain ⟨V,hV⟩ := compare C.setup (by omega) C.lower hy
  obtain ⟨R,h0,hs⟩ := prepare hp hy hV hsnc h ((sub_pos.mpr hρc).trans ht) hle
  have hN : topologicalKrullDim T.S = topologicalKrullDim V.T.S + 1 := by
    rw [← chart Y,C.K.dim,V.K.dim,Nat.cast_add,Nat.cast_one]
  have hstep := improve hp hd hn B hc hρc hgap bound hN R.pair R.fractions h0 ht hs
  have ha := average V.T hN _ _ R.pair R.M
  have hi := fun D he hr hz Θ => invert Y hy D he hr hz C.N C.R.K Θ
  refine ⟨R.close hp hV hi ha hc hord hstep.1,fun hirr => ?_⟩
  obtain ⟨d,hd',hs'⟩ := hstep.2 hirr
  exact ⟨d,hd',R.close hp hV hi ha (hc.trans hd')
    (hord.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hd'.le hm) _)) hs'⟩

end BCHM.Graphs.SystemGap
end
