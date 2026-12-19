module

public import BCHM.Session1.CriticalTreeAdjunction
public import BCHM.Session3.GenericTreeLower
import all BCHM.Session3.GStepsMarkedReduction
import all BCHM.Session3.GStepsFloorGap
import all BCHM.Session3.GStepsStrict
import all BCHM.Session3.GStepsLeadingPrefix
import all BCHM.Session3.GenericTreeGap
import all BCHM.Session3.GenericTreePrefix
import BCHM.Session3.GStepsMarkedCofinal
import BCHM.Session3.GStepsNormalized
import Mathlib.Tactic.Linarith
import BCHM.Session3.GStepsCorrection
import BCHM.Session3.GStepsLeadingRows
import BCHM.Session3.GStepsRows
import BCHM.Session3.GStepsBalanced
import BCHM.Session3.GenericTreeCofinal
import BCHM.Session3.GenericTreeOrder
import BCHM.Session3.GenericRows
import BCHM.Session3.GenericMarked
import BCHM.Session3.GenericStrict

/-! The interval and strict-prefix arguments use ACC only in the
dimension of a normalized divisor. Inversion and comparison have to allow
the ambient variety to have dimension p. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.MarkedTree
open SystemGap BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z Y X : Chart T} {B : Marks Z}
    {p n : ℕ} {I : Finset T.F} {c ρ : ℝ} {t : ℚ}

structure Lower_through_char (p n : ℕ) (B : Marks Z) : Prop where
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
  compare : ∀ {d} (A : Setup k d), d < n → 2 ≤ d → ThroughChar p A.X →
      ∃ U : Target A, FullComparison p U
  invert : ∀ (Y : Chart T), ThroughChar p Y.Y → ∀ D,
      0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      IsDifferent N Y.K D L Θ → KltPair L Θ → Along Y.K (Y.S.divisor+D) Y.S.locus true

variable [IsAlgClosed k] [CharP k p]
end BCHM.Graphs.MarkedTree
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Session4
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}
    {n p l : ℕ} {w : Fin n → ℝ} {c t : ℝ}

theorem gap_below_through_char (hp : p.Prime) (hd : ThroughChar p T)
    (hn : topologicalKrullDim T.S = n) (B : Marks Z) (hc : 0 < c)
    (acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ l, l+1 = n → ∀ s,
      SystemThreshold.{u} p l (fun i => (weights B i:ℝ)) s → c-ρ < s → c ≤ s := by
  have hn' : n ≤ p := hd.bound hn
  let S := {s : ℝ | SystemThreshold.{u} p (n-1) (fun i => (weights B i:ℝ)) s}
  have hacc (s : ℕ → ℝ) (hs : ∀ j, s j ∈ S) : ¬ StrictMono s := by
    by_cases h : n-1 = 0
    · have h0 : SystemThreshold.{u} p (n-1) _ _ := hs 0
      rw [h] at h0
      exact (no_threshold_dim_zero _ h0).elim
    exact acc (n-1) (by omega) (by omega) (max_lt hd.1 (by omega))
      (fun _ i => (weights B i:ℝ)) (fun j i => by exact_mod_cast weight_pos B i)
      (fun _ => monotone_const) s hs
  obtain ⟨ρ,hρ,hρc,hgap⟩ := acc_gap hc hacc
  refine ⟨ρ,hρ,hρc,fun l hl s hs => hgap _ ?_⟩
  change SystemThreshold.{u} p (n-1) _ _
  rwa [show n-1 = l by omega]

theorem improve_through_char [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : ThroughChar p T) (hn : topologicalKrullDim T.S = n)
    (B : Marks Z) (hc : 0 < c) {ρ : ℝ} (hρ : ρ < c)
    (hgap : ∀ l, l+1 = n → ∀ s, SystemThreshold.{u} p l
      (fun i => (weights B i:ℝ)) s → c-ρ < s → c ≤ s)
    (bound : ∀ l < n, 0 < l → max 5 l < p → ∀ v : Fin B.count → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, SystemThreshold.{u} p l v s →
      s ≤ l ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    {X : Variety k} {L Θ : Divisor X} {M : Fin (B.count+1) → Mark X}
    (hX : topologicalKrullDim T.S = topologicalKrullDim X.S + 1)
    (h : RationalPair L Θ) (hf : Fractions Θ (L+Θ) (fun i => (M i).G))
    (h0 : TestSystems L Θ M (Fin.cons 0 (fun i => (weights B i:ℝ))) true)
    (ht : c-ρ < t)
    (hs : TestSystems L Θ M (Fin.cons t (fun i => (weights B i:ℝ))) false) :
    TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false ∧
      ((¬∃ r : ℚ, c = r) → ∃ d > c, TestSystems L Θ M
        (Fin.cons d (fun i => (weights B i:ℝ))) false) := by
  obtain ⟨l,hl⟩ := dimensionNatural X
  have hn' : n ≤ p := hd.bound hn
  have he : l+1 = n := by rw [hn,hl] at hX; exact_mod_cast hX.symm
  refine raise hc hρ (hgap l he) ?_ hl h hf h0 ht hs
  intro s hs
  rcases Nat.eq_zero_or_pos l with rfl|hl'
  · exact (no_threshold_dim_zero _ hs).elim
  exact (bound l (by omega) hl' (max_lt hd.1 (by omega))
    (fun i => (weights B i:ℝ)) (fun i => by exact_mod_cast (weight_pos B i).le)
    s hs).2 (fun i => ⟨_,rfl⟩)

theorem floor_gap_of_lower_through_char [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : ThroughChar p T) (hn : topologicalKrullDim T.S = n)
    (B : Marks Z) (hc : 0 < c)
    (chart : ∀ Y : Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (snc : ∀ (X : Variety k), IsNormal X.S → ∀ (F : Divisor X) (R : Prime X),
      ∃ V : X.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x)
    (acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s)
    (average : ∀ (X : Variety k), topologicalKrullDim T.S = topologicalKrullDim X.S + 1 →
      ∀ L Θ : Divisor X, RationalPair L Θ → ∀ M : Fin (B.count+1) → Mark X,
        AdmitsAverages L Θ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (Y : Chart T) (I : Finset T.F) (t : ℚ),
      c-ρ < (t:ℝ) → MarkedPair Y B I t → ∀ d, 0 < d → d ≤ c → FloorTest Y B I d := by
  obtain ⟨ρ,hρ,hρc,hgap⟩ := gap_below_through_char hp hd hn B hc acc
  refine ⟨ρ,hρ,hρc,fun Y I t ht h d hd' hdc => ?_⟩
  have hy : ThroughChar p Y.Y := ⟨hd.1,by rw [chart]; exact hd.2⟩
  obtain ⟨N,L,Θ,M,hN,hL,hf,h0,hs,hback⟩ := normalized_test_through_char hp hy
    (snc Y.Y Y.data.2.1.1.2.1.1) h ((sub_pos.mpr hρc).trans ht)
  rw [chart] at hN
  obtain ⟨l,hl⟩ := dimensionNatural N.T
  have he : l+1 = n := by rw [hn,hl] at hN; exact_mod_cast hN.symm
  have hi : TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false := by
    by_contra hfail
    obtain ⟨s,hst,hmax⟩ := maximum hL h0 ((sub_pos.mpr hρc).trans ht) hs ⟨c,hc.le,hfail⟩
    have hs' : SystemThreshold.{u} p l (fun i => (weights B i:ℝ)) s :=
      ⟨k,inferInstance,inferInstance,inferInstance,N.T,L,Θ,M,hl,hL,hf,h0,hmax⟩
    have hle := hgap l he _ hs' (ht.trans_le hst)
    exact hfail (hmax.1.2.decrease N.normal (by
      intro i
      cases i using Fin.cases <;> simp [hle]))
  refine hback d hd' (hi.decrease N.normal ?_) (average N.T hN L Θ hL M)
  intro i
  cases i using Fin.cases <;> simp [hdc]

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}
    {c ρ : ℝ}

theorem balance_of_lower_through_char [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : ThroughChar p T) (hn : topologicalKrullDim T.S = n)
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
    (compare : ∀ {d} (A : Setup k d), d < n → 2 ≤ d → ThroughChar p A.X →
      ∃ U : Target A, FullComparison p U)
    (invert : ∀ (Y : Chart T), ThroughChar p Y.Y → ∀ D,
      0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      IsDifferent N Y.K D L Θ → KltPair L Θ → Along Y.K (Y.S.divisor+D) Y.S.locus true) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (Y : Chart T) (I : Finset T.F) (t : ℚ),
      c-ρ < (t:ℝ) → MarkedPair Y B I t → 0 ≤ idealOrder I Y.v →
      B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      OneLift Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, OneLift Y B I d) := by
  obtain ⟨ρ,hρ,hρc,hgap⟩ := gap_below_through_char hp hd hn B hc acc
  refine ⟨ρ,hρ,hρc,fun Y I t ht h hm hle hord => ?_⟩
  have hy : ThroughChar p Y.Y := ⟨hd.1,by rw [chart]; exact hd.2⟩
  have hsnc := snc Y.Y Y.data.2.1.1.2.1.1
  obtain ⟨C⟩ := chart_frame_through_char hp hy (hsnc _)
  have hj : C.n + 1 = n := by
    have hj := C.K.dim.symm.trans ((chart Y).trans hn)
    exact_mod_cast hj
  obtain ⟨V,hV⟩ := compare C.setup (by omega) C.lower hy
  obtain ⟨R,h0,hs⟩ := prepare_through_char hp hy hV hsnc h ((sub_pos.mpr hρc).trans ht) hle
  have hN : topologicalKrullDim T.S = topologicalKrullDim V.T.S + 1 := by
    rw [← chart Y,C.K.dim,V.K.dim,Nat.cast_add,Nat.cast_one]
  have hstep := improve_through_char hp hd hn B hc hρc hgap bound hN R.pair R.fractions h0 ht hs
  have ha := average V.T hN _ _ R.pair R.M
  have hi := fun D he hr hz Θ => invert Y hy D he hr hz C.N C.R.K Θ
  refine ⟨R.close hp hV hi ha hc hord hstep.1,fun hirr => ?_⟩
  obtain ⟨d,hd',hs'⟩ := hstep.2 hirr
  exact ⟨d,hd',R.close hp hV hi ha (hc.trans hd')
    (hord.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hd'.le hm) _)) hs'⟩

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}
attribute [local instance] Variety.scalars
variable {Z Z' : Chart T} {B' : Marks Z'} {l m : ℕ}

set_option maxHeartbeats 1200000 in
theorem strict_prefix_of_data_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p T)
    (hl : topologicalKrullDim T.S = ↑(l+1))
    (lower : MarkedTree.Lower_through_char p (l+1) B')
    (Y : Chart T) (m : ℕ) (u : T.F → ℝ) (v : ℕ → ℚ)
    (f : ℕ → T.F) (e' c : ℕ → ℚ) (I : Finset T.F)
    (hpos : ∀ i, 0 < c i) (hne : I.Nonempty) (hz : 0 ∉ I)
    (hi : (I : Set T.F) ⊆ Y.A) (hn : ∀ i, f i ≠ 0)
    (hv : Y.Q Y.v Y.q) (hwv : Weight T Y.v) (hwu : Weight T u)
    (inc : Y.A ⊆ Y.C)
    (hA : ∀ i < m, f i ∈ Y.A)
    (hrows : ∀ j ≤ m, ∃ (X : Chart T) (B : Marks X) (e : Fin B.count ≃ Fin j),
      (∀ i, B.f i = f (e i).val ∧ B.e i = e' (e i).val) ∧
      ∃ t : ℚ, 0 < t ∧ MarkedPair Y B I t ∧
        B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q ∧
        ∀ s, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) s →
          (t:ℝ) ≤ s → (c j:ℝ) ≤ s)
    (hstrict : (Y.q:ℝ) <
      (∑ i ∈ Finset.range m, (e' i:ℝ) * Y.v (f i)) +
        (c m:ℝ) * idealOrder I Y.v)
    (hq : Y.Q u 1) (hpoint : ∀ x, Center Y.Y (u ∘ Y.ι.symm) x → x ∈ Y.S.locus) (hC : NonnegativeOn Y.C u)
    (hI : idealOrder I u = 1/(c 0:ℝ)) (hf : ∀ i, u (f i) = (v i:ℝ)) :
    ChartPrefix.{u} p l m
      (fun j => if j = 0 then (c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then c i else e' (j-1)) := by
  have hy : ThroughChar p Y.Y := ⟨hd.1,by rw [lower.chart]; exact hd.2⟩
  have snc := lower.snc Y.Y Y.data.2.1.1.2.1.1
  obtain ⟨C⟩ := chart_frame_through_char (Y := Y) hp hy (snc _)
  have hdim : C.n = l := by
    have he : C.n+1 = l+1 := by exact_mod_cast C.K.dim.symm.trans ((lower.chart Y).trans hl)
    omega
  obtain ⟨V,hV⟩ := lower.compare C.setup (by omega) C.lower hy
  have hdim' : topologicalKrullDim V.T.S = l := by rw [V.K.dim,hdim]
  obtain ⟨A,he⟩ := complement_algebra Y
  obtain ⟨S⟩ := transform_exists hV
  have hinv : Inverts C := fun D hD hr hz Θ => lower.invert Y hy D hD hr hz C.N C.R.K Θ
  obtain ⟨Λ,L,hΛ,hgraph,hL,hfrac⟩ :=
    leading_chart hp hV S he hinv hq hpoint hC hwv hwu
  obtain ⟨d₀,M₀,hd₀,hm₀,_,hmark₀,_,hcol⟩ :=
    column_of_span (b := (c 0)⁻¹) he hL hq hv hne hz (hi.trans inc)
      (by simpa only [Rat.cast_inv,one_div] using hI)
  choose d M hd hm hone hmark hG using fun i : Fin m =>
    singleton_column he hL hq hv (inc (hA i i.isLt)) (hn i) (hf i)
  let D : Fin (m+1) → ℤ := Fin.cons d₀ d
  let G : Fin (m+1) → Mark V.T := Fin.cons M₀ M
  refine ⟨k,inferInstance,inferInstance,inferInstance,V.T,V.K.K,Λ,A,inferInstance,inferInstance,
    inferInstance,L,G,hdim',hΛ,D,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · simpa [G,D] using hm₀
    · rename_i i; simpa [G,D] using hm i
  · intro j
    obtain ⟨X,B,e,he,hrow⟩ := hrows j.val (Nat.le_of_lt_succ j.isLt)
    refine prefix_test_through_char hp hy hdim' hΛ hgraph snc S G ?_ ?_ hfrac ?_
      c e' f j (hpos _) ?_ B e he hrow
    · simpa only [G,Fin.cons_zero,CompleteColumn] using hcol
    · intro i; simpa only [G,Fin.cons_succ] using hone i
    · intro i
      cases i using Fin.cases
      · simpa only [G,Fin.cons_zero] using hmark₀
      · rename_i i; simpa only [G,Fin.cons_succ] using hmark i
    · intro i; simpa only [G,Fin.cons_succ] using hG i
  · have he := last_value c e' (fun i => Y.v (f i)) (fun i => (D i:ℝ))
      (fun i => by simpa only [D,Fin.cons_succ] using hd i)
    rw [hL.scale,he,show D 0 = d₀ by simp [D],hd₀]
    exact hstrict

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open SystemGap BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z Y X : Chart T} {B : Marks Z}
    {p n : ℕ} {I : Finset T.F} {c ρ : ℝ} {t : ℚ}
variable [IsAlgClosed k] [CharP k p]

theorem floor_through_char (H : MarkedTree.Lower_through_char p n B) (hp : p.Prime) (hd : ThroughChar p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      ∀ d, 0 < d → d ≤ c → FloorTest Y B I d := by
  obtain ⟨ρ,hρ,hρc,h⟩ := floor_gap_of_lower_through_char hp hd hn B hc H.chart H.snc H.acc H.average
  refine ⟨ρ,hρ,hρc,?_⟩
  rintro X Y I t ⟨_,_,_,_,ht,_,hp,_⟩
  exact h Y.base I t ht hp

theorem balance_through_char (H : MarkedTree.Lower_through_char p n B) (hp : p.Prime) (hd : ThroughChar p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      Graphs.CloseRows Y.base B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, Graphs.CloseRows Y.base B I d) := by
  obtain ⟨ρ,hρ,hρc,h⟩ := balance_of_lower_through_char hp hd hn B hc H.chart H.snc H.acc H.bound H.average
    H.compare H.invert
  refine ⟨ρ,hρ,hρc,fun X Y I t hs hq => ?_⟩
  have hm := selected_nonnegative hs
  obtain ⟨_,_,_,_,ht,_,hp,hle⟩ := hs
  obtain ⟨h1,h2⟩ := h Y.base I t ht hp hm hle hq
  refine ⟨MarkedTree.close_rows h1,fun hirr => ?_⟩
  obtain ⟨d,hd',h'⟩ := h2 hirr
  exact ⟨d,hd',MarkedTree.close_rows h'⟩

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T} {Z' : Graphs.Chart T}
    {p l : ℕ} {B' : Graphs.Marks Z'}

set_option maxHeartbeats 1200000 in
theorem strict_prefix_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p T)
    (hl : topologicalKrullDim T.S = ↑(l+1)) {L : Chart T → Prop} (H : Tree.Inputs T (l+1) L)
    (lower : MarkedTree.Lower_through_char p (l+1) B')
    (R : WideTower Z) (m : ℕ) (u : T.F → ℝ) (v : ℕ → ℚ)
    (hA : ∀ i < m, R.f i ∈ (R.P m).A)
    (hrows : ∀ j ≤ m, ∃ (X : Chart T) (B : Marks X) (e : Fin B.count ≃ Fin j),
      (∀ i, B.f i = R.f (e i).val ∧ B.e i = R.e (e i).val) ∧
      ∃ t : ℚ, 0 < t ∧ MarkedPair (R.P m) B (R.I m) t ∧
        B.val (R.P m).v + (t:ℝ) * idealOrder (R.I m) (R.P m).v < (R.P m).q ∧
        ∀ s, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) s →
          (t:ℝ) ≤ s → (R.c j:ℝ) ≤ s)
    (hstrict : ((R.P m).q:ℝ) <
      (∑ i ∈ Finset.range m, (R.e i:ℝ) * (R.P m).v (R.f i)) +
        (R.c m:ℝ) * idealOrder (R.I m) (R.P m).v)
    (hq : (R.P m).Q u 1) (hpoint : (R.P m).AtPoint u) (hC : NonnegativeOn (R.P m).C u)
    (hI : idealOrder (R.I m) u = 1/(R.c 0:ℝ)) (hf : ∀ i, u (R.f i) = (v i:ℝ)) :
    ChartPrefix.{u} p l m
      (fun j => if j = 0 then (R.c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then R.c i else R.e (j-1)) := by
  let Y := R.P m
  obtain ⟨f,hf₀,-⟩ := R.generators m
  have hv := H.fixed Y
  refine SystemGap.strict_prefix_of_data_through_char hp hd hl lower Y.base m u v R.f R.e R.c (R.I m)
    R.pos ⟨f,hf₀⟩ (R.generates m).2.1
    (fun _ h => (R.selected m).1.1 ((R.generates m).1 h).1)
    (fun i => (R.spans.1 (Set.mem_range_self i)).2)
    hv (H.weight hv) (H.weight hq) (by change Y.A ⊆ Y.C; rw [(H.restore Y).1]; exact Set.sep_subset _ _)
    hA ?_ hstrict hq (centered_floor Y hpoint) hC hI hf
  intro j hj
  obtain ⟨X,B,e,he,h⟩ := hrows j hj
  exact ⟨X.base,B,e,he,h⟩

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] [IsAlgClosed k] {p l : ℕ} [CharP k p]
    {T : Variety k}

theorem lower_inputs_through_char (hp : p.Prime) (hd : ThroughChar p T)
    (hn : topologicalKrullDim T.S = ↑(l+1)) {L : Chart T → Prop} (I : Inputs T (l+1) L)
    (Z : Chart T) (low : ∀ {Y : Chart T} (B : Marks Y), MarkedTree.Lower_through_char p (l+1) B) :
    Gap T ∧ Marking.HasGap (WideTower.SystemSet.{u} p l) ∧
    WideTower.StrictInput T p l := by
  refine ⟨⟨fun {Y} B => Generic.floor_through_char (Z := Y) (B := B) (low B) hp hd hn,
    fun {Y} B => Generic.balance_through_char (Z := Y) (B := B) (low B) hp hd hn⟩,?_,?_⟩
  · intro r e c he hc
    obtain ⟨D,⟨f,hf⟩,hD⟩ := I.generators Z
    let B : Marks Z := ⟨r,fun _ => f,fun _ => ⟨(hD.1 hf).1,fun h => hD.2.1 (h ▸ hf)⟩,
      e,fun i => (he i).le⟩
    obtain ⟨δ,hδ,_,hgap⟩ := SystemGap.gap_below_through_char hp hd hn B hc (low B).acc
    have heq : SystemGap.weights B = e := by
      funext i
      exact if_neg (he i).ne'
    rw [heq] at hgap
    exact ⟨δ,hδ,hgap l rfl⟩
  · let B : Marks Z := ⟨0,Fin.elim0,fun i => i.elim0,Fin.elim0,fun i => i.elim0⟩
    intro Y R m u v
    exact Generic.strict_prefix_through_char hp hd hn I (low B) R m u v

end BCHM.Graphs.Generic.Tree
end
