module

public import BCHM.Session3.WideTower
public import BCHM.Session3.GStepsLeadingRows
public import BCHM.Session3.GStepsMarkedReduction
import BCHM.Session3.GStepsRows
import BCHM.Session3.GStepsBalanced
import Mathlib.Tactic.Linarith

/-! For a strict last row of a marking tower we construct the exact
leading chart required in the point denominator theorem. The earlier
coefficients all use the current point system. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable {Z Z' : Chart T} {B' : Marks Z'} {l m : ℕ}

private theorem singleton_column {A : Subalgebra k T.F} {R : Transform V}
    {Λ : Divisor V.T} {L : LeadingChart V.K.K Λ A} {u : T.F → ℝ}
    (he : (A : Set T.F) = Y.C) (hL : Represents R u Λ L) (hq : Y.Q u 1) (hv : Y.Q Y.v Y.q)
    {f : T.F} {b : ℚ} (hf : f ∈ Y.C) (hf0 : f ≠ 0) (hu : u f = (b:ℝ)) :
    ∃ (d : ℤ) (M : Mark V.T), (d:ℝ) = Y.v f ∧ LeadingColumn L M d b ∧
      (1 : V.T.F) ∈ M.V ∧ marked V M.G ∧ M.G = R.G f := by
  obtain ⟨d,M,hd,hm,hone,hmark,⟨g,hg,hG⟩,-⟩ := column_of_span he hL hq hv
    (Finset.singleton_nonempty f) (by simp [hf0.symm]) (by simpa using hf)
    ((ideal_single hf0 u).trans hu)
  rw [Finset.mem_singleton.mp hg] at hG
  exact ⟨d,M,hd.trans (ideal_single hf0 _),hm,hone,hmark,hG⟩

set_option maxHeartbeats 1200000 in
theorem strict_prefix_of_data [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p T)
    (hl : topologicalKrullDim T.S = ↑(l+1))
    (lower : MarkedTree.Lower p (l+1) B')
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
  have hy : InRange p Y.Y := ⟨hd.1,by rw [lower.chart]; exact hd.2⟩
  have snc := lower.snc Y.Y Y.data.2.1.1.2.1.1
  obtain ⟨C⟩ := chart_frame (Y := Y) hp hy (snc _)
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
    refine prefix_test hp hy hdim' hΛ hgraph snc S G ?_ ?_ hfrac ?_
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

set_option maxHeartbeats 1200000 in
theorem strict_prefix [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p T)
    (hl : topologicalKrullDim T.S = ↑(l+1)) (H : MarkedTree.Inputs T (l+1))
    (lower : MarkedTree.Lower p (l+1) B')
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
  have hcenter (x : Y.Y.S) (hx : Center Y.Y (u ∘ Y.ι.symm) x) : x ∈ Y.S.locus := by
    obtain ⟨hS,hnef,him,hsup⟩ := Y.floor_data
    rw [← hsup]
    exact saturatedSupport Y.a Y.data.2.2.2.2.2.2.1 Y.barePair.1 Y.S.divisor hS hnef Y.w
      Y.closed him (show x ∈ Y.a.f ⁻¹' {Y.w} from Y.center_at_point hx hpoint)
  exact strict_prefix_of_data hp hd hl lower Y m u v R.f R.e R.c (R.I m)
    R.pos ⟨f,hf₀⟩ (R.generates m).2.1
    (fun _ h => (R.selected m).1.1 ((R.generates m).1 h).1)
    (fun i => (R.spans.1 (Set.mem_range_self i)).2)
    hv (H.weight hv) (H.weight hq) (by rw [(H.restore Y).1]; exact Set.sep_subset _ _)
    hA hrows hstrict hq hcenter hC hI hf

end BCHM.Graphs.SystemGap
end
