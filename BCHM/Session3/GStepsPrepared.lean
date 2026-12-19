module

public import BCHM.Session3.GStepsComparedBackground
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The comparison system of a selected row is klt at the initial
coefficient. The discrepancy improvement is the strict order defect. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded Session1
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}
    {t : ℚ}

attribute [local instance] Variety.scalars

structure Prepared (C : ChartFrame Y) (V : Target C.setup) (B : Marks Z) (I : Finset T.F) where
  Λ : Divisor V.T
  pair : RationalPair V.K.K Λ
  graph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q
  M : Fin (B.count+1) → Mark V.T
  fractions : Fractions Λ (V.K.K+Λ) (fun i => (M i).G)
  D : Fin B.count → Divisor Y.Y
  residual : ∀ i, Residual Y (B.f i) (D i)
  F : Divisor C.N.T
  proper : ProperRestriction C.N.ν (∑ i, (B.e i:ℝ) • D i) F
  fixed : ∀ i : Fin B.count, (M i.succ).V = Submodule.span k {1}
  comparison : Related V F (∑ i : Fin B.count, (weights B i:ℝ) • (M i.succ).G) (-B.val Y.v)
  lift : ∀ D : Divisor V.T, (∃ s ∈ (M 0).V, Principal (D-(M 0).G) s) →
    ∃ (f : T.F) (H : Divisor Y.Y) (F : Divisor C.N.T),
      f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧ Residual Y f H ∧
      ProperRestriction C.N.ν H F ∧ Related V F D (-idealOrder I Y.v)

def Prepared.total (R : Prepared C V B I) (A : Fin n → Divisor V.T) (c : ℝ) :=
  (∑ i : Fin B.count, (weights B i:ℝ) • (R.M i.succ).G) + (c/n) • ∑ j, A j

theorem Prepared.row (R : Prepared C V B I) (hn : 0 < n)
    {G : Fin n → Divisor C.N.T} {A : Fin n → Divisor V.T}
    (hA : ∀ i, Related V (G i) (A i) (-idealOrder I Y.v)) (c : ℝ) :
    Related V (R.F+(c/n) • ∑ i, G i) (R.total A c) (-(B.val Y.v+c*idealOrder I Y.v)) := by
  have h := R.comparison.add_smul (Related.sum Finset.univ hA) (c/n)
  have e : -B.val Y.v + c/n * (∑ _ : Fin n, -idealOrder I Y.v) =
      -(B.val Y.v+c*idealOrder I Y.v) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
    ring
  rw [e] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem prepare [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p Y.Y)
    (hc : FullComparison p V)
    (snc : ∀ (F : Divisor Y.Y) (R : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, R.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ))
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q) :
    ∃ R : Prepared C V B I,
      TestSystems V.K.K R.Λ R.M (Fin.cons 0 (fun i => (weights B i:ℝ))) true ∧
      TestSystems V.K.K R.Λ R.M (Fin.cons (t:ℝ) (fun i => (weights B i:ℝ))) false := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  obtain ⟨Λ,hΛ,hgraph,hfrac⟩ := compared_bare hc
  obtain ⟨M,F,hM,hm,hF,hrF⟩ := compared_background hc hD
  obtain ⟨H,J,A,hH,hA,hlift⟩ := comparison_mark hc hr hg
  let M' : Fin (B.count+1) → Mark V.T := Fin.cons H M
  have hf : Fractions Λ (V.K.K+Λ) (fun i => (M' i).G) := by
    apply hfrac
    intro i
    cases i using Fin.cases
    · simpa [M'] using hH
    · rename_i i; simpa [M'] using (hm i).1
  let R : Prepared C V B I := ⟨Λ,hΛ,hgraph,M',hf,D,hD,F,hF,
    fun i => by simpa [M'] using hM i,
    by simpa [M'] using hrF,by simpa [M'] using hlift⟩
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ j, G j
  let L := R.F + ((t:ℝ)/r) • ∑ j, J j
  have hw : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor+W) := by unfold W; rwa [← add_assoc]
  have ha : IsDifferent C.N Y.K W C.R.K (C.Δ+L) := add_different C.different hw
    (add_proper R.proper (proper_sum (fun i => (hA i).1) Finset.univ) ((t:ℝ)/r))
  have hfull := (dltAdjunction hp hd _ _ (plt_dlt hp' (snc _)) hw Y.data.1 C.N _ _ ha).2.1 hp'
  have hw' (i) : 0 ≤ (weights B i : ℝ) := by exact_mod_cast (weight_pos B i).le
  have ht' : 0 ≤ (t:ℝ)/r := div_nonneg ht.le (Nat.cast_nonneg _)
  have he : 0 ≤ Λ+R.total A t := by
    refine add_nonneg hΛ.1.2.1 (add_nonneg (Finset.sum_nonneg fun i _ =>
      smul_nonneg (hw' i) ?_) (smul_nonneg ht' (Finset.sum_nonneg fun i _ => (hA i).2.2.1)))
    simpa only [R,M',Fin.cons_succ] using (hm i).2
  have hs : SubPair V.K.K (Λ+R.total A t) := by
    refine ⟨V.normal,hΛ.1.1.2.1,?_⟩
    rw [← add_assoc]
    exact realAdd hΛ.1.1.2.2 (realAdd
      (realSum _ _ fun i => realSmul (qCartierReal (R.M _).rational) _)
      (realSmul (realSum _ _ fun i => qCartierReal (hA i).2.2.2.1) _))
  have hrel := hgraph.add_smul (R.row hr (fun i => (hA i).2.1) t) 1
  rw [one_smul,one_smul,one_mul,add_assoc,add_assoc] at hrel
  have hk := hrel.to_target (by linarith) hfull hs he
  have htest := test_of_samples (M := R.M) hΛ hr hw' ht.le A
    (fun i => by simpa only [R,M',Fin.cons_zero] using (hA i).2.2.2.2)
    (fun i => by rw [R.fixed]; exact Submodule.subset_span (Set.mem_singleton _)) hk
  refine ⟨R,htest.decrease V.normal ?_,test_lower hΛ htest le_rfl⟩
  intro i
  cases i using Fin.cases <;> simp [ht.le]

end BCHM.Graphs.SystemGap
end
