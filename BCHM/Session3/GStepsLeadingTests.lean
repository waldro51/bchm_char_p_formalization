module

public import BCHM.Session3.GStepsLeadingColumn
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer the tests at every selected coefficient to the same leading
system. Earlier rows use the newest point ideal. A threshold gap lets
each transferred test increase to its own limiting coefficient. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable {Z : Chart T} {B : Marks Z} {I : Finset T.F} {Λ : Divisor V.T}
    {l : ℕ} {s t : ℚ} {R : Transform V}

def CompleteColumn (R : Transform V) (I : Finset T.F) (M : Mark V.T) : Prop :=
  ∀ f ∈ spanOf T I, f ≠ 0 → Y.v f = idealOrder I Y.v →
    ∃ a ∈ M.V, Principal (R.G f - M.G) a

set_option maxHeartbeats 900000 in
private theorem transfer_row [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : InRange p Y.Y) (hΛ : RationalPair V.K.K Λ)
    (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (M : Fin (B.count+1) → Mark V.T) (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin B.count, (1 : V.T.F) ∈ (M i.succ).V)
    (hmark : ∀ i : Fin B.count, (M i.succ).G = R.G (B.f i))
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ))
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q) :
    TestSystems V.K.K Λ M (Fin.cons (t:ℝ) (fun i => (B.e i:ℝ))) true := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  have hx := Y.data.2.1.1.2.1.1
  choose J _ _ hJ using fun i => restrict_effective hx C.N
    (Y.data.1 _ (residual_integral (hD i)).2) (hD i).1 (residual_integral (hD i)).1
  choose F _ _ hF using fun i => restrict_effective hx C.N
    (Y.data.1 _ (residual_integral (hg i).2.2).2) (hg i).2.2.1 (residual_integral (hg i).2.2).1
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ j, G j
  let H := (∑ i, (B.e i:ℝ) • J i) + ((t:ℝ)/r) • ∑ j, F j
  let E := (∑ i : Fin B.count, (B.e i:ℝ) • (M i.succ).G) +
    ((t:ℝ)/r) • ∑ j, R.G (g j)
  have h0 : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor+W) := by unfold W; rwa [← add_assoc]
  have ha : IsDifferent C.N Y.K W C.R.K (C.Δ+H) := add_different C.different h0
    (add_proper (proper_sum (fun i => proper_smul (hJ i) (B.e i:ℝ)) _)
      (proper_sum hF _) ((t:ℝ)/r))
  have hk := (dltAdjunction hp hd _ _ (plt_dlt hp' (snc _)) h0 Y.data.1 C.N _ _ ha).2.1 hp'
  have hfg (i) : g i ∈ Y.C := residual_in_complement (hg i).2.2
  have hng (i) : g i ≠ 0 := (map_ne_zero Y.ι).mp (hg i).2.2.2.1
  have hb (i) := R.compatible (residual_in_complement (hD i)) (hD i) (hJ i)
  have hj (i) : Related V (F i) (R.G (g i)) (-idealOrder I Y.v) := by
    rw [← (hg i).2.1]
    exact R.compatible (hfg i) (hg i).2.2 (hF i)
  have hrel : Related V H E (-(B.val Y.v + (t:ℝ)*idealOrder I Y.v)) := by
    have h' := (Related.sum Finset.univ fun i => (hb i).smul (B.e i:ℝ)).add_smul
      (Related.sum Finset.univ hj) ((t:ℝ)/r)
    have he : ((t:ℝ)/r) * (∑ _ : Fin r, -idealOrder I Y.v) = -((t:ℝ)*idealOrder I Y.v) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne'),mul_neg]
    rw [he] at h'
    simpa only [H,E,hmark,Marks.val,mul_neg,Finset.sum_neg_distrib,neg_add] using h'
  have hw (i) : 0 ≤ (B.e i:ℝ) := Rat.cast_nonneg.mpr (B.effective i)
  have he : 0 ≤ Λ+E := add_nonneg hΛ.1.2.1 (add_nonneg
    (Finset.sum_nonneg fun i _ => smul_nonneg (hw i) (by
      rw [hmark]; exact R.positive _ (residual_in_complement (hD i)) (B.regular i).2))
    (smul_nonneg (div_nonneg ht.le (Nat.cast_nonneg _)) (Finset.sum_nonneg
      fun i _ => R.positive _ (hfg i) (hng i))))
  have hs : SubPair V.K.K (Λ+E) := by
    refine ⟨V.normal,hΛ.1.1.2.1,?_⟩
    rw [← add_assoc]
    exact Session1.realAdd hΛ.1.1.2.2 (Session1.realAdd
      (Session1.realSum _ _ fun i => Session1.realSmul (qCartierReal (M _).rational) _)
      (Session1.realSmul (Session1.realSum _ _ fun i =>
        qCartierReal (R.shift _ (hfg i) (hng i)).1) _))
  have hu := hgraph.add_smul hrel 1
  rw [one_smul,one_smul,one_mul,add_assoc,add_assoc] at hu
  exact test_of_samples (M := M) hΛ hr hw ht.le (fun i => R.G (g i))
    (fun i => hcol _ (hg i).1 (hng i) (hg i).2.1) hone (hu.to_target (by linarith) hk hs he)

theorem raised_row [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : InRange p Y.Y) (hl : topologicalKrullDim V.T.S = l)
    (hΛ : RationalPair V.K.K Λ) (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (M : Fin (B.count+1) → Mark V.T) (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin B.count, (1 : V.T.F) ∈ (M i.succ).V)
    (hmark : ∀ i : Fin B.count, (M i.succ).G = R.G (B.f i))
    (hf : Fractions Λ (V.K.K+Λ) (fun i => (M i).G))
    (h : MarkedPair Y B I t) (ht : 0 < t)
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q)
    (hs : 0 < s) (hgap : ∀ x, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) x →
        (t:ℝ) ≤ x → (s:ℝ) ≤ x) :
    TestSystems V.K.K Λ M (Fin.cons (s:ℝ) (fun i => (B.e i:ℝ))) false := by
  have ht' : 0 < (t:ℝ) := Rat.cast_pos.mpr ht
  have hr := transfer_row hp hd hΛ hgraph snc M hcol hone hmark h ht' hle
  have h0 : TestSystems V.K.K Λ M (Fin.cons 0 (fun i => (B.e i:ℝ))) true := by
    refine hr.decrease V.normal ?_
    intro i
    cases i using Fin.cases <;> simp [ht'.le]
  by_contra hbad
  obtain ⟨x,hx,hmax⟩ := maximum hΛ h0 ht' (test_lower hΛ hr le_rfl)
    ⟨s,Rat.cast_nonneg.mpr hs.le,hbad⟩
  have hle' := hgap x ⟨k,inferInstance,inferInstance,inferInstance,V.T,V.K.K,Λ,M,hl,
    hΛ,hf,h0,hmax⟩ hx
  apply hbad
  refine hmax.1.2.decrease V.normal ?_
  intro i
  cases i using Fin.cases <;> simp [hle']

end BCHM.Graphs.SystemGap
end
