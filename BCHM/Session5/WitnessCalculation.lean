module

public import BCHM.Session5.WitnessAllowance
public import BCHM.Session5.WitnessBalance
import BCHM.Session5.WitnessDilute
import BCHM.Session5.DesMargin
import BCHM.Session5.DropBound
import BCHM.Session5.MovDegrees
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Abel

/-! Construct the effective addition on a common resolution. The allowance
bounds the fixed terms, while the two fibre divisors remain in the addition. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

variable {D} {J : D.Series}

namespace Series.Allowance
variable (R : J.Allowance)

def residual (N : Divisor D.W) :=
  R.Γ - R.α • R.H + N + R.ε • (J.R + R.G)

set_option maxHeartbeats 1800000 in
theorem certify [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℝ) (hm : ∀ j, 0 < m j)
    (hcost : (∑ j, m j * J.t (i j)) < R.ε)
    (T : Fin s → Divisor D.W) (N : Divisor D.W) (η : ℝ) (hn : 0 ≤ N) (he : 0 < η)
    (hkl : Klt R.L (R.residual N))
    (hlin : RelLinEq (D.a.f ≫ π)
      (R.L + R.Γ - R.α • R.H + N + (∑ j, m j) • (D.L.limit - D.E) +
        (∑ j, m j • T j) + η • J.A) (((∑ j, m j)+1) • D.L.D))
    (b : Modification Y D.W) (hy : IsNormal Y.S) (Z' : Closeds Y.S)
    (hz : ∀ E : Prime Y, b.f E.val ∈ support (R.residual N) → E.val ∈ Z')
    (hx : ∀ y, ¬IsoAt b.f (b.f y) → y ∈ Z') (hstrict : ∀ y, StrictAt Y.S Z' y)
    (Q' F : Fin s → Divisor Y) (hF : ∀ j, 0 ≤ F j)
    (hT : ∀ j, PullsTo b (T j) (Q' j + F j))
    (P' : Divisor Y) (hP : 0 ≤ P')
    (hnef : Nef (b.f ≫ D.a.f ≫ π) ((∑ j, m j • Q' j) - P'))
    (U' A : Divisor Y) (hu : PullsTo b D.L.D U') (ha : 0 ≤ U'-A)
    (herr : ∀ L G, PullsTo b (D.L.limit - D.E) L → PullsTo b (J.R+R.G) G →
      ∀ j, L + F j ≤ U'-A + J.t (i j) • G) :
    ∃ L Γ H E W Δ Ψ : Divisor Y,
      IsCanonical L ∧ PushesTo (chainMod b D.a) L P.K ∧
      PullsTo (chainMod b D.a) (P.K+R.B) (L+Γ) ∧ PullsTo (chainMod b D.a) R.I H ∧
      PullsTo b D.E E ∧ P' ≤ W ∧
      Δ = Γ - R.α • H + W - (∑ j, m j) • E - ((∑ j, m j)+1) • (U'-A) ∧
      RelLinEq ((chainMod b D.a).f ≫ π) (L+Δ) (((∑ j, m j)+1) • A) ∧
      SubPair L Ψ ∧ Klt L Ψ ∧ Δ ≤ Ψ + P' := by
  have hw := normalOfRegular D.regW
  have rc := Dilution.realCartierOnRegular hw D.regW
  have pull (A : Divisor D.W) : ∃ B, PullsTo b A B := by
    obtain ⟨B,hB,_⟩ := pullbackExists hw hy b A (rc A)
    exact ⟨B,hB⟩
  have eff {A : Divisor D.W} {B : Divisor Y} (h : 0 ≤ A) (h' : PullsTo b A B) : 0 ≤ B :=
    effectivePullback b hw hy _ _ (rc _) h h'
  obtain ⟨L,⟨hl,hl'⟩,_⟩ := canonicalLift b hw hy R.L R.can
  obtain ⟨M,hM⟩ := pull (R.L+R.Γ)
  let Γ := M-L
  have hΓ : PullsTo b (R.L+R.Γ) (L+Γ) := by simpa [Γ] using hM
  obtain ⟨H,hH⟩ := pull R.H
  obtain ⟨V',hV⟩ := pull N
  obtain ⟨G,hG⟩ := pull (J.R+R.G)
  obtain ⟨B,hB⟩ := pull D.L.limit
  obtain ⟨E,hE⟩ := pull D.E
  obtain ⟨I,hI⟩ := pull (η • J.A)
  have h₁ := Balance.add (Balance.sub hΓ (Balance.scale hH R.α)) hV
  have h₂ := Balance.add h₁ (Balance.scale hG R.ε)
  let Ω := Γ - R.α • H + V' + R.ε • G
  have hΩ : PullsTo b (R.L + R.residual N) (L+Ω) := by
    simpa only [residual,Ω,add_assoc,sub_eq_add_neg] using h₂
  have hs : SubPair R.L (R.residual N) := ⟨hw,R.can,rc _⟩
  obtain ⟨J',hj,hej,hk⟩ := WitnessDilute.high hp D.totalProj D.regW hs hkl b hy Z' hz hx
    hstrict hl hl' hΩ (scalePositive (J.ampleA.relative _) he) hI hnef
  let a := ∑ j, m j
  let W := V' + a • B + (∑ j, m j • F j) + J' + P'
  let Δ := Γ - R.α • H + W - a • E - (a+1) • (U'-A)
  have hb := Balance.sub hB hE
  have h₃ := Balance.add (Balance.add (Balance.add h₁ (Balance.scale hb a))
    (Balance.weighted (m := m) hT)) hI
  have h₄ := upstairsRelation b hw hy h₃ (Balance.scale hu (a+1)) hlin
  have h₅ := Balance.bound m (fun j => J.t (i j)) R.ε hm hcost (eff R.eff hG)
    (herr _ _ hb hG)
  have hm' : 0 ≤ a := Finset.sum_nonneg fun j _ => (hm j).le
  have hw' : P' ≤ W := le_add_of_nonneg_left (add_nonneg
    (add_nonneg (add_nonneg (eff hn hV) (smul_nonneg hm' (eff D.L.positive hB)))
      (Finset.sum_nonneg fun j _ => smul_nonneg (hm j).le (hF j))) hj)
  refine ⟨L,Γ,H,E,W,Δ,Ω+J',hl,PushesTo.compose rfl P.normal hw R.push hl',
    PullsTo.compose rfl P.normal hw R.adj hΓ (realCartierOfFactorial P.qfact _),
    PullsTo.compose rfl P.normal hw R.pullI hH (realCartierOfFactorial P.qfact _),
    hE,hw',rfl,?_,⟨hy,hl,Dilution.realCartierOnRegular hy (fun x => (hstrict x).1) _⟩,hk,?_⟩
  · change RelLinEq ((b.f ≫ D.a.f) ≫ π) _ _
    rw [Category.assoc]
    exact Balance.relation a L Γ (R.α • H) V' B E _ J' P' U' A I _ h₄ hej
  · exact Balance.upper a Γ (R.α • H) V' B E _ J' P' U' A (R.ε • G) ha h₅

end Series.Allowance

end BCHM.NV.FreeLimit
end
