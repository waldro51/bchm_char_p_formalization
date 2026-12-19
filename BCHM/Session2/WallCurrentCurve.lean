module

public import BCHM.Session2.WallSystems
public import BCHM.Session2.WallBaseDegree
public import BCHM.Session2.WallFirstBounds
public import BCHM.Session2.WallBoundBelow
public import BCHM.Session2.WallSideGraph
import BCHM.Session2.WallSubtract
import BCHM.Session2.FinalFan
import BCHM.Session2.WallStart
import BCHM.Session1.Linear
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! Nonnegativity for a labelled component by comparing two ample
polarizations on the normal graph of its marked field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {m : ℕ} {F : Fan m} {i : Fin m}
  {T U R : FanModel F W} {A : WallMap T i} {p : Modification R.Y X}
  (B : WallPair A U) {L : Divisor U.Y} {G : Cut C}
  {μ : Normalization (U.E i.castSucc) Z}

theorem index (hl : OldFrame C U L) : QCartier L := by
  apply rationalSystem L (realCartierOfFactorial U.fac L)
  intro P
  obtain ⟨q,hq⟩ := FinalFan.totalRational U P
  refine ⟨q-ord P (image U D C.t),?_⟩
  have h := hl.2 P
  rw [Finsupp.sub_apply,hq] at h
  push_cast
  linarith only [h]

include B in
theorem first (ht : IsNormal T.Y.S) (a : InitialMap C R p) (tr : Tracks R U)
    (hl : OldFrame C U L) (hi : i.val = 0)
    {S : Side C D.S} (M : WallChart.Marked S G) {H : View R i Y} (P : Polar H C)
    (μ : Normalization (U.E i.castSucc) Z) (Q : Curve U.Y)
    (hq : Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus) : 0 ≤ degree Q L := by
  obtain ⟨σ,J,c,d,hσ,hJ,_,hcd⟩ := firstGraph a tr B.target hi μ S
  have hw : QCartier (wall F U.E i) :=
    rationalSystem _ (realCartierOfFactorial U.fac _) (FinalFan.wallRational U i)
  have h0 := wallZero U i i.castSucc le_rfl (Nat.le_succ _)
  have he : QCartier (0 : Divisor S.T) := ⟨1,one_pos,by simpa using cartierZero (X := S.T)⟩
  refine WallCompare.fromSystems B.target U.f.f D.affine μ (index hl) hw (hl.zero a tr _) h0
    S.normal M.valid.1 he (sideDegree M.valid) c d hJ (σ := σ) (τ := S.field) hcd ?_ Q hq
  obtain ⟨N,hN⟩ := B.ampleSystems ht hl
  refine ⟨N,fun n hn => ⟨(hN n hn).2,?_⟩⟩
  rw [smul_zero,add_zero]
  exact ⟨firstUpper a tr hl hi M P hσ n,firstLower a tr hl M.valid hσ n⟩

include B in
theorem interior (ht : IsNormal T.Y.S) (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hc : Retained C) (hg : G.Valid)
    {J : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
    (K : Joint.Coordinates G J ν) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L)
    (μ : Normalization (U.E i.castSucc) Z) (Q : Curve U.Y)
    (hq : Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus) : 0 ≤ degree Q L := by
  obtain ⟨σ,V,c,d,hσ,hV,_,hcd⟩ := K.graph hc hg tr B.target μ
  have hw : QCartier (wall F U.E i) :=
    rationalSystem _ (realCartierOfFactorial U.fac _) (FinalFan.wallRational U i)
  have h0 : (C.h • wall F U.E i) (U.E i.castSucc) = 0 := by
    rw [Finsupp.smul_apply,wallZero U i _ le_rfl (Nat.le_succ _),smul_zero]
  obtain ⟨hH,hZ⟩ := K.polarIndices
  refine WallCompare.fromSystems B.target U.f.f D.affine μ (index hl)
    (WallCompare.scaleIndex hw C.h) (hl.zero J.start tr _) h0 K.U.normal
    hH (WallCompare.scaleIndex hZ C.h) (K.baseDegree hg) c d hV (σ := σ) (τ := K.e) hcd ?_ Q hq
  obtain ⟨N,hN⟩ := B.ampleSystems ht hl
  refine ⟨N,fun n hn => ?_⟩
  rw [← mul_smul,← mul_smul]
  exact ⟨(hN _ (hn.trans (Nat.le_mul_of_pos_right _ C.positive))).2,
    K.boundAbove hc hg hj tr hl hσ _,K.boundBelow pos hc hg tr hl hσ n⟩

include B in
theorem total (hl : OldFrame C U L) (Q : Curve U.Y) (hq : Q.Vertical U.f.f)
    (h : 0 ≤ degree Q L) : 0 ≤ degree Q U.total := by
  have hp : QPrincipal (U.total-L) := ⟨1,image U D C.t,one_pos,by simpa [OldFrame] using hl⟩
  have hd := WallStart.degreeOfPrincipal U.f B.target U.fac hp Q hq
  rw [Session4.degreeSub B.target Q (realCartierOfFactorial U.fac _) (realCartierOfFactorial U.fac _)]
    at hd
  exact (sub_eq_zero.mp hd).symm ▸ h

end BCHM.Comparison.WallPair
end
