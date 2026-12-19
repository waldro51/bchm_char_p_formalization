module

public import BCHM.Session2.WallCurrentCurve
public import BCHM.Session2.SectorSystems
import BCHM.Session2.WallAffine
import BCHM.Session2.WallRecordGraph
import BCHM.Session2.WallSubtract
import BCHM.Session2.FinalFan
import BCHM.Session2.WallStart
import BCHM.Session1.Linear
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! Nonnegativity on a passed prime for the central and subsequent walls. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {m : ℕ} {F : Fan m} {i : Fin m}
  {T U R : FanModel F W} {A : Datum T i} {w : Fin m} {p : Modification R.Y X}
  (B : A.Opposite U) {L : Divisor U.Y} {G : Cut C}
  {μ : Normalization (U.E i.castSucc) Z}

theorem transport (T U : FanModel F W) (w i : Fin m)
    (g : Modification T.Y X) (h : Modification U.Y X)
    (hx : IsNormal X.S) (ht : IsNormal T.Y.S) (hu : IsNormal U.Y.S)
    (hs : Small h) {M : Divisor X} (hm : RCartier M)
    (hw : PullsTo g M (Sector.polar F w T.E i))
    (he : ∀ j, g.f (T.E j).val = h.f (U.E j).val) :
    PullsTo h M (Sector.polar F w U.E i) := by
  obtain ⟨G,hG,_,hp⟩ := pullbackExists hx hu h M hm
  suffices G = Sector.polar F w U.E i by rwa [← this]
  ext P
  let Q : Prime X := ⟨_,hs P⟩
  obtain ⟨R,hR⟩ := (g.primeOver hx Q).exists
  rw [hp Q P rfl,← hw.pushesTo hx ht Q R hR]
  have hd (j) : (T.E j).divisor R = (U.E j).divisor P := by
    have hh : T.E j = R ↔ U.E j = P := by
      constructor
      · intro e
        exact (h.primeOver hx Q).unique ((he j).symm.trans (e ▸ hR)) rfl
      · intro e
        exact (g.primeOver hx Q).unique ((he j).trans (congrArg (fun Z => h.f Z.val) e)) hR
    simp [Prime.divisor,Finsupp.single_apply,hh]
  simp only [Sector.polar,part,adjusted,Finsupp.add_apply,left,right,Finsupp.finsetSum_apply,
    apply_ite (fun D : Divisor T.Y => D R),apply_ite (fun D : Divisor U.Y => D P),
    Finsupp.zero_apply,Finsupp.smul_apply,hd]


include B in
theorem interior (ht : IsNormal T.Y.S) (hi : w.succ ≤ i.castSucc) (hw' : A.H = Sector.polar F w T.E i)
     (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hc : Retained C) (hg : G.Valid)
    {J : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
    (K : Joint.Coordinates G J ν) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L)
    (μ : Normalization (U.E i.castSucc) Z) (Q : Curve U.Y)
    (hq : Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus) : 0 ≤ degree Q L := by
  obtain ⟨σ,V,c,d,hσ,hV,_,hcd⟩ := K.graph hc hg tr B.target μ
  have hw : QCartier (Sector.polar F w U.E i) :=
    rationalSystem _ (realCartierOfFactorial U.fac _) (polarRational U w i)
  have h0 : (C.h • Sector.polar F w U.E i) (U.E i.castSucc) = 0 := by
    rw [Finsupp.smul_apply,polarAt U i ((show w.castSucc < w.succ from Fin.castSucc_lt_succ).le.trans hi),wallZero U i _ le_rfl (Nat.le_succ _),smul_zero]
  obtain ⟨hH,hZ⟩ := K.polarIndices
  refine WallCompare.fromSystems B.target U.f.f D.affine μ (WallPair.index hl)
    (WallCompare.scaleIndex hw C.h) (hl.zero J.start tr _) h0 K.U.normal
    hH (WallCompare.scaleIndex hZ C.h) (K.baseDegree hg) c d hV (σ := σ) (τ := K.e) hcd ?_ Q hq
  have hm := transport T U w i A.g B.h A.proper.2.1.2.1 ht B.target B.small
    (Session1.ampleReal A.wallClass.1) (hw' ▸ A.wallClass.2) B.same
  obtain ⟨N,hN⟩ := B.ampleSystems ht hl _ hm
  refine ⟨N,fun n hn => ?_⟩
  rw [← mul_smul,← mul_smul]
  exact ⟨(hN _ (hn.trans (Nat.le_mul_of_pos_right _ C.positive))).2,
    K.sectorAbove hi hc hg hj tr hl hσ _,(K.boundBelow pos hc hg tr hl hσ n).mono
      (add_le_add le_rfl (nsmul_le_nsmul_right (wall_le U w i) _))⟩


include B in
theorem total (hl : OldFrame C U L) (Q : Curve U.Y) (hq : Q.Vertical U.f.f)
    (h : 0 ≤ degree Q L) : 0 ≤ degree Q U.total := by
  have hp : QPrincipal (U.total-L) := ⟨1,image U D C.t,one_pos,by simpa [OldFrame] using hl⟩
  have hd := WallStart.degreeOfPrincipal U.f B.target U.fac hp Q hq
  rw [Session4.degreeSub B.target Q (realCartierOfFactorial U.fac _) (realCartierOfFactorial U.fac _)]
    at hd
  exact (sub_eq_zero.mp hd).symm ▸ h

end BCHM.Comparison.Sector
end
