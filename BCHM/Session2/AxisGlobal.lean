module

public import BCHM.Types.Induction
public import BCHM.Session2.AxisReturn
import BCHM.Session2.AxisNear
import BCHM.Session2.AxisShift
import BCHM.Session2.AxisSource
import BCHM.Session2.WallOverlap
import BCHM.Session2.WallUpper
import BCHM.Session2.WallSideWitness
import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallRecords
import BCHM.Session2.WallValues
import BCHM.Session2.ComparisonSides
import BCHM.Session3.GStepsSupport
import BCHM.Adjunction
import BCHM.Comparison

/-! Generation on the final reduced union of axes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}

variable {p : ℕ} [CharP k p]

theorem complete (hp : p.Prime) (hd : InRange p X)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C) (hg : G.Valid)
    (M : WallChart.Marked S G) (hn : 0 < n) (A : Source S G n)
    (U : FanModel F W) (ht : Reached C (Fin.last m) U) :
    GeneratedOn U.total (support U.total) := by
  obtain ⟨s⟩ := stateOfReached hr pos hc ht
  have hy := s.dlt.1.2.1.1
  obtain ⟨R,h₀,tr,hv⟩ := originChart hr pos hc ht
  obtain ⟨q,a⟩ := initialMap h₀
  obtain ⟨L,hl⟩ := oldFrame C U
  let E (i : Fin m) := U.E i.castSucc
  let b (j : Fin A.r) := image U D (A.f j)
  have hq := WallPair.index hl
  have hz (i : Fin m) : L (E i) = 0 := hl.zero a tr i.castSucc
  have ha (i : Fin m) (x : U.Y.S) (he : (E i).val ⤳ x) : PencilReturn.At (E i) L b n x := by
    obtain ⟨N,_⟩ := reducedPrime (U.E i.castSucc)
    exact liftAxis hp hd s.toFrame N.comparison (hz i) A
      (onAxis s ht pos hc hg M A a tr hl hv N.comparison) x he
  have hs (i j : Fin m) (hij : i.val + 1 = j.val) (t : Fin A.r) :
      Agrees (E i) (E j) L (b t) := by
    have he : j.castSucc = i.succ := Fin.ext hij.symm
    unfold E
    rw [he]
    intro y hi hj hm
    have hc' := overlapCodim U hy s.dlt.1.2.1.2.1 i hi hj hm
    have he' := centerOfOverlap hp hr pos hc U ht i hc' hi hj
    exact regularity hc hy a tr hl he' (A.reg t)
  apply shift (D := L) (t := image U D C.t) hl
  refine unionGeneration (b := b) hy hq hn hz (Graphs.support_closed _) (cover U) ?_
  exact fun x hx => gather hp hy hq (fun i j h => U.apart i.castSucc j.castSucc h) hz hs
    (fun i => ha i x) (cover U x hx)

theorem generated (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (U : FanModel F W) (ht : Reached C (Fin.last m) U) :
    GeneratedOn U.total (support U.total) := by
  obtain ⟨S,T,E,B,h,hs,ht'⟩ := pltTargets hp dim prior hd hn C hc
  obtain ⟨G,hG,_,hg⟩ := identifyCuts hc S T E B h hs ht'
  obtain ⟨n,hn',hS,_⟩ := sourceWeight G S T hg h.1 h.2.1
  obtain ⟨A,hm,_⟩ := markedSide hc hg h.1 hG
  obtain ⟨J⟩ := source A hS
  let M : WallChart.Marked S G := ⟨A.valid,A.E,A.ν,hm,A.avoids,A.compatible⟩
  exact complete hp hd hr pos hc hg M hn' J U ht

end BCHM.Comparison.Axis
end
