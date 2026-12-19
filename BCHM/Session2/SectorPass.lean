module

public import BCHM.Types.Induction
public import BCHM.Session2.SectorCurrentCurve
public import BCHM.Session2.SectorAdvance
public import BCHM.Session2.ResolutionWallExists
import BCHM.Session2.WallView
import BCHM.Session2.WallValues
import BCHM.Session2.WallJoint
import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallSystems
import BCHM.Session4.ExDimension
import BCHM.Adjunction

/-! The old class is nef on the prime just passed. The next step uses
only the identification with the initial model at the divisorial points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {D : TwoFloors X W} {C : Crossing D} {G : Cut C}
  {m : ℕ} {F : Fan m} {i w : Fin m} {T R U : FanModel F W}
  {A : Datum T i}

theorem current (hc : Retained C) (hg : G.Valid) (st : Status D T w i.castSucc)
    (hR : Starts C R) (tr : Tracks R T) (B : A.Opposite U)
    (he : A.H = Sector.polar F w T.E i) :
    ∀ Q : Curve U.Y, Q.Vertical U.f.f → Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus →
      0 ≤ degree Q U.total := by
  have hi := st.order
  have hw : 0 < i.val := (Fin.succ_pos w).trans_le hi
  have hq : 0 ≤ slope D.ρ (F.v i.castSucc) := by
    rcases hi.eq_or_lt with e|e
    · rw [← e,st.center.zero]
    exact (st.center.later e).le
  obtain ⟨q,a⟩ := initialMap hR
  obtain ⟨L,hl⟩ := oldFrame C U
  obtain ⟨M,_⟩ := reducedPrime (U.E i.castSucc)
  obtain ⟨y,hy,hl',hr'⟩ := WallChart.adjacent a i
  let J : WallChart.Joint C R q i := ⟨a,hw,y,hy,hl',hr'⟩
  obtain ⟨N,_⟩ := reducedPrime (R.E i.castSucc)
  obtain ⟨K⟩ := WallChart.Joint.coordinates hg J N.comparison
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
  intro Q hv hE
  apply total B hl Q hv
  exact Sector.interior B st.dlt.1.2.1.1 hi he hq hc hg K hj (tr.trans B.tracks) hl M.comparison Q hE

theorem pass {p : ℕ} [CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X)
    (hc : Retained C) (hg : G.Valid) (st : Status D T w i.castSucc)
    (hR : Starts C R) (tr : Tracks R T) (ho : Origin D T st.K st.B)
    (A : Datum T i) (he : A.H = Sector.polar F w T.E i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor)
    (hf : WallPair.AdjacentFibres A) :
    ∃ (U : FanModel F W) (s : Status D U w i.succ),
      Origin D U s.K s.B ∧ Tracks R U ∧ Nonempty (A.Opposite U) := by
  obtain ⟨U,⟨B⟩⟩ := WallPair.opposite hp dim prior range D A st.test rfl rfl hf h
  let P : Passage T U i :=
    ⟨st.dlt.1.2.1.1,B.target,A.V,A.g,B.h,A.v,A.M,A.comm,B.comm,A.proper.1,B.small,A.proper.2.1,
      B.contr,A.wallClass.1,A.negative.1,B.ample,B.same,current hc hg st hR tr B he⟩
  obtain ⟨g⟩ := Diagram.existsDiagram P
  have hm : PullsTo A.g A.M (Sector.polar F w T.E i) := he ▸ A.wallClass.2
  obtain ⟨s,hs⟩ := advance g st hm
  exact ⟨U,s,hs ho,tr.trans B.tracks,⟨B⟩⟩

end BCHM.Comparison.Sector
end
