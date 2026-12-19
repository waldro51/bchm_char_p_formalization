module

public import BCHM.Types.Induction
public import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallJoint
import BCHM.Session2.WallOpposite
import BCHM.Session2.WallMatch
import BCHM.Session2.WallView
import BCHM.Session2.WallPolar
import BCHM.Session2.ComparisonSides
import BCHM.Adjunction

/-! The weight is nef on the component just passed by the flip. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {m : ℕ} {F : Fan m} {p : ℕ} [CharP k p]

theorem WallPair.current (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X)
    (hd : 3 ≤ topologicalKrullDim X.S) (_rank : RankOne D.f.f) (pos : 0 ≤ D.ρ)
    (hc : Retained C) (i : Fin m) (T : FanModel F W) (ht : Reached C i.castSucc T)
    (A : WallMap T i) (U : FanModel F W) (R : WallPair A U) :
    ∀ Q : Curve U.Y, Q.Vertical U.f.f → Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus →
      0 ≤ degree Q U.total := by
  have ht' : IsNormal T.Y.S := by
    obtain ⟨B,_,rfl,h,_⟩ := ht
    exact h _ le_rfl
  obtain ⟨O,ho,tr⟩ := origin ht
  obtain ⟨q,a⟩ := initialMap ho
  have tr' := tr.trans R.tracks
  obtain ⟨L,hl⟩ := oldFrame C U
  obtain ⟨M,_⟩ := reducedPrime (U.E i.castSucc)
  intro Q hv hq
  apply R.total hl Q hv
  by_cases hi : i.val = 0
  · have := D.affine
    obtain ⟨S,G,⟨J⟩⟩ := marking hp dim prior range hd hc
    obtain ⟨Y,_,H,_⟩ := view A ht' tr
    obtain ⟨P⟩ := polar H C
    exact R.first ht' a tr' hl hi J P M.comparison Q hq
  obtain ⟨S,V,E,B,h,hs,hv'⟩ := pltTargets hp dim prior range hd C hc
  obtain ⟨G,_,_,hg⟩ := identifyCuts hc S V E B h hs hv'
  obtain ⟨y,hy,hl',hr'⟩ := WallChart.adjacent a i
  let J : WallChart.Joint C O q i := ⟨a,Nat.pos_of_ne_zero hi,y,hy,hl',hr'⟩
  obtain ⟨N,_⟩ := reducedPrime (O.E i.castSucc)
  obtain ⟨K⟩ := WallChart.Joint.coordinates hg J N.comparison
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
  exact R.interior ht' (slopeNonneg _ pos) hc hg K hj tr' hl M.comparison Q hq

end BCHM.Comparison
end
