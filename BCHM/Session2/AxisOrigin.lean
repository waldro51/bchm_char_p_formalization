module

public import BCHM.Session2.WallReached
public import BCHM.Session2.WallView
import BCHM.Session2.WallMatch
import BCHM.Session2.WallOpposite
import BCHM.Session2.WallContraction
import BCHM.Session2.WallNumbers
import BCHM.Session2.WallStart
import BCHM.Session2.WallTransit

/-! Recover the chart of the original first wall from the completed chain. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}

theorem alongChain (B : Fin (m+1) → FanModel F W) (l : Fin (m+1))
    (hn : ∀ j ≤ l, IsNormal (B j).Y.S)
    (ha : ∀ j : Fin m, j.castSucc < l → Advances (B j.castSucc) (B j.succ) j) :
    Tracks (B 0) (B l) := by
  induction l using Fin.induction with
  | zero => exact selfTracks _
  | succ j ih =>
    have hj : j.castSucc < j.succ := Nat.lt_succ_self _
    refine (ih (fun l hl => hn l (hl.trans hj.le)) (fun l hl => ha l (hl.trans hj))).trans ?_
    obtain ⟨V,g,h,v,M,eg,eh,sg,sh,cg,ch,_,amp,_,old,new,same,cur⟩ := ha j hj
    exact step (i := j) ⟨hn _ hj.le,hn _ le_rfl,V,g,h,v,M,eg,eh,sg,sh,cg,ch,amp,
      old,new,same,cur⟩

theorem originChart (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (ht : Reached C (Fin.last m) U) :
    ∃ R : FanModel F W, Starts C R ∧ Tracks R U ∧ ∀ i : Fin m, i.val = 0 →
      ∃ Y : Variety k, Nonempty (View R i Y) := by
  have := D.affine
  obtain ⟨B,h₀,rfl,hn,ha⟩ := ht
  refine ⟨B 0,h₀,alongChain B _ hn ha,fun i hi => ?_⟩
  have he : i.castSucc = 0 := Fin.ext hi
  have hs : Starts C (B i.castSucc) := by rw [he];exact h₀
  obtain ⟨s⟩ := WallStart.initialState hr pos hc _ hs
  have hs' : Nonempty (WallStart.State D (B i.castSucc) i.castSucc) := by
    have e : ∀ l, l = (0 : Fin (m+1)) → Nonempty (WallStart.State D (B i.castSucc) l) := by
      rintro _ rfl
      exact ⟨s⟩
    exact e _ he
  obtain ⟨s'⟩ := hs'
  obtain ⟨V,g,_,v,M,eg,_,sg,_,cg,_,rank,amp,pull,old,_⟩ := ha i (Fin.castSucc_lt_last i)
  have neg := (WallNumbers.positive (WallNumbers.standard (s'.stage pos)) g v cg.2.1 eg amp pull).2
  let A : WallMap (B i.castSucc) i := ⟨V,g,v,M,eg,⟨sg,cg,rank⟩,⟨amp,pull⟩,⟨old,neg⟩⟩
  obtain ⟨Y,_,H,_⟩ := view A (hn _ (Fin.le_last _)) (selfTracks _)
  rw [he] at H
  exact ⟨Y,⟨H⟩⟩

end BCHM.Comparison.Axis
end
