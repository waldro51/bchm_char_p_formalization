module

public import BCHM.Session2.AxisCompare
public import BCHM.Session2.AxisNonzero
public import BCHM.Session2.AxisOrigin
import BCHM.Session2.ResolutionPencilNormalization
import BCHM.Session2.ResolutionPencilPatch
import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallJoint
import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallPolar
import BCHM.Session2.WallUpper
import BCHM.Session2.WallValues
import BCHM.Session2.WallRecords
import BCHM.Session2.Sections
import BCHM.Session4.ExDimension
import BCHM.Adjunction

/-! Return the common comparison generators from each normalized prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}

theorem onAxis (s : WallStart.State D U (Fin.last m)) (ht : Reached C (Fin.last m) U)
    (pos : 0 ≤ D.ρ) (hc : Retained C) (hg : G.Valid)
    (M : WallChart.Marked S G) (A : Source S G n)
    (a : InitialMap C R q) (tr : Tracks R U) (hl : OldFrame C U L)
    (hv : ∀ i : Fin m, i.val = 0 → ∃ Y : Variety k, Nonempty (View R i Y))
    (μ : Normalization (U.E i.castSucc) Z) : Compared L A μ := by
  by_cases hi : i.val = 0
  · obtain ⟨Y,⟨B⟩⟩ := hv i hi
    obtain ⟨P⟩ := polar B C
    exact first s ht a tr hl hi M P μ A
  obtain ⟨y,hy,h₁,h₂⟩ := WallChart.adjacent a i
  let J : Joint C R q i := ⟨a,Nat.pos_of_ne_zero hi,y,hy,h₁,h₂⟩
  obtain ⟨N,_⟩ := reducedPrime (R.E i.castSucc)
  obtain ⟨K⟩ := Joint.coordinates hg J N.comparison
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
  exact interior s ht pos hc hg K hj tr hl μ A

theorem liftAxis {p : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (s : WallStart.Frame D U)
    (μ : Normalization (U.E i.castSucc) Z)
    (hz : L (U.E i.castSucc) = 0) (A : Source S G n)
    (hc : Compared L A μ) (x : U.Y.S) (he : (U.E i.castSucc).val ⤳ x) :
    PencilReturn.At (U.E i.castSucc) L (fun j => image U D (A.f j)) n x := by
  have hr : InRange p U.Y := by
    refine ⟨hd.1,?_⟩
    rw [Session4.dimensionOfModification U.f,← Session4.dimensionOfModification D.f]
    exact hd.2
  have hE : ((∑ j, (U.E j).divisor) + s.B) (U.E i.castSucc) = 1 := by
    rw [Finsupp.add_apply,s.small.2.1,add_zero,Finsupp.finsetSum_apply,
      Finset.sum_eq_single i.castSucc]
    · simp [Prime.divisor]
    · intro j _ hj
      simp [Prime.divisor,U.distinct.ne hj]
    · simp
  obtain ⟨M,v,hM,hv,h⟩ := hc
  have hy := s.dlt.1.2.1.1
  have hl := PencilReturn.liftInTwo hp hr μ s.dlt hE
  refine restore hy μ v hv h ?_
  intro m b t ht hres hg
  exact PencilReturn.At.ofChart hp hy μ hl (U.fac _ (primeIntegral _))
    (PencilReturn.image μ) hz hM t ht hres hg.1 hg.2 x he.mem_closure

end BCHM.Comparison.Axis
end
