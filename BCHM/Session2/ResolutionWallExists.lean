module

public import BCHM.Types.Induction
public import BCHM.Session2.ResolutionWallAxes
import BCHM.Session2.ResolutionPencilGlobal
import BCHM.Session2.WallAffine
import BCHM.Session2.WallReached
import BCHM.Session2.WallMargins
import BCHM.Session4.ExDimension
import BCHM.GraphsSteps
import BCHM.Session3.GStepsFloor
import Mathlib.Tactic.Abel

/-! Finite generation of a negative floor produces the opposite
small model and all the geometric data for a wall passage. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open Session1 FanDescent
variable {k : Type u} [Field k] {X Y V W : Variety k}
    {m : ℕ} {F : Fan m} {T : FanModel F W} {i : Fin m}

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

private theorem source (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim T.Y.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (hd : InRange p T.Y) (A : WallChart.Datum T i)
    (L : WallNumbers.Test F i T.Y W) (he : L.E = T.E) (hl : L.L = -T.total) :
    Source A.g (T.E i.castSucc) := by
  have hy := L.dlt.1.2.1.1
  refine ⟨hy,A.proper.2.1.2.1,T.fac,A.proper.1,A.proper.2.2,A.negative.2,fun H hq hz => ?_⟩
  have hn := (nefCurveCriterion A.g.f A.g.projective hy H
    (realCartierOfFactorial T.fac _)).mpr fun C h => (hz C h).ge
  have ha : Ample A.g.f L.L := hl.symm ▸ A.negative.1
  let B := (∑ j, (L.E j).divisor) + L.B
  have hadj : Ample A.g.f (-(L.K + B)) := by
    have hp' : QPrincipal (-(L.K + B + (L.κ : ℝ) • L.L)) := by
      have hQ : QPrincipal (L.K + B + (L.κ : ℝ) • L.L) := by
        unfold B
        rw [← add_assoc L.K]
        exact L.adjoint
      obtain ⟨n,t,hn,ht⟩ := hQ
      refine ⟨n,t⁻¹,hn,inv_ne_zero ht.1,fun P => ?_⟩
      rw [smul_neg,Finsupp.neg_apply,show (n • (L.K + B + (L.κ : ℝ) • L.L)) P = _ from ht.2 P]
      simp only [ord,Scheme.ord_inv,Int.cast_neg]
    convert ampleTranslate A.g hy _ _ (scaled A.g ha (L.κ : ℝ) (by exact_mod_cast L.positive)) hp' using 1
    abel
  have hE : Ample A.g.f (-(L.E i.castSucc).divisor) := by rw [he];exact A.negative.2
  refine Graphs.generateFloorOfThrough hp hd T.fac dim prior A.g.f A.g.projective L.K B H L.dlt
    (L.E i.castSucc) (WallNumbers.floor L) hq hn ?_ 1 one_pos ?_
  · simpa only [sub_eq_add_neg,add_comm] using ampleAddNef _ A.g.projective hy _ _ hadj hn
  · simpa [sub_eq_add_neg,add_comm] using ampleAddNef _ A.g.projective hy _ _ hE hn

variable {D : TwoFloors X W} {C : Crossing D}

theorem opposite (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X) (D : TwoFloors X W)
    (A : WallChart.Datum T i) (L : WallNumbers.Test F i T.Y W)
    (he : L.E = T.E) (hl : L.L = -T.total) (hadj : AdjacentFibres A)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, Nonempty (A.Opposite U) := by
  have hdim : InRange p T.Y := by
    refine ⟨range.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact range.2
  have hs := source hp ((Session4.dimensionOfModification T.f).trans
      ((Session4.dimensionOfModification D.f).symm.trans dim)) prior hdim A L he hl
  obtain ⟨R,hR,_⟩ := pushforwardUnique A.g hs.base hs.normal (T.E i.castSucc).divisor
  have hi : IntegralDiv R := by
    intro P
    obtain ⟨Q,hQ,_⟩ := A.g.primeOver hs.base P
    rw [← hR P Q hQ]
    exact primeIntegral _ Q
  obtain ⟨Y,b,G,hy,hb,hg,ha⟩ := PencilReturn.globalModel A.g hs.base hs.small hi hR h
  refine transport A hadj hs b hy hb G ?_ ha
  intro P Q he
  let L : Prime A.V := ⟨_,hb Q⟩
  exact (hR L P he).trans (hg L Q rfl).symm

theorem «exists» (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1)) (range : InRange p X) (_hd : 3 ≤ topologicalKrullDim X.S)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (i : Fin m) (T : FanModel F W) (ht : Reached C i.castSucc T) (A : WallMap T i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, Nonempty (WallPair A U) := by
  obtain ⟨s⟩ := stateOfReached rank pos hc ht
  have ha := adjacentFibresOfCover (WallChart.datum A) s.dlt.1.2.1.1 (WallChart.covers A s pos)
  obtain ⟨U,⟨R⟩⟩ := opposite hp dim prior range D (WallChart.datum A) (WallNumbers.standard (s.stage pos))
    rfl rfl ha h
  exact ⟨U,⟨⟨R.target,R.h,R.comm,R.small,R.contr,R.ample,R.same⟩⟩⟩

end BCHM.Comparison.WallPair
end
