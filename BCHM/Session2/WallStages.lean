module

public import BCHM.Types.Induction
public import BCHM.Session2.WallReached
import BCHM.Session2.WallOpposite
import BCHM.Session2.WallZero
import BCHM.Session2.WallInterior
import BCHM.Session2.AxisGlobal
import BCHM.Session2.FinalFan

/-! The initial and interior wall tests and generation on the final axes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ}
variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}

section FanSteps
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    {d₀ : ℕ} (dim : topologicalKrullDim X.S = d₀) (prior : BCHM.Through.{u} p (d₀-1))
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ)
include alg ch hp dim prior hd hn hr pos

-- @supports fan:initial
-- @proof fan:oppositeStart | 5046 | research
/-- For strictly opposite signs a sufficiently large first neighbour makes
the length-one jet test work for all first walls independently of later rays. -/
theorem oppositeInitial (C : Crossing D) (h : 0 < D.ρ) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
  exact WallChart.opposite hp dim prior hd hn hr C h

-- @supports fan:initial
-- @proof fan:zeroStart | 5024 | research
/-- In degree zero a common denominator from the punctured flip is cleared
at a sufficiently distant first neighbour before subdividing the remaining fan. -/
theorem zeroInitial (C : Crossing D) (h : D.ρ = 0) (off : OffSecond D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
  exact WallChart.zeroSlope hp dim prior hd hn hr C h off

-- @supports jet:interior
-- @proof jet:wallOpen | 5288 | research
/-- At an interior wall a single affine chart of the wall base contains
the nontrivial fibres. On it, generators from one of the two old targets
give jets of length the larger coordinate of the current ray. -/
theorem interiorJets (hc : Retained C) (G : Cut C) (hg : G.Valid)
    (R : Side C D.S) (U : Side C D.A) (hs : G.OnSide R 0 1 C.u) (ha : G.OnSide U 1 0 C.t)
    (hr' : R.Valid) (hu : U.Valid) (b : ℕ) (hb : 0 < b)
    (hS : SourceWeight G R b) (hA : SourceWeight G U b)
    (i : Fin m) (hi : 0 < i.val) (T : FanModel F W)
    (ht : Reached C i.castSucc T) (A : WallMap T i) :
    IsIso A.g.f ∨ ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : WallBase Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      (∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ Set.range (⇑j)) ∧
      j B.E.val = A.g.f (T.E i.castSucc).val ∧
      (B.d : ℚ) / B.e = slope D.ρ (F.v i.succ) ∧
      B.Jets b (max (F.v i.castSucc).1 (F.v i.castSucc).2) := by
  exact WallChart.interior hr pos hc G hg R U hs ha hr' hu b hb hS hA i hi T ht A

-- @supports fan:union fan:theorem
-- @proof fan:axes | 5138 | research
/-- The old generating system and its restrictions to the common cut
agree on consecutive reduced axes after taking powers and generate the
weight on the reduced union of all passed primes. -/
theorem finalAxes (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) : GeneratedOn T.total (support T.total) := by
  exact Axis.generated hp dim prior hd hn hr pos hc T ht

-- @supports fan:union fan:theorem
-- @proof fan:finalNef | 5105 | hard
/-- After passing the last wall the total transform is nef and subtracting
an effective divisor of the same support leaves an ample class. -/
theorem finalNef (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) :
    Nef T.f.f T.total ∧ ∃ E : Divisor T.Y, QCartier E ∧ 0 ≤ E ∧
      support E = support T.total ∧ Ample T.f.f (T.total-E) := by
  have hgen := finalAxes hp dim prior hd hn hr pos hc T ht
  obtain ⟨R,_,rfl,hN,hstep⟩ := ht
  have hm := F.size
  let i : Fin m := ⟨m-1,by omega⟩
  have hi : i.succ = Fin.last m := by ext; simp [i]; omega
  have ha := hstep i (Fin.castSucc_lt_last _)
  rw [hi] at ha
  exact FinalFan.last _ _ i hi (hN _ (Fin.le_last _)) (hN _ le_rfl) ha hgen

end FanSteps

end BCHM.Comparison
end
