module

public import BCHM.Session5.MatrixUniform

/-! The prime-characteristic specialization of the common twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {H L : Divisor X}

theorem boundedPositive {p : ℕ} [CharP k p] (_hpr : p.Prime)
    (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hh : VeryAmple H) (hc : Cartier L) (hz : AbsTrivial L) :
    ∃ m : ℕ, 0 < m ∧
      let D := m • H + m • H
      ∀ j : ℕ, ∃ M : Fin (hZero D) → Fin (hZero D) → X.F,
        RankOneMatrix D M ∧ Factors M (m • H + j • L) (m • H - j • L) := by
  exact bounded hn hp hh hc hz

end BCHM.NR.Matrices
end
