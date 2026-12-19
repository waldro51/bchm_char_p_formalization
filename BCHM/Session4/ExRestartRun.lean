module

public import BCHM.Session4.InductionBound
public import BCHM.Directed
import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical
universe u v
namespace BCHM.Session4

variable {k : Type u} [Field k] {W U : Variety k} {q : W.S ⟶ U.S}

/-- The graph of a nonpositive dlt comparison carries the data for a
restart when its fractional ample summand survives on the target. -/
theorem restartFromComparison (φ : BirationalContraction q) (hq : ProjectiveOver q)
    (hW : QFactorial W) (hY : QFactorial φ.Y) (L G A : Divisor W) (h : Dlt L G)
    (K B C A' : Divisor φ.Y) (h' : Dlt K B) (v : ℝ)
    (hK : TransformsTo φ L K) (hB : TransformsTo φ G (B+v • C))
    (A₀ B₀ : Divisor φ.W) (hA₀ : PullsTo φ.a (L+G) A₀)
    (hB₀ : PullsTo φ.b (K+B+v • C) B₀) (hle : B₀ ≤ A₀)
    (hA : 0 ≤ A) (hAc : QCartier A) (hAa : Ample q A) (hAf : A ≤ Fraction G)
    (hAt : TransformsTo φ A A') (hA'f : A' ≤ Fraction B) :
    Restart (⟨φ.Y,φ.ρ,φ.projective,hY,K,B,C,h'⟩ : Stage U) v := by
  refine ⟨W,φ.W,q,φ.a,φ.b,L,G,A,A',φ.normalW,hq,hW,h,φ.overBase,?_,hK,hB,
    ⟨A₀,B₀,hA₀,hB₀,hle⟩,hA,hAc,hAa,hAf,hAt,hA'f⟩
  exact fun E hE hE' => hE (φ.noExtraction E hE')

/-- Directed restart termination excludes a family of floor-negative
successors from a stage with suitable nonpositive comparison data. -/
theorem noFloorSuccessorsAfterRestart [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {S : Type v} (stage : S → Stage U) (upper : S → ℝ) (s₀ : S) (hr : InScope p (stage s₀).X)
    (hControl : 0 ≤ (stage s₀).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (stage s₀).C ≤ Fraction (stage s₀).B)
    (hRestart : Restart (stage s₀) (upper s₀)) :
    ¬ (∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) := by
  intro next
  choose F hFpos hFle w hw using next
  let seq : ℕ → S := Nat.rec s₀ (fun _ s => F s)
  let r : Run U := {
    s := stage ∘ seq
    u := fun i => upper (seq (i+1))
    pos := fun i => hFpos (seq i)
    mono := antitone_nat_of_succ_le (fun i => hFle (seq (i+1)))
    w := fun i => w (seq i) }
  have hAvoid := restartTermination hp r hr hControl (upper s₀) (hFle s₀) hRestart
  obtain ⟨i,hi⟩ := hAvoid.exists
  exact Directed.negativeMeets hp r hr.inRange i (hw (seq i)) hi

end BCHM.Session4
end
end
