module

public import BCHM.Session2.PencilNumericalLine
public import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical classes on the pencil. Pushing forward and pulling back
loses only a multiple of the exceptional prime. The old class is itself
a multiple of that prime on curves contracted by the new morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

theorem overBase (B : Pencil J) {F : Curve B.Y} (hv : F.Vertical B.f.f) :
    F.Vertical (B.r.f ≫ D.f.f) := by
  rw [← B.comm]
  exact fun x y => congrArg B.s.f (hv x y)

theorem negative {F : Curve B.Y} (hv : F.Vertical B.f.f)
    (hn : ∃ x y : F.T.S, B.r.f (F.f x) ≠ B.r.f (F.f y)) :
    degree (curveImage B.r F hn) D.S.divisor < 0 := by
  have hx := D.dlt.1.2.1.1
  have h := positive hx D.negative
    (show (curveImage B.r F hn).Vertical D.f.f from overBase B hv)
  rwa [degreeNeg hx _ (realCartierOfFactorial D.factorial _),neg_pos] at h

theorem rank (hr : RankOne D.f.f) (hy : QFactorial B.Y)
    (he : ∀ Q : Prime B.Y, Order.coheight (B.r.f Q.val) ≠ 1 → Q = B.E)
    {S : Prime B.Y}
    (hs : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (hz : ∀ E : Curve B.Y, E.Vertical B.f.f → degree E S.divisor = 0)
    {F : Curve B.Y} (hv : F.Vertical B.f.f)
    (hn : ∃ x y : F.T.S, B.r.f (F.f x) ≠ B.r.f (F.f y)) :
    RankOne B.f.f := by
  have hx := D.dlt.1.2.1.1
  have rc := realCartierOfFactorial D.factorial
  have ry := realCartierOfFactorial hy
  have hneg := negative hv hn
  have h₁ (E : Curve B.Y) (hv' : E.Vertical B.f.f) :
      degree E (S.divisor + J.a • B.E.divisor) = J.a * degree E B.E.divisor := by
    rw [addDegree B.gx.1 E (ry _) (ry _),hz E hv',zero_add,
      ← Nat.cast_smul_eq_nsmul ℝ,degree_smul B.gx.1 E (ry _)]
  refine ⟨B.E.divisor,ry _,?_,fun M _ => ?_⟩
  · intro h
    have hd : degree F B.E.divisor = 0 := by simpa using h.2 F hv
    rw [← degreePullNonconstant B.r hx B.gx.1 F hn (rc _) hs,h₁ F hv,hd,mul_zero] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨L,hL,_⟩ := pushforwardUnique B.r hx B.gx.1 M
  obtain ⟨G,hG,_,hG'⟩ := pullbackExists hx B.gx.1 B.r L (rc _)
  let c := M B.E - G B.E
  have e : M = G + c • B.E.divisor := by
    ext P
    by_cases h : P = B.E
    · subst P
      simp [c,Prime.divisor]
    have hc : Order.coheight (B.r.f P.val) = 1 := by_contra fun h' => h (he P h')
    have h' := (hL ⟨_,hc⟩ P rfl).trans (hG' ⟨_,hc⟩ P rfl).symm
    simpa [Prime.divisor,Ne.symm h] using h'
  obtain ⟨t,ht⟩ := proportional hx hr
    (show (curveImage B.r F hn).Vertical D.f.f from overBase B hv) (rc _) hneg.ne (rc L)
  refine ⟨t*(J.a:ℝ)+c,ry _,fun E hE => ?_⟩
  have htwo : degree E (G - t • (S.divisor + J.a • B.E.divisor)) = 0 := by
    apply degreePullOfVertical B.r hx B.gx.1 (rc _) (pullsSub B.r hG (pullsSmul B.r hs t))
      (fun v => v = 0) rfl _ E (overBase B hE)
    intro U hU
    rw [degreeSub hx U (rc _) (rc _),degree_smul hx U (rc _),ht U hU,sub_self]
  rw [degreeSub B.gx.1 E (ry _) (ry _),degree_smul B.gx.1 E (ry _),h₁ E hE] at htwo
  rw [e,degreeSub B.gx.1 E (ry _) (ry _),addDegree B.gx.1 E (ry _) (ry _),
    degree_smul B.gx.1 E (ry _),degree_smul B.gx.1 E (ry _),sub_eq_zero.mp htwo]
  ring

end BCHM.Comparison.PencilNumerical
end
