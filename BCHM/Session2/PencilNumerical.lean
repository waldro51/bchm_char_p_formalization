module
public import BCHM.Session2.PencilNumericalPositive
public import BCHM.Session2.PencilNumericalCurve
public import BCHM.Session2.PencilNumericalAxis
import BCHM.Session2.PencilAffine

/-! Numerical conclusions on the normalized graph of the pencil. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C}

theorem result (hr : RankOne D.f.f) (B : Pencil J) (hy : QFactorial B.Y) (hf : Small B.f)
    (he : ∀ Q : Prime B.Y, Order.coheight (B.r.f Q.val) ≠ 1 → Q = B.E)
    (S A : Prime B.Y) (hs : B.r.f S.val = D.S.val) (ha : B.r.f A.val = D.A.val)
    (hs' : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (hμ : Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ)) :
    RankOne B.f.f ∧ Ample B.f.f (-B.P) ∧ ∀ K Δ : Divisor B.Y,
      PullsTo B.r (D.K+D.S.divisor+D.A.divisor+D.B)
        (K+S.divisor+A.divisor+B.E.divisor+Δ) →
      ∀ δ : ℚ, 0 < δ → δ < 1 →
        Ample B.f.f (-(K + ((1-(δ:ℝ)) • (S.divisor + A.divisor) + B.E.divisor + Δ))) := by
  have hsa : S ≠ A := by
    rintro rfl
    exact D.distinct (Subtype.ext (hs.symm.trans ha))
  obtain ⟨hz,hz',hU⟩ := axisData hy hf hsa hμ
  obtain ⟨F,hv,hn⟩ := liftFloor hr S hs _ (PencilExpansion.regionAffine B false) hU
  have h := rank hr hy he hs' hz hv hn
  exact ⟨h,polarization hy h hv hn,fun K Δ hk δ _ _ =>
    adjoint hy h hv hn (hz F hv) (hz' F hv) K Δ hk δ⟩

end BCHM.Comparison.PencilNumerical
end
