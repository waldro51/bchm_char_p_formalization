module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.MovFitted
import BCHM.Effective
import BCHM.Session4.ExDimension
import BCHM.Session4.Extraction
import BCHM.Session5.MovRay
import BCHM.Session5.MovRayCost
import Mathlib.Tactic.Linarith

/-! For a sufficiently small new parameter, choose the effective model
of the tilt and apply the two numerical estimates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1 MovingJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {t s m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S}

set_option maxHeartbeats 2500000 in
theorem fitAt {p n : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hd : topologicalKrullDim X.S = n) (hn : 0 < n) (hz : z ≠ genericPoint Z.S)
    (D : Chart T G z) (N : Chart S G' z) (hg : Induced S G')
    (hη : 0 < η) (hm : 0 < m) (hk : η/t < m)
    (hbound : BoundAt T.b T.L D.y (6*(n:ℝ)*t/η))
    {K B : Divisor T.φ.Y} (v : Place T.φ.Y) (hv : T.g v.center = D.y)
    (hframe : TransformsTo T.φ P.K K) (ha : (2*η) • T.H ≤ B)
    (hb : Big T.φ.ρ (B - (2*η) • T.H))
    (h : BPF.OnlyPlace K B v) (h' : BPF.OnlyPlace K (B+(m*s) • T.H) v)
    (hrel : RelLinEq T.φ.ρ (K+B) (m • T.D))
    (q : Transition T S) (hlt : s < t) :
    Nonempty (Fitted D v m η (2*(m+m)) S G') := by
  obtain ⟨J,r,E,hv',hval⟩ := carry q hlt hm D.corr N.corr D.misses N.misses
    v hv hframe ha hb h h' hrel
  have hs : InScope p S.φ.Y := ⟨hr.1,by
    rw [← Session4.dimensionOfModification S.φ.b,Session4.dimensionOfModification S.φ.a]
    exact hr.2⟩
  obtain ⟨A⟩ := extract hp hs S.model.1 J.only J.klt
  obtain ⟨R⟩ := tilt J A hη (N.nongeneric hz) N.misses hg
  have hr' : InScope p A.Y := ⟨hs.1,by rw [Session4.dimensionOfModification A.a];exact hs.2⟩
  obtain ⟨φ,hφ⟩ := effectiveModel (J.contracted A).1 hp hr' A.qfact R.K R.B R.klt R.big R.eff
  obtain ⟨M⟩ := modelOfTilt R hm hη N.misses φ hφ
  obtain ⟨J'⟩ := diagram D N v M rfl r E hv' hval
  have h₀ : 0 ≤ 6*(n:ℝ)*t/η :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) T.pos.le) hη.le
  exact ⟨⟨N,J,A,R,M,J',M.bound hp hr hd hn N.closed hm hη T.pos hk
    (J'.cost hlt h₀ hbound)⟩⟩

end BCHM.NV.MovingPlace
end
