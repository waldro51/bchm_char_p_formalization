module

public import BCHM.Session4.LengthThroughCore
public import BCHM.GenericFibre

/-! The current-dimensional length bound, using the nonbig support
theorem on the geometric generic fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {X U : Variety k} {π : X.S ⟶ U.S}

theorem nonbigLength (hp : p.Prime) : NonbigLength k p n :=
  fun hx hf => Generic.nonbigSupport hx hf hp

theorem realLengthOfThrough (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (K B : Divisor X) (h : LC K B) (α : CurveClass X) (he : Extremal π α)
    (hn : α (K+B) < 0) :
    RationalGenerator π (K+B) n α ∧
    ((∃ M, 0 ≤ M ∧ RCartier M ∧ α M < 0) → RationalGenerator π (K+B) (n-1) α) := by
  exact realLengthOfThroughWith hp hr hπ hd ih flip (nonbigLength hp) K B h α he hn

theorem rationalSupportOfThrough (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (K B : Divisor X) (h : LC K B) (α : CurveClass X) (he : Extremal π α)
    (hn : α (K+B) < 0) :
    ∃ L, QCartier L ∧ SupportsRay π L α ∧ Ample π (L-(K+B)) := by
  exact supportFromLength hπ h.2.1.1 h.2.1.2.2 he hn n
    (fun β hβ hn' => (realLengthOfThrough hp hr hπ hd ih flip K B h β hβ hn').1)

theorem lengthInOfThrough (hp : p.Prime) (hr : max 5 n < p)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n) : LengthIn k n :=
  lengthInOfThroughWith hp hr ih flip (nonbigLength hp)

end BCHM.Session4
end
