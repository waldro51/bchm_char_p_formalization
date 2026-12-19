module

public import BCHM.Divisors

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace BCHM.Session5
universe u
variable {k : Type u} [Field k] {X U : Variety k} {D : Divisor X}

theorem principalTwist {f : X.F} (h : Principal D f) (π : X.S ⟶ U.S) : BaseTwist π D := by
  refine ⟨fun _ => ⟨⊤, f, trivial, h.1, fun P _ => h.2 P⟩, PUnit, fun _ => ⊤, fun _ => f,
    by simp, fun _ => ⟨h.1, fun P _ => h.2 P⟩, fun _ _ => 1, ?_, ?_⟩
  · intro i j x h l hl
    simp
  · intro i j _
    simp [h.1]

end BCHM.Session5
