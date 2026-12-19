module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExFloorProgramCore
public import BCHM.Session4.ExRayWall
import BCHM.Session4.ExRunRecursion

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

theorem floorProgramInputOfFlip {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (start : Stage U) (hstart : InScope p start.X) (hFlip : FloorFlipInput (p := p) U) : FloorProgramInput p start where
  next s _ he v hv hl _ _ hn hneg hf := nextFloorWall hp s (hstart.of_le he.le) v hv hl hn hneg hf
    (fun Z f hc hs hrk ha P hP hPneg => hFlip s Z f (hstart.of_le he.le) hc hs hrk ha P hP hPneg)
  stop r _ he hc u hu hD hA := (directedTermination hp r (hstart.of_le he.le) hc u hu hD hA).2

/-- Termination with a fixed offset. The lower, unshifted adjoint supplies
both the floor-supported effective representative and the strict comparison. -/
theorem shiftedFloorProgram {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (start : Stage U)
    (hr : InScope p start.X) (hFlip : FloorFlipInput (p := p) U) (M : Divisor start.X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hNum : NumEq start.π (start.D-δ • start.C) M)
    (hFloor : ∀ P, M P ≠ 0 → start.B P = 1) (upper : ℝ) (hUpper : 0 < upper)
    (hNef : Nef start.π (start.D+upper • start.C))
    (hControl : 0 ≤ start.C ∧ ∃ ε : ℝ, 0 < ε ∧ ε • start.C ≤ Fraction start.B)
    (hLimit : ∀ u ∈ Set.Icc 0 upper,
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C)) :
    ∃ (φ : BirationalContraction start.π) (L G C N : Divisor φ.Y),
      QFactorial φ.Y ∧ Dlt L G ∧ TransformsTo φ start.K L ∧ TransformsTo φ start.B G ∧
      TransformsTo φ start.C C ∧ TransformsTo φ M N ∧ Nef φ.ρ (L+G) ∧
      Negative φ (start.D-δ • start.C) (L+G-δ • C) ∧
      (∀ E P, φ.a.f E.val = P.val → Exceptional φ.b E → 0 < M P) := by
  exact shiftedFloorProgramWith start hr.inRange (floorProgramInputOfFlip hp start hr hFlip)
    M δ hδ hM hNum hFloor upper hUpper hNef hControl hLimit

/-- A controlled scaling program whose effective representative is
supported on the floor ends on a strict nef dlt model. -/
theorem floorSupportedProgram {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (start : Stage U)
    (hr : InScope p start.X) (hFlip : FloorFlipInput (p := p) U) (M : Divisor start.X)
    (hM : 0 ≤ M) (hNum : NumEq start.π start.D M) (hFloor : ∀ P, M P ≠ 0 → start.B P = 1)
    (upper : ℝ) (hUpper : 0 < upper) (hNef : Nef start.π (start.D+upper • start.C))
    (hControl : 0 ≤ start.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • start.C ≤ Fraction start.B)
    (hLimit : ∀ u ∈ Set.Icc 0 upper,
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C)) :
    ∃ φ : BirationalContraction start.π, StrictDlt φ start.K start.B M := by
  obtain ⟨φ,L,G,_,_,hfac,hpair,hK,hB,_,_,hn,hneg,hloss⟩ :=
    shiftedFloorProgram hp start hr hFlip M 0 le_rfl hM (by simpa using hNum)
      hFloor upper hUpper hNef hControl hLimit
  exact ⟨φ,hfac,L,G,hpair,hK,hB,hn,by simpa only [zero_smul,sub_zero] using hneg,hloss⟩

end BCHM.Session4
end
end
