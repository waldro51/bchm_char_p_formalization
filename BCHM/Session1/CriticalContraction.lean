module

public import BCHM.Session1.CriticalLength
public import BCHM.Session1.CriticalGeneration
public import BCHM.Session3.GStepsContract
import BCHM.Graphs

/-! The floor contraction and rank-one descent constructions from Session 3
take separate length and generation theorems. For ambient dimension p we
supply both by adjunction in dimension p − 1. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W U : Variety k} [alg : IsAlgClosed k]
    {p : ℕ} [ch : CharP k p]
include alg ch

theorem criticalLengthOn (hp : p.Prime) (hd : ThroughChar p X) : LengthOn X := by
  intro U m hm
  exact Bounded.OrdinaryMarks.criticalLength hp hd.1 (hd.bound hm) hm

theorem criticalGenerationOn (hp : p.Prime) (hd : ThroughChar p X) : GenerationOn X := by
  intro U hX
  exact criticalGenerateFloor hp hd hX

theorem supportingDivisorCritical (hp : p.Prime) (hd : ThroughChar p X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ L : Divisor X, QCartier L ∧ Nef π L ∧ SemiampleQ π L ∧ Ample π (L-(K+B)) ∧
      ∀ β ∈ Cone π, β L = 0 ↔ OnRay α β := by
  obtain ⟨L,hq,hn,hs,ha,_,hl⟩ := support_big (criticalLengthOn hp hd)
    (criticalGenerationOn hp hd) hX π hπ K B h α he hf hnD
  exact ⟨L,hq,hn,hs,ha,hl⟩

/-- Contract the negative floor ray by a birational contraction of rank one.
Every rational Cartier divisor of degree zero on the ray descends up to a
positive multiple. A divisorial step has a rationally factorial target. -/
theorem contractFloorCritical (hp : p.Prime) (hd : ThroughChar p X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B : Divisor X) (h : Dlt K B)
    (α : CurveClass X) (he : Extremal π α) (hf : SeesFloor B α) (hnD : α (K+B) < 0) :
    ∃ (T : Variety k) (a : Modification X T) (ρ : T.S ⟶ U.S),
      a.f ≫ ρ = π ∧ ProjectiveOver ρ ∧ Contraction a.f ∧ RankOne a.f ∧
      (∀ C : Curve X, C.Vertical π → (C.Vertical a.f ↔ OnRay α C.cls)) ∧
      (∀ P : Divisor X, QCartier P → α P = 0 → Descends a.f P) ∧
      (¬ Small a → QFactorial T) := by
  exact contractFloorOf (criticalLengthOn hp hd) (criticalGenerationOn hp hd)
    hX π hπ K B h α he hf hnD

/-- The same descent holds over a given rank-one birational contraction
with negative floor and negative adjoint. -/
theorem rankOneDescentCritical (hp : p.Prime) (hd : ThroughChar p X) (hX : QFactorial X)
    (a : Modification X W) (ha : Contraction a.f) (hr : RankOne a.f)
    (K B : Divisor X) (h : Dlt K B) (hn : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    (P : Divisor X) (hP : QCartier P) (hz : NumEq a.f P 0) : Descends a.f P := by
  exact rankOneDescentOf (criticalLengthOn hp hd) (criticalGenerationOn hp hd)
    hX a ha hr K B h hn S hs hS P hP hz

end BCHM.Graphs
end
