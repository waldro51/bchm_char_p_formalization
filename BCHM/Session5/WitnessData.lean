module

public import BCHM.Session5.MovLimit
import Mathlib.Topology.Instances.Real.Lemmas

/-! Approximation data on the quotient of a moving sequence. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
variable {k : Type u} [Field k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

def base : D.V.S ⟶ U.S := D.b.f ≫ Q.ρ

def system (i : ℕ) : TraceSystem (D.g ≫ absoluteMap D.V) where
  Y := (D.trace i).Y
  a := (D.trace i).a
  normal := (D.trace i).normal
  P := (D.trace i).P
  T := (D.trace i).T
  free := by
    rw [show D.g ≫ absoluteMap D.V = absoluteMap D.W from D.contraction.1.2]
    exact (D.trace i).free
  trace := (D.trace i).trace

structure Series where
  A : Divisor D.W
  H : Divisor D.V
  G : Divisor D.V
  R : Divisor D.W
  ampleA : VeryAmple A
  ampleH : VeryAmple H
  cartierG : Cartier G
  positiveG : 0 ≤ G
  positiveR : 0 ≤ R
  t : ℕ → ℝ
  tends : Tendsto t atTop (𝓝 0)
  pos : ∀ j, 0 < t j
  rat : ∀ j, ∃ q : ℚ, t j = q
  index : ℕ → ℕ
  late : ∀ j, j ≤ index j
  approx : ℕ → Divisor D.V
  near : Approximates t D.B approx
  part : ∀ j, Parts (approx j + t j • G)
  cmp : ∀ j, Compares (ζ := absoluteMap D.V) D.g A D.E (approx j) G
    (D.system (index j)) (t j) (part j)
  bound : ∀ j, D.L.limit - D.L.N (index j) ≤ t j • R

variable {D}
namespace Series

structure Model (J : D.Series) (j : ℕ) where
  Y : Variety k
  normal : IsNormal Y.S
  b : (J.part j).Y.S ⟶ Y.S
  ρ : Y.S ⟶ U.S
  proj : ProjectiveOver ρ
  comm : b ≫ ρ = (J.part j).a.f ≫ D.base
  ampleClass : Divisor Y
  ample : Ample ρ ampleClass
  H : Divisor (J.part j).Y
  pull : PullsTo (J.part j).a J.H H
  free : Restricts b ampleClass ((J.part j).Q + J.t j • H)

def polar {J : D.Series} {j : ℕ} (M : J.Model j) : Polarized D.base where
  W := (J.part j).Y
  normal := (J.part j).normal
  a := (J.part j).a
  Y := M.Y
  normalY := M.normal
  b := M.b
  ρ := M.ρ
  projective := M.proj
  compatible := M.comm
  L := M.ampleClass
  ample := M.ample

end Series
end BCHM.NV.FreeLimit
end
