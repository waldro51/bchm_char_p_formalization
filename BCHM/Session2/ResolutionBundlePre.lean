module

public import BCHM.Types.Comparison

/-! The signed charts and local coordinates of a normalized projective
compactification, before identifying its two sections. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

def sign (σ : Bool) : ℤ := if σ then 1 else -1

structure Prebundle (N : Divisor S) where
  T : Variety k
  normal : IsNormal T.S
  π : T.S ⟶ S.S
  projective : ProjectiveOver π
  dominant : π (genericPoint T.S) = genericPoint S.S
  ι : S.F →+* T.F
  pull : ∀ f, RestrictsFunction π f (ι f)
  ζ : T.F
  trans : ∀ f : Polynomial S.F, f.eval₂ ι ζ = 0 → f = 0
  rational : ∀ x : T.F, ∃ f g : Polynomial S.F, g.eval₂ ι ζ ≠ 0 ∧
    x = f.eval₂ ι ζ / g.eval₂ ι ζ
  U₀ : T.S.Opens
  Uᵢ : T.S.Opens
  cover : U₀ ⊔ Uᵢ = ⊤
  plus : SignedChart N π ι ζ U₀ 1
  minus : SignedChart N π ι ζ Uᵢ (-1)
  locus : ∀ (σ : Bool) (x : S.S), ∃ (d : ℕ) (w : S.F) (V : S.S.Opens),
    0 < d ∧ w ≠ 0 ∧ x ∈ V ∧
    (∀ P : Prime S, P.val ∈ V → (ord P w : ℝ) = -(sign σ : ℝ) * d * N P) ∧
    ∀ y : T.S, π y ∈ V →
      (y ∈ (if σ then U₀ else Uᵢ) ↔ Reg y (ι w * (ζ ^ sign σ)^d)) ∧
      (y ∈ (if σ then Uᵢ else U₀) ↔ Reg y (ι w * (ζ ^ sign σ)^d)⁻¹)

end BCHM.Comparison.BundleModel
end
