module

public import BCHM.Types.Comparison
public import BCHM.Session3.Frames
public import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Absolute
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Frobenius

universe u

namespace BCHM.Comparison.Keeler

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime]

private theorem finitePower (k : Type u) [Field k] [IsAlgClosed k]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (f : R →+* R) (hf : ∀ x : R, f x = x ^ p) : f.Finite := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let S : Subalgebra k R :=
    { f.range with
      algebraMap_mem' := fun a => by
        obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp
        exact ⟨algebraMap k R b, by rw [hf,map_pow]⟩ }
  have hf' : S.val.toRingHom.Finite := by
    change Module.Finite S R
    exact Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨⟨fun x => IsIntegral.of_pow hp (isIntegral_algebraMap (R := S) (A := R)
        (x := ⟨x^p,⟨x,hf x⟩⟩))⟩, Algebra.FiniteType.of_restrictScalars_finiteType k S R⟩
  exact hf'.comp (RingHom.Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective)

/-- The absolute Frobenius of a variety over an algebraically closed field is finite. -/
theorem finiteFrobenius (X : Variety k) (hc : IsInCharacteristic X.S p) :
    AlgebraicGeometry.IsFinite (absoluteFrobenius X.S p hc) := by
  refine (AlgebraicGeometry.isFinite_iff _).2
    ⟨(AlgebraicGeometry.isAffineHom_iff _).2 (fun _ hu => hu), ?_⟩
  intro U hu
  have := X.locallyFiniteType
  let u := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp u.hom).toAlgebra
  have he : u.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso u).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  exact finitePower (p := p) k (R := Γ(X.S,U)) _
    (absoluteFrobenius_app_apply X.S p hc U)

end BCHM.Comparison.Keeler

end
