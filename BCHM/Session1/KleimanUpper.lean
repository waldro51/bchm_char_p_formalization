module

public import BCHM.Session1.KleimanBound
public import BCHM.Session1.KleimanEuler
import Mathlib.Topology.KrullDimension
import Mathlib.Tactic.Positivity

/-! Polynomial upper growth for an ample Cartier sheaf. Only the
total degree bound in the Euler polynomial is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open Stacks.Ample
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {T : Divisor X} [IsProper X.toSpec]

theorem sections_upper (ht : Cartier T) [IsInvertibleModule X.S (sheaf hx T)]
    (hp : Stacks.Ample.IsAmple X.S (sheaf hx T))
    {n : ℕ} (hd : topologicalKrullDim X.S = n) :
    ∃ R, ∀ᶠ m : ℕ in atTop, size (m • T) ≤ R*m^n := by
  let L : Fin 1 → X.S.Modules := fun _ => sheaf hx T
  have hL : ∀ i, AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf
      X.S.ringCatSheaf.property (L i) := fun _ =>
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp (invertible hx T ht)
  let F := sheaf hx (0 : Divisor X)
  have hF : F.IsCoherent := coherent hx 0 (zero_cartier X)
  obtain ⟨P,hP,hv⟩ :=
    exists_eulerPolynomial_twistedSheaf_of_finiteDimensional_cohomology k X.toSpec L
      (forall_finiteDimensional_cohomologyOverField_of_isProper k X.toSpec) F hF
  have hdeg : P.totalDegree ≤ n := by
    rcases hP with hz|h
    · simp [hz]
    have he := h.trans ((topologicalKrullDim_subspace_le X.S _).trans hd.le)
    exact_mod_cast he
  obtain ⟨R,hR⟩ := polynomial_bound P hdeg
  refine ⟨R,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventual_euler X.toSpec F (sheaf hx T) hp]
    with m hm h
  let v : Fin 1 → ℤ := fun _ => m
  let e := tensorCongr (Y := X.S) (Iso.refl F) (powerIso hx T ht m hm) ≪≫
    tensorIso hx _ _ (zero_cartier X) (multiple_cartier T ht m) ≪≫
    eqToIso (congrArg (fun D => (show X.S.Modules from sheaf hx D)) (zero_add (m • T)))
  have hc := hv v
  rw [eulerCharacteristic_eq_finsum] at hc
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf X.S.ringCatSheaf.property
      (sheaf hx T) := hL 0
  let a : twistedSheaf F L v ≅ times (Y := X.S) F (tensorPowModule X.S (sheaf hx T) (m : ℤ)) :=
    tensorCongr (Y := X.S) (Iso.refl F)
      (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X.S (sheaf hx T) (m : ℤ))
  change MvPolynomial.eval (fun _ : Fin 1 => ((m : ℤ) : ℚ)) P =
    (euler X.toSpec (twistedSheaf F L v) : ℚ) at hc
  rw [euler_iso X.toSpec a] at hc
  rw [h,finrank_cohomologyOverField_eq_of_iso k X.toSpec e,
      (rationalH0 hx (m • T)).finrank_eq,Int.cast_natCast] at hc
  have hs := hR m hm
  simp only [Int.cast_natCast] at hc
  rw [hc] at hs
  exact_mod_cast (show (size (m • T) : ℚ) ≤ R*(m : ℚ)^n from hs)

end BCHM.Session1.Kleiman
end
