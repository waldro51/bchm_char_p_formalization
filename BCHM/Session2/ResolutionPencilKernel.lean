module

public import BCHM.Session2.ResolutionPencilEval
public import BCHM.Session2.Residues
public import BCHM.Types.Comparison
import BCHM.Session1.Restriction
import BCHM.Session2.LatticeClear
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! Recover geometric specializations on affine opens of a bundle.
The specialization has to extend only a finite set of sections.
At its centre it detects invertibility of all germs in its domain. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
variable {k : Type u} [Field k] {X Y : Variety k} {N : Divisor Y}

theorem finiteSections (R : Bundle N)
    (W : Y.S.affineOpens) [Nonempty W.1]
    (U : R.T.S.Opens) [Nonempty U] (hu : IsAffineOpen U) (hle : U ≤ R.π ⁻¹ᵁ W.1) :
    ∃ S : Set R.T.F, S.Finite ∧ ∀ A : Subring R.T.F, (∀ x, R.ι x ∈ A) → S ⊆ A →
      ∀ r : Γ(R.T.S,U), R.T.S.germToFunctionField U r ∈ A := by
  have := isProper_of_isProjectiveMorphism R.π R.projective.1
  let φ := (R.π.appLE W.1 U hle).hom
  let := φ.toAlgebra
  have h : Algebra.FiniteType Γ(Y.S,W.1) Γ(R.T.S,U) := R.π.finiteType_appLE W.2 hu hle
  obtain ⟨S,hS⟩ := h.1
  let j := (R.T.S.germToFunctionField U).hom
  refine ⟨j '' (S : Set Γ(R.T.S,U)), S.finite_toSet.image _,fun A hi hs r => ?_⟩
  have hr : r ∈ Algebra.adjoin Γ(Y.S,W.1) (S : Set Γ(R.T.S,U)) := by rw [hS]; trivial
  change j r ∈ A
  induction hr using Algebra.adjoin_induction with
  | mem y hy => exact hs ⟨_,hy,rfl⟩
  | add x y _ _ hx hy => rw [map_add]; exact A.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact A.mul_mem hx hy
  | algebraMap b =>
    obtain ⟨x,hx⟩ := Classical.arbitrary U
    have hr := Session1.restrict_germ R.π x (Y.S.presheaf.germ W.1 (R.π x) (hle hx) b)
    rw [Y.S.algebraMap_germ_eq_germToFunctionField (hle hx),
      Scheme.Hom.germ_stalkMap_apply R.π W.1 x (hle hx)] at hr
    have e := restrictUnique hr (R.pull _)
    have e' : j (φ b) = R.ι (Y.S.germToFunctionField W.1 b) := by
      rw [← e]
      change R.T.S.germToFunctionField U (R.T.S.presheaf.map (homOfLE hle).op (R.π.app W.1 b)) = _
      rw [← R.T.S.algebraMap_germ_eq_germToFunctionField hx,
        R.T.S.presheaf.germ_res_apply]
    exact e'.symm ▸ hi _

theorem centre {L : Type u} [Field L] {U : X.S.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (A : Subring X.F) (ρ : A →+* L) (ha : ∀ r, X.S.germToFunctionField U r ∈ A) :
    ∃ x : X.S, x ∈ U ∧ ∀ (t : A) (r : X.S.presheaf.stalk x),
      algebraMap _ X.S.functionField r = (t : X.F) → (IsUnit r ↔ ρ t ≠ 0) := by
  let g := (X.S.germToFunctionField U).hom
  let j := g.codRestrict A ha
  let I := RingHom.ker (ρ.comp j)
  obtain ⟨x,he⟩ := hu.isoSpec.hom.surjective (⟨I,RingHom.ker_isPrime _⟩ : PrimeSpectrum Γ(X.S,U))
  have hj : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = I := congrArg PrimeSpectrum.asIdeal he
  let φ := (X.S.presheaf.germ U x.val x.property).hom
  have h (s : Γ(X.S,U)) : IsUnit (φ s) ↔ ρ (j s) ≠ 0 := by
    rw [← X.S.mem_basicOpen s x.val x.property,
      hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨x.val,x.property⟩ s,hj]
    exact Iff.rfl
  refine ⟨x.val,x.property,fun t r hr => ?_⟩
  obtain ⟨b,hb,c,hc⟩ := Lattice.clearReg hu x.property (t : X.F) ⟨r,hr⟩
  have hb' : IsUnit (φ b) := (X.S.mem_basicOpen b _ _).mp hb
  have hc' : φ c = φ b * r := by
    apply IsFractionRing.injective (X.S.presheaf.stalk x.val) X.S.functionField
    rw [map_mul,hr]
    change algebraMap _ X.S.functionField (X.S.presheaf.germ U x.val x.property c) =
      algebraMap _ X.S.functionField (X.S.presheaf.germ U x.val x.property b) * _
    rw [X.S.algebraMap_germ_eq_germToFunctionField x.property,
      X.S.algebraMap_germ_eq_germToFunctionField x.property]
    exact hc
  have hc'' : j c = j b * t := Subtype.ext hc
  have he' := h c
  rw [hc',hc'',map_mul, mul_ne_zero_iff, and_iff_right ((h b).mp hb'),
    IsUnit.mul_iff, and_iff_right hb'] at he'
  exact he'

end BCHM.Comparison.PencilRoots
end
end
