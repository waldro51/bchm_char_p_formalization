module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksFrontier.RingTheory.OrderOfVanishing.Norm

/-! Rank of the residue field from a finite free Frobenius module. -/

@[expose] public section
noncomputable section
universe u
namespace BCHM.Graphs
open Module
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] {p N : ℕ}

private def transportMul (E : R ≃+ (Fin N → R)) (hE : ∀ x y, E (x ^ p * y) = x • E y)
    (t : R) : (Fin N → R) →ₗ[R] (Fin N → R) where
  toFun v := E (t * E.symm v)
  map_add' _ _ := by simp [mul_add]
  map_smul' x v := by
    obtain ⟨y,rfl⟩ := E.surjective v
    simp only [RingHom.id_apply, ← hE, AddEquiv.symm_apply_apply]
    rw [mul_left_comm]

private lemma length_mul (E : R ≃+ (Fin N → R)) (hE : ∀ x y, E (x ^ p * y) = x • E y)
    (t : R) (ht : t ≠ 0) (hmax : Ideal.span {t} = IsLocalRing.maximalIdeal R) :
    (N : ℕ∞) = p * Module.length R ((Fin N → R) ⧸ LinearMap.range (transportMul E hE t)) := by
  have : NoZeroSMulDivisors R (Fin N → R) := by
    constructor
    intro c x h
    by_cases hc : c = 0
    · exact Or.inl hc
    right
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left hc
  let T (x : R) := transportMul E hE x
  have hinj : Function.Injective (T t) := fun _ _ h =>
    E.symm.injective (mul_left_cancel₀ ht (E.injective h))
  have hpow (n : ℕ) : Module.length R ((Fin N → R) ⧸ LinearMap.range (T (t^n))) =
      n * Module.length R ((Fin N → R) ⧸ LinearMap.range (T t)) := by
    induction n with
    | zero =>
      have hz : T 1 = LinearMap.id := by
        apply LinearMap.ext
        intro x
        change E (1 * E.symm x) = x
        simp
      rw [pow_zero,hz, LinearMap.range_id]
      simp
    | succ n ih =>
      have hs : T (t^(n+1)) = T t ∘ₗ T (t^n) := by
        apply LinearMap.ext
        intro x
        change E (t^(n+1) * E.symm x) = E (t * E.symm (E (t^n * E.symm x)))
        rw [AddEquiv.symm_apply_apply, pow_succ', mul_assoc]
      rw [hs,cokerLen_comp_add _ _ _ _ hinj,ih,Nat.cast_succ,add_mul,one_mul]
  have hp : T (t^p) = (t • (1 : Matrix (Fin N) (Fin N) R)).mulVecLin := by
    apply LinearMap.ext
    intro x
    change E (t ^ p * E.symm x) = _
    rw [hE, AddEquiv.apply_symm_apply]
    ext i; simp
  have : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  change _ = _ * Module.length R ((Fin N → R) ⧸ LinearMap.range (T t))
  rw [← hpow, hp, matrix_cokerLen_scalar, hmax, Module.length_eq_one, mul_one]

private lemma residue_length [CharP K p] [Fact p.Prime] (res : R →+* K)
    (hs : Function.Surjective res) (t : R) (hk : ∀ x : R, res x = 0 ↔ t ∣ x)
    (E : R ≃+ (Fin N → R)) (hE : ∀ x y, E (x ^ p * y) = x • E y) :
    Module.length R ((Fin N → R) ⧸ LinearMap.range (transportMul E hE t)) =
      Module.length (frobenius K p).fieldRange K := by
  let L := (frobenius K p).fieldRange
  let r : R →+* L := ((frobenius K p).comp res).codRestrict L
    (fun x => RingHom.mem_fieldRange.mpr ⟨res x,rfl⟩)
  let := r.toAlgebra
  let := Module.compHom K r
  have : IsScalarTower R L K := ⟨fun x a y => by
    change ((r x * a : L) : K) * y = (r x : K) * ((a : K) * y)
    exact mul_assoc _ _ _⟩
  have hsurj : Function.Surjective (algebraMap R L) := by
    intro a
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp a.property
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨y,Subtype.ext hx⟩
  let q : (Fin N → R) →ₗ[R] K :=
    { toFun := fun v => res (E.symm v)
      map_add' := by intros; simp
      map_smul' := by
        intro x v
        obtain ⟨y,rfl⟩ := E.surjective v
        change res (E.symm (x • E y)) = res x ^ p * res (E.symm (E y))
        rw [← hE,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,map_mul,map_pow] }
  have hker : LinearMap.range (transportMul E hE t) = LinearMap.ker q := by
    ext v
    obtain ⟨y,rfl⟩ := E.surjective v
    rw [LinearMap.mem_ker]
    change (∃ u, E (t * E.symm u) = E y) ↔ res (E.symm (E y)) = 0
    simp only [AddEquiv.symm_apply_apply,hk, E.injective.eq_iff]
    exact ⟨fun ⟨u,hu⟩ => ⟨_,hu.symm⟩,fun ⟨u,hu⟩ => ⟨E u,by rw [AddEquiv.symm_apply_apply,hu]⟩⟩
  rw [hker,(q.quotKerEquivOfSurjective (hs.comp E.symm.surjective)).length_eq]
  exact Module.length_eq_of_surjective hsurj


/-- A semilinear additive parametrization of Frobenius by R^N gives the
residue-field formula by counting the p successive uniformizer quotients. -/
theorem residue_rank_formula [CharP K p] [Fact p.Prime] (res : R →+* K)
    (hs : Function.Surjective res) (t : R) (hk : ∀ x : R, res x = 0 ↔ t ∣ x)
    (ht : t ≠ 0) (hmax : Ideal.span {t} = IsLocalRing.maximalIdeal R)
    (E : R ≃+ (Fin N → R)) (hE : ∀ x y, E (x ^ p * y) = x • E y) :
    N = p * Module.finrank (frobenius K p).fieldRange K := by
  have h := length_mul E hE t ht hmax
  rw [residue_length res hs t hk E hE, Module.length_eq_rank] at h
  simpa [Module.finrank] using congrArg ENat.toNat h

end BCHM.Graphs
end
end
