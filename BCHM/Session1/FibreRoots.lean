module

public import BCHM.Session1.FibreBasis
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.Perfect

/-! Dual coordinates for the Frobenius twist of a field of constants.
A linear functional on the perfect overfield detects any one of the
coefficients after taking p-th roots. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

structure Coordinates (σ : F →+* E) (r : E →+* L) (i : F →+* L) where
  n : ℕ
  j : Fin n
  b : Fin n → E
  d : Fin n → E
  c : Fin n → E → F
  ℓ : L →+ F
  lin : ∀ a x, ℓ (i a * x) = a * ℓ x
  detect : ∀ k, ℓ (r (b k)) = if k = j then 1 else 0
  nz : d j ≠ 0
  expand : ∀ x, ∑ k, σ (c k x) * b k = x
  reverse : ∀ x k, ∑ m, σ (c k (x * b m)) * d m = d k * x

theorem coordinates [Algebra F E] [Module.Finite F E] [Algebra F L] (r : E →+* L)
    (hr : ∀ a, r (algebraMap F E a) = algebraMap F L a) :
    Nonempty (Coordinates (algebraMap F E) r (algebraMap F L)) := by
  let b := Module.finBasis F E
  let j : Fin (Module.finrank F E) := ⟨0,Module.finrank_pos⟩
  obtain ⟨d,hd⟩ := duals b j
  have hh (m n) : b.coord m (b n) = if n = m then 1 else 0 := b.repr_self_apply n m
  have hn : b.coord j ≠ 0 := by
    intro h
    have he := hh j j
    simp [h] at he
  let f : E →ₗ[F] L := { r with
    map_smul' := by
      intro a x
      change r (a • x) = a • r x
      rw [Algebra.smul_def,map_mul,hr,Algebra.smul_def] }
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f
    (LinearMap.ker_eq_bot.mpr r.injective)
  let l := (b.coord j).comp g
  refine ⟨⟨_,j,b,d,fun i => b.coord i,l.toAddMonoidHom,?_,?_,?_,?_,?_⟩⟩
  · intro a x
    change l (algebraMap F L a*x) = a*l x
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  · intro k
    have he : g (r (b k)) = b k := DFunLike.congr_fun hg (b k)
    change b.coord j (g (r (b k))) = _
    rw [he,hh]
  · intro h
    have he := hd j (b j)
    rw [h,zero_mul,map_zero,hh,ite_eq_left rfl] at he
    exact zero_ne_one he
  · intro x
    simp only [← Algebra.smul_def, Module.Basis.coord_apply]
    exact b.sum_repr x
  intro x k
  apply separates _ hn
  intro y
  rw [Finset.mul_sum,map_sum,mul_comm y (d k*x),mul_assoc,hd]
  have he := congrArg (fun z => b.coord k (x*z)) (b.sum_repr y)
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_left_comm,mul_comm y,← Algebra.smul_def,map_smul,hd,smul_eq_mul,mul_comm]
  rfl

variable [Fact p.Prime] [CharP K p] [CharP L p] [PerfectRing L p]

def roots (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p] : K →+* L :=
  (frobeniusEquiv L p).symm.toRingHom.comp (algebraMap K L)

theorem coordinatesFrob (hp : (frobenius K p).Finite) :
    Nonempty (Coordinates (frobenius K p) (roots (K := K) (L := L) p) (algebraMap K L)) := by
  letI := (frobenius K p).toAlgebra
  have hf : @Module.Finite K K _ _ (Algebra.toModule (R := K) (A := K)) := hp
  apply coordinates (roots p)
  intro a
  change (frobeniusEquiv L p).symm (algebraMap K L (a^p)) = _
  rw [map_pow,← frobeniusEquiv_def, RingEquiv.symm_apply_apply]


end BCHM.Session1.Transport
end
