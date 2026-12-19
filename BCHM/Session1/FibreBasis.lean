module
public import BCHM.Session1.FibreDual
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Basic

/-! Finite extensions with a tensor product presentation. Both sides
of the dual basis can be taken in the field of constants. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

open scoped TensorProduct
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem duals [Module.Finite K L] {n : ℕ} (b : Module.Basis (Fin n) K L)
    (j : Fin n) :
    ∃ d : Fin n → L, ∀ i x, b.coord j (d i * x) = b.coord i x := by
  have hn : b.coord j ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (b j)
    simp [Module.Basis.coord_apply] at he
  choose d hd using fun i => represents (b.coord j) hn (b.coord i)
  exact ⟨d, fun i x => by rw [mul_comm]; exact hd i x⟩

variable [Algebra K F] [Algebra F E]

theorem tensor_dual [Module.Finite K L] (e : (F ⊗[K] L) ≃ₐ[F] E) :
    ∃ ψ : E →ₗ[F] F, DualBasis ψ (Set.range fun y : L => e (1 ⊗ₜ[K] y)) := by
  let b := Module.finBasis K L
  let j : Fin (Module.finrank K L) := ⟨0,Module.finrank_pos⟩
  let c := (b.baseChange F).map e.toLinearEquiv
  let r : L →+* E := e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hc (i) : c i = r (b i) := by
    unfold c
    rw [Module.Basis.map_apply,Module.Basis.baseChange_apply]
    rfl
  have hs (x : K) (y : L) : r (x • y) = algebraMap K F x • r y := by
    change e (1 ⊗ₜ[K] (x • y)) = _ • e (1 ⊗ₜ[K] y)
    rw [← map_smul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul,
      Algebra.smul_def x (1 : F), smul_eq_mul]
  have he (a) (x : L) : c.coord a (r x) = algebraMap K F (b.coord a x) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,hs,← hc,map_smul,smul_eq_mul,Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    simp
  obtain ⟨d,hd⟩ := duals b j
  have hv (i) : (c.coord j).comp (LinearMap.mul F E (r (d i))) = c.coord i := by
    apply c.ext
    intro k
    change c.coord j (r (d i)*c k) = c.coord i (c k)
    rw [hc,← map_mul,he,hd,he]
  refine ⟨c.coord j,_,c,fun i => r (d i),fun i => ⟨b i,(hc i).symm⟩,
    fun i => ⟨d i,rfl⟩,fun x => ?_⟩
  have ht (i) : c.coord j (r (d i) * x) = c.coord i x := DFunLike.congr_fun (hv i) x
  simp only [ht,← Algebra.smul_def,Module.Basis.coord_apply]
  exact c.sum_repr x


end BCHM.Session1.Transport
end
