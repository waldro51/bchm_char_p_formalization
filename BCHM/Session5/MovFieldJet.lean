module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A finite jet of a field embedding is the neighbourhood of its
graph in the scalar extension of the field. All tensor products in
this construction retain their nilpotents. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

def augment (x : R →ₐ[K] Ω) : Ω ⊗[K] R →ₐ[Ω] Ω :=
  Algebra.TensorProduct.lift (AlgHom.id Ω Ω) x (fun _ _ => Commute.all _ _)

@[simp] lemma aug_tmul (x : R →ₐ[K] Ω) (a : Ω) (r : R) :
    augment x (a ⊗ₜ[K] r) = a * x r := rfl

def ideal (x : R →ₐ[K] Ω) : Ideal (Ω ⊗[K] R) := RingHom.ker (augment x)

def eval (d : R →ₗ[K] Ω) : Ω ⊗[K] R →ₗ[Ω] Ω :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton Ω (R →ₗ[K] Ω) d)

@[simp] lemma eval_tmul (d : R →ₗ[K] Ω) (a : Ω) (r : R) :
    eval d (a ⊗ₜ[K] r) = a * d r := rfl

lemma eval_algHom (x : R →ₐ[K] Ω) (z : Ω ⊗[K] R) :
    eval x.toLinearMap z = augment x z := by
  induction z using TensorProduct.inductionOn with

  | tmul a b => rfl
  | add _ _ h g => simp [h,g]

lemma eval_add (d e : R →ₗ[K] Ω) (z : Ω ⊗[K] R) :
    eval (d + e) z = eval d z + eval e z := by
  induction z using TensorProduct.inductionOn with

  | tmul a b => simp [mul_add]
  | add _ _ h g => simp [h,g]; abel

/-- Order strictly less than n, evaluated at the indicated embedding. -/
def OrderLt (x : R →ₐ[K] Ω) (n : ℕ) (d : R →ₗ[K] Ω) : Prop :=
  ∀ z ∈ ideal x ^ n, eval d z = 0

lemma OrderLt.zero (x : R →ₐ[K] Ω) (n : ℕ) : OrderLt x n 0 := by
  intro z hz
  clear hz
  induction z using TensorProduct.inductionOn with

  | tmul a b => simp
  | add _ _ h g => simp [h,g]

lemma OrderLt.atZero {x : R →ₐ[K] Ω} {d : R →ₗ[K] Ω} (h : OrderLt x 0 d) : d = 0 := by
  ext r
  simpa using h (1 ⊗ₜ[K] r) (by simp)

lemma OrderLt.add {x : R →ₐ[K] Ω} {n : ℕ} {d e : R →ₗ[K] Ω}
    (h : OrderLt x n d) (g : OrderLt x n e) : OrderLt x n (d+e) := by
  intro z hz
  rw [eval_add,h z hz,g z hz,add_zero]

lemma OrderLt.mono {x : R →ₐ[K] Ω} {n m : ℕ} {d : R →ₗ[K] Ω}
    (h : OrderLt x n d) (le : n ≤ m) : OrderLt x m d :=
  fun z hz => h z (Ideal.pow_le_pow_right le hz)

def comm (x : R →ₐ[K] Ω) (d : R →ₗ[K] Ω) (r : R) : R →ₗ[K] Ω :=
  d.comp (LinearMap.mulLeft K r) - x r • d

lemma comm_apply (x : R →ₐ[K] Ω) (d : R →ₗ[K] Ω) (r a : R) :
    comm x d r a = d (r*a) - x r * d a := rfl

def delta (x : R →ₐ[K] Ω) (r : R) : Ω ⊗[K] R :=
  1 ⊗ₜ[K] r - x r ⊗ₜ[K] (1:R)

lemma delta_mem (x : R →ₐ[K] Ω) (r : R) : delta x r ∈ ideal x := by
  rw [ideal,RingHom.mem_ker]
  simp [delta]

lemma ideal_le {x : R →ₐ[K] Ω} {J : Ideal (Ω ⊗[K] R)} (h : ∀ r, delta x r ∈ J) :
    ideal x ≤ J := by
  intro z hz
  have he : z - augment x z ⊗ₜ[K] (1:R) ∈ J := by
    clear hz
    induction z using TensorProduct.inductionOn with

    | tmul a b =>
      simpa [delta,mul_sub,Algebra.TensorProduct.tmul_mul_tmul] using
        J.mul_mem_left (a ⊗ₜ[K] (1:R)) (h b)
    | add a b ha hb =>
      rw [map_add,TensorProduct.add_tmul,add_sub_add_comm]
      exact J.add_mem ha hb
  change augment x z = 0 at hz
  simpa [hz] using he

lemma eval_comm (x : R →ₐ[K] Ω) (d : R →ₗ[K] Ω) (r : R) (z : Ω ⊗[K] R) :
    eval (comm x d r) z = eval d (delta x r * z) := by
  induction z using TensorProduct.inductionOn with

  | tmul a b =>
    simp [delta,comm_apply,sub_mul,Algebra.TensorProduct.tmul_mul_tmul]
    ring
  | add _ _ h g => simp [mul_add,h,g]

lemma comm_iff {x : R →ₐ[K] Ω} {n : ℕ} {d : R →ₗ[K] Ω} :
    OrderLt x (n+1) d ↔ ∀ r, OrderLt x n (comm x d r) := by
  constructor
  · intro h r z hz
    rw [eval_comm]
    exact h _ (by rw [pow_succ']; exact Ideal.mul_mem_mul (delta_mem x r) hz)
  intro h z hz
  rw [pow_succ'] at hz
  refine Submodule.mul_induction_on hz (fun u hu v hv => ?_)
    (fun a b ha hb => by rw [map_add,ha,hb,add_zero])
  have he : eval d (u*v) = augment x u * eval d v := by
    clear hu
    induction u using TensorProduct.inductionOn with

    | tmul a r =>
      have h' := h r v hv
      rw [eval_comm,delta,sub_mul,map_sub,sub_eq_zero] at h'
      have hk (b : Ω) (s : R) : (b ⊗ₜ[K] s) * v = b • ((1 ⊗ₜ[K] s) * v) := by
        rw [← smul_mul_assoc,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      have hu' : (1:Ω) ⊗ₜ[K] (1:R) = 1 := rfl
      rw [hk (x r),hu',one_mul,map_smul,smul_eq_mul] at h'
      rw [hk a,map_smul,smul_eq_mul,h',aug_tmul,mul_assoc]
    | add _ _ h₁ h₂ => rw [add_mul,map_add,h₁,h₂,map_add,add_mul]
  change augment x u = 0 at hu
  rw [he,hu,zero_mul]

lemma comm_comp (x : R →ₐ[K] S) (y : S →ₐ[K] Ω)
    (d : R →ₗ[K] S) (e : S →ₗ[K] Ω) (r : R) :
    comm (y.comp x) (e.comp d) r =
      e.comp (comm x d r) + (comm y e (x r)).comp d := by
  ext z
  simp only [comm_apply,LinearMap.add_apply,LinearMap.comp_apply,map_sub,AlgHom.comp_apply]
  abel

lemma OrderLt.comp {n m : ℕ} {x : R →ₐ[K] S} {y : S →ₐ[K] Ω}
    {d : R →ₗ[K] S} {e : S →ₗ[K] Ω}
    (g : OrderLt y m e) (h : OrderLt x n d) : OrderLt (y.comp x) (n+m) (e.comp d) := by
  induction n generalizing d m e with
  | zero =>
    rw [h.atZero,LinearMap.comp_zero]
    exact .zero _ _
  | succ n ih =>
    induction m generalizing e with
    | zero =>
      rw [g.atZero,LinearMap.zero_comp]
      exact .zero _ _
    | succ m ih' =>
      rw [← Nat.add_assoc,comm_iff]
      intro r
      rw [comm_comp]
      exact OrderLt.add (by rw [Nat.succ_add,← Nat.add_succ]; exact ih g (comm_iff.mp h r))
        (ih' (comm_iff.mp g (x r)))

end BCHM.NV.FieldJet
end

