module

public import BCHM.Session5.MovFieldJet
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-! Extension of differential operators under a bound on the contraction
of powers of the graph ideal. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

def scalarMap (Ω : Type u) [Field Ω] [Algebra K Ω] (i : R →ₐ[K] S) :
    Ω ⊗[K] R →ₐ[Ω] Ω ⊗[K] S :=
  Algebra.TensorProduct.map (AlgHom.id _ _) i

@[simp] lemma scalarMap_tmul (i : R →ₐ[K] S) (a : Ω) (r : R) :
    scalarMap Ω i (a ⊗ₜ[K] r) = a ⊗ₜ[K] (i r) := rfl

lemma aug_map (i : R →ₐ[K] S) (y : S →ₐ[K] Ω) (z : Ω ⊗[K] R) :
    augment y (scalarMap Ω i z) = augment (y.comp i) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add _ _ h g => simp [h,g]

lemma scalar_comp (i : R →ₐ[K] S) (j : S →ₐ[K] E) (z : Ω ⊗[K] R) :
    scalarMap Ω j (scalarMap Ω i z) = scalarMap Ω (j.comp i) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add _ _ h g => simp [h,g]

def Reflects (i : R →ₐ[K] S) (y : S →ₐ[K] Ω) (N : ℕ) :=
  ∀ m : ℕ, ∀ z : Ω ⊗[K] R, scalarMap Ω i z ∈ ideal y ^ (N*m) →
    z ∈ ideal (y.comp i) ^ m

lemma Reflects.comp {i : R →ₐ[K] S} {j : S →ₐ[K] E} {y : E →ₐ[K] Ω} {N M : ℕ}
    (h : Reflects j y N) (g : Reflects i (y.comp j) M) :
    Reflects (j.comp i) y (N*M) := by
  intro m z hz
  exact g m z (h _ _ (by rw [scalar_comp,← mul_assoc]; exact hz))

lemma linearTransfer {A B : Type u} [AddCommGroup A] [Module Ω A] [AddCommGroup B] [Module Ω B]
    (f : A →ₗ[Ω] B) (l : A →ₗ[Ω] Ω) (hl : ∀ z, f z = 0 → l z = 0) :
    ∃ L : B →ₗ[Ω] Ω, L.comp f = l := by
  let r := LinearMap.range f
  choose g hg using fun z : r => (show ∃ x, f x = z.val from z.property)
  have he (z : r) (a : A) (ha : f a = z.val) : l (g z) = l a :=
    sub_eq_zero.mp ((map_sub l _ _).symm.trans (hl _ (by rw [map_sub,hg,ha,sub_self])))
  let t : r →ₗ[Ω] Ω := {
    toFun z := l (g z)
    map_add' a b := (he _ (g a + g b) (by rw [map_add,hg,hg];rfl)).trans (map_add l _ _)
    map_smul' a b := (he _ (a • g b) (by rw [map_smul,hg];rfl)).trans (map_smul l _ _) }
  obtain ⟨e,he'⟩ := t.exists_extend
  refine ⟨e,?_⟩
  ext x
  exact (LinearMap.congr_fun he' ⟨f x,x,rfl⟩).trans (he _ x rfl)

def fromScalar (L : Ω ⊗[K] R →ₗ[Ω] Ω) : R →ₗ[K] Ω :=
  (L.restrictScalars K).comp Algebra.TensorProduct.includeRight.toLinearMap

lemma eval_fromScalar (L : Ω ⊗[K] R →ₗ[Ω] Ω) (z) : eval (fromScalar L) z = L z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [eval_tmul]
    change a • L (1 ⊗ₜ[K] b) = L _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add _ _ h g => simp [h,g]

lemma Reflects.extend {i : R →ₐ[K] S} {y : S →ₐ[K] Ω} {N m : ℕ}
    (h : Reflects i y N) {d : R →ₗ[K] Ω} (hd : OrderLt (y.comp i) m d) :
    ∃ e : S →ₗ[K] Ω, OrderLt y (N*m) e ∧ ∀ r, e (i r) = d r := by
  let q := Ideal.Quotient.mkₐ Ω (ideal y ^ (N*m))
  obtain ⟨L,hL⟩ := linearTransfer (q.toLinearMap.comp (scalarMap Ω i).toLinearMap)
    (eval d) (fun z hz => hd z (h m z (Ideal.Quotient.eq_zero_iff_mem.mp hz)))
  refine ⟨fromScalar (L.comp q.toLinearMap),?_,fun r => ?_⟩
  · intro z hz
    rw [eval_fromScalar,LinearMap.comp_apply]
    have he : q.toLinearMap z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [he,map_zero]
  exact (LinearMap.congr_fun hL (1 ⊗ₜ[K] r)).trans (one_mul _)

end BCHM.NV.FieldJet
end

