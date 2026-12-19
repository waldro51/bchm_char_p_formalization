module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Operations

/-! Frobenius operators and their extension by finite field duality. The
functional used for duality need not be the field trace, which vanishes
for an inseparable field extension. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

/-- The field operator attached to a frame, with its nonvanishing data. -/
structure Operator (p : ℕ) (F : Type u) [Field F] where
  fn : F →+ F
  rule : ∀ s t, fn (s^p*t) = s*fn t
  onto : ∃ t, fn t = 1

theorem onto_of_nonzero (f : F →+ F) (h : ∀ s t, f (s^p*t) = s*f t)
    {t : F} (ht : f t ≠ 0) : ∃ z, f z = 1 :=
  ⟨(f t)⁻¹^p*t,by rw [h,inv_mul_cancel₀ ht]⟩

theorem Operator.surjective (φ : Operator p F) : Function.Surjective φ.fn := by
  obtain ⟨t,ht⟩ := φ.onto
  exact fun x => ⟨x^p*t,by rw [φ.rule,ht,mul_one]⟩

theorem separates [Algebra F E] (ψ : E →ₗ[F] F) (hψ : ψ ≠ 0)
    {x y : E} (h : ∀ a, ψ (a*x) = ψ (a*y)) : x = y := by
  by_contra hne
  apply hψ
  ext z
  have hz : ψ (z/(x-y) * (x-y)) = 0 := by rw [mul_sub,map_sub,h,sub_self]
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at hz

theorem represents [Algebra F E] [Module.Finite F E] (ψ : E →ₗ[F] F) (hψ : ψ ≠ 0)
    (g : E →ₗ[F] F) : ∃ x, ∀ a : E, ψ (a*x) = g a := by
  let f : E →ₗ[F] (E →ₗ[F] F) := {
    toFun := fun x => ψ.comp ((LinearMap.mul F E).flip x)
    map_add' := by intro x y; ext a; simp [mul_add]
    map_smul' := by intro r x; ext a; simp }
  have hi : Function.Injective f := by
    intro x y h
    exact separates ψ hψ (fun a => DFunLike.congr_fun h a)
  have hd : Module.finrank F E = Module.finrank F (E →ₗ[F] F) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi g
  exact ⟨x,fun a => DFunLike.congr_fun hx a⟩

theorem liftFinite [Algebra F E] [Module.Finite F E] [CharP E p] [Fact p.Prime]
    (φ : Operator p F) (ψ : E →ₗ[F] F) (hψ : ψ ≠ 0) :
    ∃ θ : Operator p E, ∀ a x, ψ (a * θ.fn x) = φ.fn (ψ (a^p*x)) := by
  let g (x : E) : E →ₗ[F] F := {
    toFun := fun a => φ.fn (ψ (a^p*x))
    map_add' := by intro a b; rw [add_pow_char,add_mul,map_add,map_add]
    map_smul' := by
      intro r a
      rw [RingHom.id_apply,smul_eq_mul,Algebra.smul_def,mul_pow,mul_assoc,← map_pow,
        ← Algebra.smul_def,map_smul,smul_eq_mul,φ.rule] }
  choose f hf using fun x => represents ψ hψ (g x)
  have h (a x : E) : ψ (a*f x) = φ.fn (ψ (a^p*x)) := hf x a
  let θ : E →+ E := {
    toFun := f
    map_add' := by
      intro x y
      apply separates ψ hψ
      intro a
      rw [h,mul_add,mul_add,map_add,map_add,map_add,h,h]
    map_zero' := by
      apply separates ψ hψ
      intro a
      rw [h,mul_zero,mul_zero,map_zero,map_zero] }
  have rule (s t) : θ (s^p*t) = s*θ t := by
    apply separates ψ hψ
    intro a
    change ψ (a*f _) = ψ (a*(s*f _))
    rw [h,← mul_assoc a s,h,mul_pow,mul_assoc]
  obtain ⟨u,hu⟩ := φ.onto
  have hex : ∃ v : E, ψ v ≠ 0 := by
    by_contra! h
    exact hψ (LinearMap.ext h)
  obtain ⟨b,hb⟩ := hex
  let v := (u / ψ b) • b
  have hv : ψ v = u := by unfold v; rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hb]
  have ht : θ v ≠ 0 := by
    intro he
    have hh := h 1 v
    change f v = 0 at he
    simp [he,hv,hu] at hh
  exact ⟨⟨θ,rule,onto_of_nonzero θ rule ht⟩,h⟩

end BCHM.Session1.Transport
end
