module

import Mathlib.Algebra.CharP.Algebra
public import BCHM.Session1.FibreLocal
import BCHM.Session1.FibreTensor
import BCHM.Session1.IntegralChange
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Transport for the integral base change, and for maps inducing
isomorphisms on all local rings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

variable {p : ℕ}

lemma constants_integral {F E R : Type u} [Field F] [Field E] [CommRing R]
    [Algebra k F] [Algebra k L] [Algebra.IsAlgebraic k L] [Algebra F E]
    [Algebra R F] [Algebra R E] [IsScalarTower R F E]
    (e : (F ⊗[k] L) ≃ₐ[F] E) (b : k →+* R)
    (h : (algebraMap R F).comp b = algebraMap k F) (y : L) :
    _root_.IsIntegral R (constants e y) := by
  apply _root_.IsIntegral.map_of_comp_eq b (constants e) _ (Algebra.IsIntegral.isIntegral y)
  ext z
  rw [RingHom.comp_apply,IsScalarTower.algebraMap_apply R F E,
    show algebraMap R F (b z) = _ from DFunLike.congr_fun h z, RingHom.comp_apply,
    ← mul_one (algebraMap k F z),← one_mul (algebraMap k L z)]
  have hz := TensorProduct.smul_tmul (R := k) z (1 : F) (1 : L)
  rw [Algebra.smul_def,Algebra.smul_def] at hz
  rw [← e.commutes]
  change e ((algebraMap k F z * 1) ⊗ₜ[k] 1) = e (1 ⊗ₜ[k] (1 * algebraMap k L z))
  rw [hz,mul_one,one_mul]

lemma of_preserves (hp : 0 < p) (a : ConstantChange X Y)
    (r : k →+* X.F) (hr : Spec.map (CommRingCat.ofHom r) =
      X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec)
    (φ : Operator p X.F) (θ : Operator p Y.F)
    (h : letI := a.i₀.toAlgebra
         letI := r.toAlgebra
         letI := a.i.toAlgebra
         ∃ e : (X.F ⊗[k] L) ≃ₐ[X.F] Y.F, Preserves e φ θ) :
    Carries a.toFieldMap φ θ := by
  letI := a.i₀.toAlgebra
  letI := r.toAlgebra
  letI := a.i.toAlgebra
  have : Algebra.IsAlgebraic k L := a.algebraic
  have hf : IsIntegralHom a.f := by
    rw [← a.proj]
    exact integral_constant_change a.b a.c a.j a.i₀ a.algebraic a.square a.finite
  obtain ⟨e,he⟩ := h
  intro Q t ht x hx
  let R := X.S.presheaf.stalk (a.f Q.val)
  letI : Algebra R Y.F := (baseMap a.toFieldMap Q.val).toAlgebra
  have : IsScalarTower R X.F Y.F := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨b,hb⟩ := base_at_points r hr (a.f Q.val)
  have hk (c : k) : algebraMap k X.F c ∈ (algebraMap R X.F).range :=
    ⟨b c,DFunLike.congr_fun hb c⟩
  let S := integralClosure R Y.F
  apply (regularOrder a.normal Q _).mpr
  apply (orderTest Q).localize hp S.toSubring (a.i t) _ x
    (localize_integral a.toFieldMap a.normal hf Q x hx)
  intro z hz
  exact he hk (constants_integral e b hb) (orderTest Q)
    (regular_integral a.toFieldMap a.normal Q) t ht z hz

theorem transfer_integral [CharP k p] (hp : p.Prime)
    (a : ConstantChange X Y) (hi : IsIntegral a.Z)
    (hf : (letI := a.i₀.toAlgebra; Module.Finite k L) ∨
      (letI : Fact p.Prime := ⟨hp⟩; PerfectField L ∧ (frobenius k p).Finite)) :
    Transfers p a.toFieldMap := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := a.i₀.toAlgebra
  letI := a.i.toAlgebra
  obtain ⟨r,hr,⟨e⟩⟩ := generic_tensor a hi
  letI := r.toAlgebra
  have : CharP X.F p := charP_of_injective_ringHom r.injective p
  have : CharP Y.F p := charP_of_injective_ringHom a.i.injective p
  have : CharP L p := charP_of_injective_ringHom a.i₀.injective p
  intro φ
  have he : ∃ θ : Operator p Y.F, Preserves e φ θ := by
    rcases hf with h|⟨h,h'⟩
    · have : Module.Finite k L := h
      exact extend_finite e φ
    · exact extend_perfect e h' φ
  obtain ⟨θ,hθ⟩ := he
  exact ⟨θ,of_preserves hp.pos a r hr φ θ ⟨e,hθ⟩⟩

theorem local_surjective (a : FieldMap Y X)
    (h : ∀ x : Y.S, IsIso (a.f.stalkMap x)) : Function.Surjective a.i := by
  intro t
  let y := genericPoint Y.S
  have hy : a.f y = genericPoint X.S := generic_image (i := a.i) a.generic
  obtain ⟨s,hs⟩ := (ConcreteCategory.bijective_of_isIso (a.f.stalkMap y)).surjective t
  refine ⟨_,(compatible_stalk (i := a.i) a.generic y s).symm.trans ?_⟩
  rw [hs]
  change Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) t = t
  simp [y]

theorem conjugate_local (p : ℕ) (a : FieldMap Y X)
    (h : ∀ x : Y.S, IsIso (a.f.stalkMap x)) (φ : Operator p X.F) :
    ∃ θ : Operator p Y.F, Carries a φ θ ∧ ∀ z, θ.fn (a.i z) = a.i (φ.fn z) := by
  have hs := local_surjective a h
  let e := RingEquiv.ofBijective a.i ⟨a.i.injective,hs⟩
  let g : Y.F →+ Y.F := e.toAddMonoidHom.comp (φ.fn.comp e.symm.toAddMonoidHom)
  have hg (x) : g (a.i x) = a.i (φ.fn x) := by
    change e (φ.fn (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    rfl
  have hr (s t) : g (s^p*t) = s*g t := by
    obtain ⟨u,rfl⟩ := hs s
    obtain ⟨v,rfl⟩ := hs t
    rw [← map_pow,← map_mul,hg,φ.rule,map_mul,hg]
  obtain ⟨b,hb⟩ := φ.onto
  refine ⟨⟨g,hr,a.i b,by rw [hg,hb,map_one]⟩,?_,hg⟩
  intro Q t ht x hx
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso (a.f.stalkMap Q.val)).surjective v
  have hu := compatible_stalk (i := a.i) a.generic Q.val u
  change g (_ * _) ∈ _
  rw [hu,← map_mul,hg]
  obtain ⟨w,hw⟩ := ht _ ⟨u,rfl⟩
  exact ⟨a.f.stalkMap Q.val w,(compatible_stalk (i := a.i) a.generic Q.val w).trans
    (congrArg a.i hw)⟩

theorem transfer_local (p : ℕ) (a : FieldMap Y X)
    (h : ∀ x : Y.S, IsIso (a.f.stalkMap x)) : Transfers p a := by
  intro φ
  obtain ⟨θ,hθ,_⟩ := conjugate_local p a h φ
  exact ⟨θ,hθ⟩

end BCHM.Session1.Transport
end
