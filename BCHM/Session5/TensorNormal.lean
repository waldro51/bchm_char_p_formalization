module

public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Descent of integral closedness from the two partial fraction rings
of a tensor product of geometrically normal domains. -/
@[expose] public noncomputable section
open scoped TensorProduct
universe u
namespace BCHM.NR.Product

private theorem divides_image {R S : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [IsIntegrallyClosed S] (f : R →+* S) (hf : Function.Injective f)
    (m n : R) (hn : n ≠ 0)
    (h : IsIntegral R (algebraMap R (FractionRing R) m / algebraMap R (FractionRing R) n)) :
    ∃ y, f m = y * f n := by
  let g := (algebraMap S (FractionRing S)).comp f
  have hg : Function.Injective g := (IsFractionRing.injective S _).comp hf
  let l : FractionRing R →+* FractionRing S := IsFractionRing.lift hg
  have he (a : R) : l (algebraMap R _ a) = g a := IsFractionRing.lift_algebraMap hg a
  have hi := IsIntegral.map_of_comp_eq f l (RingHom.ext fun a => (he a).symm) h
  rw [map_div₀,he,he] at hi
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨y,IsFractionRing.injective S (FractionRing S) ?_⟩
  rw [map_mul,hy]
  exact (div_mul_cancel₀ _ (fun h' => hn (hg (h'.trans (map_zero g).symm)))).symm

variable {k A B F G : Type u} [Field k] [CommRing A] [CommRing B] [Field F] [Field G]
  [Algebra k A] [Algebra k B] [Algebra k F] [Algebra k G]
open Algebra.TensorProduct

private theorem intersection (a : A →ₐ[k] F) (b : B →ₐ[k] G)
    (hb : Function.Injective b) (y : F ⊗[k] B) (z : A ⊗[k] G)
    (e : map (AlgHom.id k F) b y = map a (AlgHom.id k G) z) :
    ∃ w : A ⊗[k] B, y = map a (AlgHom.id k B) w := by
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective b.toLinearMap
    (show LinearMap.ker b.toLinearMap = ⊥ from LinearMap.ker_eq_bot.mpr hb)
  refine ⟨TensorProduct.map LinearMap.id r z,?_⟩
  have h := congrArg (TensorProduct.map (LinearMap.id (R := k) (M := F)) r) e
  change ((TensorProduct.map LinearMap.id r) ∘ₗ
    (TensorProduct.map LinearMap.id b.toLinearMap)) y =
    ((TensorProduct.map LinearMap.id r) ∘ₗ (TensorProduct.map a.toLinearMap LinearMap.id)) z at h
  rw [← TensorProduct.map_comp,hr,LinearMap.id_comp,TensorProduct.map_id,
    LinearMap.id_apply,← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id] at h
  change y = ((TensorProduct.map a.toLinearMap LinearMap.id) ∘ₗ
    (TensorProduct.map LinearMap.id r)) z
  rw [← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id]
  exact h

private theorem inj {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra k A'] [Algebra k B']
    (a : A →ₐ[k] A') (b : B →ₐ[k] B') (ha : Function.Injective a)
    (hb : Function.Injective b) : Function.Injective (map a b) :=
  TensorProduct.map_injective_of_flat_flat a.toLinearMap b.toLinearMap ha hb

set_option maxHeartbeats 1200000 in
theorem normal_of_embeddings (a : A →ₐ[k] F) (b : B →ₐ[k] G)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hA : Algebra.IsGeometricallyNormal k A) (hB : Algebra.IsGeometricallyNormal k B)
    [IsDomain (F ⊗[k] G)] : IsDomain (A ⊗[k] B) ∧ IsNormalRing (A ⊗[k] B) := by
  let i := map a (AlgHom.id k B)
  let j := map (AlgHom.id k A) b
  let p := map (AlgHom.id k F) b
  let q := map a (AlgHom.id k G)
  have hi : Function.Injective i := inj _ _ ha Function.injective_id
  have hj : Function.Injective j := inj _ _ Function.injective_id hb
  have hp : Function.Injective p := inj _ _ Function.injective_id hb
  have hq : Function.Injective q := inj _ _ ha Function.injective_id
  have e (v : A ⊗[k] B) : p (i v) = q (j v) := by
    change (p.comp i) v = (q.comp j) v
    unfold p q i j
    rw [← Algebra.TensorProduct.map_comp,← Algebra.TensorProduct.map_comp]
    rfl
  have := Function.Injective.isDomain p hp
  have := Function.Injective.isDomain q hq
  have hd := Function.Injective.isDomain i hi
  have : IsIntegrallyClosed (F ⊗[k] B) :=
    (hB.isNormalRing_tensorProduct F).isIntegrallyClosed
  have : IsIntegrallyClosed (A ⊗[k] G) :=
    (IsNormalRing.congr (Algebra.TensorProduct.comm k G A).toRingEquiv
      (hA.isNormalRing_tensorProduct G)).isIntegrallyClosed
  suffices IsIntegrallyClosed (A ⊗[k] B) from ⟨hd,IsNormalRing.of_isIntegrallyClosed _⟩
  apply (isIntegrallyClosed_iff (FractionRing (A ⊗[k] B))).mpr
  intro x hx
  obtain ⟨m,n,hn,rfl⟩ := IsFractionRing.div_surjective (A ⊗[k] B) x
  have hn' := mem_nonZeroDivisors_iff_ne_zero.mp hn
  obtain ⟨y,hy⟩ := divides_image i.toRingHom hi m n hn' hx
  obtain ⟨z,hz⟩ := divides_image j.toRingHom hj m n hn' hx
  change i m = y * i n at hy
  change j m = z * j n at hz
  have ey : p y = q z := by
    apply mul_right_cancel₀ (show p (i n) ≠ 0 from
      fun h => hn' (hi (hp (by rw [h,map_zero,map_zero]))))
    rw [← map_mul,←hy,e,e,←map_mul,←hz]
  obtain ⟨w,rfl⟩ := intersection a b hb y z ey
  refine ⟨w,(eq_div_iff (show algebraMap _ (FractionRing (A ⊗[k] B)) n ≠ 0 from
    fun h => hn' (IsFractionRing.injective _ _ (h.trans (map_zero _).symm)))).mpr ?_⟩
  rw [← map_mul]
  exact congrArg _ (hi (by rw [map_mul,hy]))

end BCHM.NR.Product
end
