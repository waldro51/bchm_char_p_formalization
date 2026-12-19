module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
Geometric points of affine integral correspondences. We use ring maps rather
than choosing algebra structures on the residue fields. In particular the
two maps from the same affine algebra may give different algebra structures.
-/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit

variable {A B C K : Type u} [CommRing A] [CommRing B] [CommRing C] [Field K]

theorem kernelComp (f : A →+* B) (g : B →+* C) :
    RingHom.ker (g.comp f) = (RingHom.ker g).comap f := rfl

theorem kernelInj (f : A →+* B) (g : B →+* C) (hg : Function.Injective g) :
    RingHom.ker (g.comp f) = RingHom.ker f := by
  ext a
  change g (f a) = 0 ↔ f a = 0
  rw [← map_zero g, hg.eq_iff]

/-- A lift with a specified prime kernel. -/
theorem liftWithKernel [IsAlgClosed K] (f : A →+* B) (hf : f.IsIntegral)
    (x : A →+* K) (Q : Ideal B) [Q.IsPrime] (he : Q.comap f = RingHom.ker x) :
    ∃ y : B →+* K, y.comp f = x ∧ RingHom.ker y = Q := by
  let g := (Ideal.Quotient.mk Q).comp f
  have hker : RingHom.ker g = RingHom.ker x := by
    rw [kernelComp,Ideal.mk_ker,he]
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  let x' := Ideal.Quotient.lift (RingHom.ker g) x hker.le
  let := g.kerLift.toAlgebra
  let := x'.toAlgebra
  have : Module.IsTorsionFree (A ⧸ RingHom.ker g) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr g.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ RingHom.ker g) K := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    exact RingHom.lift_injective_of_ker_le_ideal _ _ hker.ge
  have hg : g.IsIntegral := hf.trans _ _ (RingHom.isIntegral_of_surjective _
    Ideal.Quotient.mk_surjective)
  have : Algebra.IsIntegral (A ⧸ RingHom.ker g) (B ⧸ Q) := ⟨hg.kerLift⟩
  let h : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker g] K := IsAlgClosed.lift
  refine ⟨h.toRingHom.comp (Ideal.Quotient.mk Q),?_,?_⟩
  · exact RingHom.ext fun a => h.commutes (Ideal.Quotient.mk _ a)
  · have hh : Function.Injective h.toRingHom := by
      apply (RingHom.injective_iff_ker_eq_bot _).mpr
      apply Ideal.IsIntegral.eq_bot_of_under_eq_bot (A ⧸ RingHom.ker g)
      change RingHom.ker (h.toRingHom.comp (algebraMap _ _)) = ⊥
      rw [show h.toRingHom.comp (algebraMap _ _) = x' from RingHom.ext h.commutes]
      exact (RingHom.injective_iff_ker_eq_bot x').mp (Module.isTorsionFree_iff_algebraMap_injective.mp
        (inferInstance : Module.IsTorsionFree (A ⧸ RingHom.ker g) K))
    rw [kernelInj _ _ hh,Ideal.mk_ker]

/-- The image of the closed subset cut out by I is cut out by its contraction. -/
theorem liftClosed [IsAlgClosed K] (f : A →+* B) (hf : f.IsIntegral)
    (x : A →+* K) (I : Ideal B) (h : I.comap f ≤ RingHom.ker x) :
    ∃ y : B →+* K, y.comp f = x ∧ I ≤ RingHom.ker y := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  obtain ⟨Q,hQ,hpr,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x) I h
  obtain ⟨y,hy,hy'⟩ := liftWithKernel f hf x Q he
  exact ⟨y,hy,hy'.symm ▸ hQ⟩

/-- An integral projection preserves the dimension of the closure of a point. -/
theorem coheight (f : A →+* B) (hf : f.IsIntegral) (P : PrimeSpectrum B) :
    Order.coheight P = Order.coheight (PrimeSpectrum.comap f P) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  apply Order.coheight_eq_of_strictMono
  · intro I J h
    exact Ideal.IsIntegral.under_lt_under (R := A) (show I.asIdeal < J.asIdeal from h)
  · intro I J h
    obtain ⟨Q,hQ,hpr,he⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral J.asIdeal I.asIdeal h.le
    refine ⟨⟨Q,hpr⟩,lt_of_le_of_ne hQ ?_,PrimeSpectrum.ext he⟩
    exact fun heq => h.ne (by rw [heq]; exact PrimeSpectrum.ext he)

end BCHM.BPF.Orbit
end
