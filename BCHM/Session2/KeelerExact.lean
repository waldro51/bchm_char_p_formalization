module

public import StacksCore.CategoryTheory.Abelian.Basic
public import StacksFrontier.AlgebraicGeometry.HighTwistVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.HighTwistDevissage.Cohomology
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple

universe u

namespace BCHM.Comparison.Keeler

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-- Vanishing of one cohomology group after a tensor twist. -/
def Vanish (M L : X.Modules) (q : ℕ) : Prop :=
  IsZero (Hgroup X.ringCatSheaf ⊤ q (Stacks.RelativeVeryAmple.tensorModules X M L))

namespace Vanish

variable {L L' M N : X.Modules} {q : ℕ}

theorem iso (e : M ≅ N) (d : L ≅ L') (h : Vanish M L q) : Vanish N L' q :=
  IsZero.of_iso h ((Hfunctor X.ringCatSheaf ⊤ q).mapIso
    (tensorModulesMapIso X e.symm d.symm))

theorem zero (h : IsZero M) : Vanish M L q := by
  let := Stacks.HighTwistDevissage.additive_hfunctor X ⊤ q
  let := Functor.flip_obj_additive
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) L
  exact (Hfunctor X.ringCatSheaf ⊤ q).map_isZero
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj L).map_isZero h)

variable [hL : IsInvertibleModule X L]

theorem extension {S : ShortComplex X.Modules} (hs : S.ShortExact)
    (h₁ : Vanish S.X₁ L q) (h₃ : Vanish S.X₃ L q) : Vanish S.X₂ L q :=
  Stacks.SerreAffinenessCriterion.isZero_hgroup_of_shortExact X ⊤
    (Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X L hs) q h₁ h₃

theorem quotient {S : ShortComplex X.Modules} (hs : S.ShortExact) (hq : 0 < q)
    (h₁ : Vanish S.X₁ L (q+1)) (h₂ : Vanish S.X₂ L q) : Vanish S.X₃ L q := by
  have d := Stacks.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived X.ringCatSheaf ⊤
  have t := Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X L hs
  exact (Stacks.HighTwistDevissage.isZero_hgroup_iff_isZero_functor_obj X.ringCatSheaf d hq _).1
    (Stacks.HighTwistDevissage.isZero_obj_of_shortExact_of_isZero _ t q
      ((Stacks.HighTwistDevissage.isZero_hgroup_iff_isZero_functor_obj X.ringCatSheaf d hq _).2 h₂)
      ((Stacks.HighTwistDevissage.isZero_hgroup_iff_isZero_functor_obj X.ringCatSheaf d
        (Nat.succ_pos q) _).2 h₁))

private theorem transfer_aux {C : Type*} [Category* C] [Abelian C]
    (P Q : C → Prop)
    (iso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (ext : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (quot : ∀ {S : ShortComplex C}, S.ShortExact → Q S.X₁ → P S.X₂ → P S.X₃)
    {A B : C} (f : A ⟶ B) (hk : Q (kernel f)) (hc : P (cokernel f)) (hm : P A) : P B := by
  have ha : (ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f))
      (cokernel.condition _)).ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have hb : (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f)
      (kernel.condition _)).ShortExact := ⟨ShortComplex.exact_kernel _⟩
  exact ext hb (iso (Abelian.coimageIsoImage f) (quot ha hk hm)) hc


/-- The two exact sequences through the image allow passage along any map,
provided the next cohomology of its kernel and this cohomology of its cokernel vanish. -/
theorem transfer (f : M ⟶ N) (hq : 0 < q) (hk : Vanish (kernel f) L (q+1))
    (hc : Vanish (cokernel f) L q) (hm : Vanish M L q) : Vanish N L q :=
  transfer_aux (fun T => Vanish (X := X) T L q) (fun T => Vanish (X := X) T L (q+1))
    (fun e => iso e (Iso.refl L)) (@extension X L q hL)
    (fun hs => @quotient X L q hL _ hs hq) f hk hc hm

end Vanish

end BCHM.Comparison.Keeler

end
