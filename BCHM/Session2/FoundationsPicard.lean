module

public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafVanishingTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.CohomologySequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.ConstantRootsOfUnity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ProperSmoothCurveNoetherian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstantCoefficientsCohomology
import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Data.Nat.Prime.Basic

/-!
# Picard classes modulo a prime invertible on a proper variety

The compactification by the identity identifies ordinary cohomology
with compactly supported cohomology. Apply finiteness to constant finite
coefficients, then identify the coefficient sheaf with the roots of unity.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Kummer
open scoped Classical
universe u

namespace BCHM.Foundations.Picard
attribute [local instance high] Scheme.hasSheafify_smallEtaleTopology
  Scheme.wEqualsLocallyBijective_smallEtaleTopology
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

set_option maxHeartbeats 1600000 in
private theorem finiteConstant (f : X ⟶ Spec (.of k)) [IsProper f] [CompactSpace X]
    [QuasiSeparatedSpace X] (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :
    Finite (Sheaf.H.{u+1} ((constantSheaf X.smallEtaleTopology
      AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod (ℓ ^ m))))) 2) := by
  let B := BigEtaleSite.ofSet {X}
  let Y : B.Scheme := B.obj X (BigEtaleSite.contains_ofSet _ (by simp))
  have : CompactSpace Y.obj := inferInstanceAs (CompactSpace X)
  have : QuasiSeparatedSpace Y.obj := inferInstanceAs (QuasiSeparatedSpace X)
  let j := CompactificationOf.ofProper f
  let Λ := ZMod (ℓ ^ m)
  let M : ModuleCat.{u+1} Λ := ModuleCat.of Λ (ULift.{u+1} Λ)
  have : Finite M := inferInstanceAs (Finite (ULift.{u+1} Λ))
  let F : EtaleModules.{u,0} Λ X :=
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u+1} Λ)).obj M
  have hc := isConstructibleEtaleModule_constantSheaf_of_finite B Y Λ M Module.Finite.of_finite
  have ht := isTorsionEtaleModule_of_natCast_eq_zero Λ (ℓ ^ m)
    (pow_pos (Fact.out : ℓ.Prime).pos m) (ZMod.natCast_self _) F
  have := TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod B Y f j ℓ m
    (fun _ _ g _ _ _ hd _ p _ q =>
      isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian B g hd p q)
    F hc ht 2
  let G := ((etaleModuleGlobalSections.{u,0} Λ X).rightDerived 2).obj F
  have : Module.Finite Λ G :=
    Module.Finite.equiv ((compactlySupportedCohomologyGroupSingleIso Λ k f j 2 F ≪≫
      ((etaleModuleGlobalSections.{u,0} Λ X).rightDerived 2).mapIso
        ((etaleModuleExtensionByZeroIdIso Λ X).app F)).toLinearEquiv)
  let A := AddCommGrpCat.of (ULift.{u+1} Λ)
  let H := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj A
  have : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u+1}).Additive :=
    Stacks.Cohomology.GlobalSections.additive_Γ.{0} X.smallEtaleTopology
  let e := ((etaleModuleCohomologyForgetIso.{u,0} Λ X 2).app F) ≪≫
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u+1}).rightDerived 2).mapIso
      ((etaleModuleForgetConstantSheafIso.{u,0} Λ X).app M) ≪≫
    ((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0}
      X.smallEtaleTopology 2).app H)
  have : Finite G := Module.finite_of_finite Λ
  exact Finite.of_equiv G e.addCommGroupIsoToAddEquiv.toEquiv

set_option maxHeartbeats 1000000 in
private theorem finiteRoots (f : X ⟶ Spec (.of k)) [IsProper f] [CompactSpace X]
    [QuasiSeparatedSpace X] (ℓ : ℕ) [Fact ℓ.Prime] (hℓk : IsUnit (ℓ : k)) :
    Finite (Sheaf.H.{u+1} (rootsOfUnitySheaf.{u,0} X ℓ) 2) := by
  let A := AddCommGrpCat.of (ULift.{u+1} (ZMod ℓ))
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj A
  obtain ⟨e⟩ := nonempty_constantSheaf_iso_rootsOfUnitySheaf.{u,0} k f ℓ
    (Fact.out : ℓ.Prime).pos hℓk A ⟨AddEquiv.ulift⟩
  have h : Finite (Sheaf.H.{u+1} F 2) := by
    exact Eq.mp (congrArg (fun n : ℕ =>
      Finite (Sheaf.H.{u+1} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod n)))) 2)) (pow_one ℓ)) (finiteConstant f ℓ 1)
  exact Finite.of_equiv (Sheaf.H.{u+1} F 2) (SmallEtale.extPostcompIsoAddEquiv.{u+1} e 2).toEquiv

set_option maxHeartbeats 1000000 in
theorem classes (f : X ⟶ Spec (.of k)) [IsProper f] [CompactSpace X]
    [QuasiSeparatedSpace X] {p : ℕ} [CharP k p] (hp : p.Prime) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) :
    ∃ (T : Type (u+1)) (_ : Finite T) (c : Stacks.Picard.ofScheme X → T),
      ∀ x y, c x = c y → ∃ z : Stacks.Picard.ofScheme X, ℓ • z = x - y := by
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have hu : IsUnit (ℓ : k) := isUnit_iff_ne_zero.mpr fun h =>
    hne ((hℓ.dvd_iff_eq hp.ne_one).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h))
  have hv : IsUnit (ℓ : Γ(X, ⊤)) := by
    simpa only [map_natCast] using hu.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  let e := etaleH1MultiplicativeAddEquivPicard.{u+1,0,u} X
  let d := kummerδ.{u+1,u,0} X hℓ.ne_zero hv 1
  refine ⟨_,finiteRoots f ℓ hu,fun x => d (e.symm x),fun x y h => ?_⟩
  change d (e.symm x) = d (e.symm y) at h
  have hx : d (e.symm (x - y)) = 0 := by rw [map_sub,map_sub,h,sub_self]
  obtain ⟨z,hz⟩ := (mem_range_sheafH_map_powMap_iff.{u+1,u,0} X hℓ.ne_zero hv 1
    (e.symm (x - y))).mpr hx
  rw [sheafH_map_powMap] at hz
  exact ⟨e z, by rw [← map_nsmul, hz, e.apply_symm_apply]⟩

end BCHM.Foundations.Picard
end
