module

public import BCHM.Session1.ResidueClass
public import BCHM.Session1.ResidueIntegers
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ConstantCoefficientsCohomologyUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibleHomology

/-! Realize the first coefficient sheaf as the underlying abelian
sheaf of a constant torsion sheaf of finite integral modules. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Kummer
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
universe u
namespace BCHM.Session1.Lattice

theorem killed_of_mono {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (i : X ⟶ Y) [Mono i] (m : ℕ) (h : i ≫ (m • 𝟙 Y) = 0) :
    m • 𝟙 X = 0 := by
  apply (cancel_mono i).mp
  rwa [Preadditive.nsmul_comp,Category.id_comp,zero_comp,← Category.comp_id i,
    ← Preadditive.comp_nsmul]

theorem killed_lift {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.IsEquivalence]
    {X : C} {Y : D} (i : F.obj X ≅ Y) {m : ℕ} (h : m • 𝟙 Y = 0) :
    m • 𝟙 X = 0 := by
  apply F.map_injective
  rw [F.map_nsmul,F.map_id,F.map_zero]
  exact killed_of_mono i.hom _ (by rw [h,comp_zero])

theorem roots_killed (Y : Scheme.{u}) (ℓ : ℕ) : ℓ • 𝟙 (μ Y ℓ 1) = 0 := by
  unfold μ
  rw [pow_one]
  exact killed_of_mono (rootsOfUnityι.{u,0} Y ℓ) ℓ (rootsOfUnityι_comp_powMap.{u,0} Y ℓ)

variable {k : Type u} [Field k] [IsAlgClosed k]

theorem module_roots (B : BigEtaleSite.{u}) (X : Variety k) (hX : B.Contains X.S)
    {ℓ : ℕ} (hl : 0 < ℓ) (hu : (ℓ : k) ≠ 0) :
    ∃ M : modules X.S, IsBigSiteConstructibleEtaleModule B (B.obj X.S hX) ℤ M ∧
      IsTorsionEtaleModule.{u,0} ℤ X.S M ∧ Nonempty ((forgetEt X.S).obj M ≅ μ X.S ℓ 1) := by
  have : NeZero ℓ := ⟨hl.ne'⟩
  let A := ModuleCat.of ℤ (ULift.{u+1} (ZMod ℓ))
  let M := (constantSheaf X.S.smallEtaleTopology (ModuleCat.{u+1} ℤ)).obj A
  obtain ⟨e⟩ := nonempty_rootsOfUnity_iso_constant X.toSpec hl.ne' hu
  let i : (forgetEt X.S).obj M ≅ μ X.S ℓ 1 := by
    unfold μ
    rw [pow_one]
    exact (etaleModuleForgetConstantSheafIsoGeneral ℤ X.S).app A ≪≫ e
  have : (forgetEt X.S).IsEquivalence := equivalent_coeff _
  have : (forgetEt X.S).Additive := ⟨by intros; rfl⟩
  refine ⟨M,?_,isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero M ℓ hl
    (killed_lift (forgetEt X.S) i (roots_killed _ _)),⟨i⟩⟩
  have : Module.Finite ℤ A := by unfold A; infer_instance
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf ℤ B hX M).mp
    (isConstructibleEtaleModule_constantSheaf ℤ X.S A)

end BCHM.Session1.Lattice
end