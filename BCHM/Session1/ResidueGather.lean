module

public import BCHM.Session1.ResiduePoint
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EpiMono

/-! Assemble integral module tests on the strata into a single family
of tests with finite groups of values for the underlying abelian sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits GrothendieckTopology AlgebraicGeometry
universe u
namespace BCHM.Session1.Lattice

abbrev forgetInt : ModuleCat.{u+1} ℤ ⥤ AddCommGrpCat.{u+1} := forget₂ _ _

theorem finite_stalk {A : AddCommGrpCat.{u+1}} {M : ModuleCat.{u+1} ℤ}
    (i : A ≅ forgetInt.obj M) (h : Module.Finite ℤ M)
    {ℓ : ℕ} (hl : 0 < ℓ) (hk : ℓ • 𝟙 A = 0) : Finite A := by
  have hm : Finite M := by
    apply Module.finite_of_fg_torsion M
    intro x
    refine ⟨⟨(ℓ : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hl.ne')⟩,?_⟩
    refine (Nat.cast_smul_eq_nsmul ℤ ℓ x).trans ?_
    have ht : ℓ • 𝟙 (forgetInt.obj M) = 0 := by
      rw [← i.inv_hom_id,← Preadditive.comp_nsmul,← Category.id_comp i.hom,
        ← Preadditive.nsmul_comp, hk, zero_comp, comp_zero]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom ht) x
  exact Finite.of_injective i.hom (ConcreteCategory.bijective_of_isIso i.hom).1

theorem gather_tests {B : BigEtaleSite.{u}} {S : B.Scheme}
    (E : ℕ → IntEt B S) (G : ℕ → Sheaf (Top B S) AddCommGrpCat.{u+1})
    [HasSheafify (Top B S) AddCommGrpCat.{u+1}]
    (a : ∀ q, (G q).obj ≅ (E q).obj ⋙ forgetInt)
    {ℓ : ℕ} (hl : 0 < ℓ) (hk : ℓ • 𝟙 (G 2) = 0)
    {n : ℕ} (T : Fin n → B.Scheme) (f : ∀ i, T i ⟶ S)
    (hc : ∀ y : S.obj, ∃ i, y ∈ Set.range (B.inclusion.map (f i)))
    (hp : ∀ i, ∃ (P : (T i).obj → Point.{u} (Top B S)) (Z : Set (T i).obj), Z.Finite ∧
      (∀ x V, (P x).fiber.obj V →
        (B.inclusion.map (f i)) x ∈ Set.range ((SmallEtale.toEtaleSite B S.obj S.property).obj V).hom) ∧
      (∀ y ∈ Z, Module.Finite ℤ (((P y).sheafFiber (A := ModuleCat.{u+1} ℤ)).obj (E 2))) ∧
      (∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 → IsIso (e.sheafFiber.app (E q)))) :
    ∃ (I : Type u) (P : I → Point.{u} (Top B S)) (Z : Set I), Z.Finite ∧
      (∀ y : S.obj, ∃ x, ∀ V, (P x).fiber.obj V →
        y ∈ Set.range ((SmallEtale.toEtaleSite B S.obj S.property).obj V).hom) ∧
      (∀ y ∈ Z, Finite (((P y).sheafFiber (A := AddCommGrpCat.{u+1})).obj (G 2))) ∧
      (∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
        Function.Bijective (e.sheafFiber.app (G q))) := by
  choose p Z hZ hr hf he using hp
  let I := Σ i, (T i).obj
  let P : I → Point.{u} (Top B S) := fun x => p x.1 x.2
  let W : Set I := ⋃ i, Sigma.mk i '' Z i
  have : PreservesFilteredColimitsOfSize.{u,u} forgetInt.{u} := by unfold forgetInt; infer_instance
  refine ⟨I,P,W,Set.finite_iUnion (fun i => (hZ i).image _),?_,?_,?_⟩
  · intro y
    obtain ⟨i,x,rfl⟩ := hc y
    exact ⟨⟨i,x⟩, hr i x⟩
  · intro y hy
    obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hy
    let U := (p i z).sheafFiber (A := AddCommGrpCat.{u+1})
    have : AB5OfSize.{u,u} AddCommGrpCat.{u+1} := AB5OfSize_of_univLE.{u,u,u+1,u+1} _
    have : U.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products _
    refine finite_stalk (stalk_change (p i z) forgetInt _ _ (a 2)) (hf i z hz) hl ?_
    simpa only [U.map_nsmul,U.map_id,U.map_zero] using congrArg U.map hk
  · rintro ⟨i,x⟩
    obtain ⟨y,hy,e,he'⟩ := he i x
    refine ⟨⟨i,y⟩,Set.mem_iUnion.mpr ⟨i,_,hy,rfl⟩,e,fun q hq => ?_⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      (specialization_change e forgetInt _ _ (a q) (he' q hq))

end BCHM.Session1.Lattice
end