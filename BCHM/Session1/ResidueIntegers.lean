module

public import BCHM.Session1.ResidueBase
public import BCHM.Session1.ResidueComparison
public import BCHM.Session1.ResidueGather
import Mathlib.CategoryTheory.Sites.Adjunction

/-! Integral sheaves and abelian sheaves give the same tests. The
direct image is computed on the full site, then restricted to the
bounded site by an equivalence. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
universe u
namespace BCHM.Session1.Lattice

abbrev modules (X : Scheme.{u}) := Sheaf X.smallEtaleTopology (ModuleCat.{u+1} ℤ)

variable {X U : Scheme.{u}} (π : X ⟶ U)
    {D : Type (u+1)} [Category.{u} D] (J : GrothendieckTopology D) (ρ : D ⥤ U.Etale)
    [ρ.IsContinuous J U.smallEtaleTopology]
    [(ρ ⋙ smallEtaleBaseChange π).IsContinuous J X.smallEtaleTopology]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u+1} ℤ)]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u+1} ℤ)]
    [HasSheafify J (ModuleCat.{u+1} ℤ)] [HasSheafify J AddCommGrpCat.{u+1}]

abbrev forgetEt (Y : Scheme.{u}) := sheafCompose Y.smallEtaleTopology forgetInt.{u}
abbrev intImage {X U : Scheme.{u}} (π : X ⟶ U) :=
  (smallEtaleBaseChange π).sheafPushforwardContinuous
    (ModuleCat.{u+1} ℤ) U.smallEtaleTopology X.smallEtaleTopology
abbrev restrictInt := ρ.sheafPushforwardContinuous (ModuleCat.{u+1} ℤ) J U.smallEtaleTopology

/-- The inverse coefficient equivalence also preserves the sheaf condition.
Use its counit to exhibit essential surjectivity on the sheaf categories. -/
theorem integer_sheaf_equivalence {C : Type*} [Category* C]
    (K : GrothendieckTopology C) : (sheafCompose K forgetInt.{u}).IsEquivalence := by
  let T := forgetInt.{u}
  have : K.HasSheafCompose T.inv :=
    hasSheafCompose_of_preservesLimitsOfSize (J := K) (F := T.inv)
  have : (sheafCompose K T).EssSurj := by
    refine ⟨fun G => ⟨(sheafCompose K T.inv).obj G, ⟨?_⟩⟩⟩
    exact ObjectProperty.isoMk _ ((Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft G.obj T.asEquivalence.counitIso ≪≫ Functor.rightUnitor G.obj)
  exact {}

theorem equivalent_coeff (Y : Scheme.{u}) : (forgetEt Y).IsEquivalence :=
  integer_sheaf_equivalence Y.smallEtaleTopology

theorem image_additive : (imageFunctor π J ρ).Additive where
  map_add := by intros; rfl

theorem image_limits : PreservesFiniteLimits (imageFunctor π J ρ) := by
  let F := imageFunctor π J ρ
  let T := sheafToPresheaf J AddCommGrpCat.{u+1}
  have ht : PreservesFiniteLimits (F ⋙ T) := by
    change PreservesFiniteLimits
      (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u+1} ⋙
        (Functor.whiskeringLeft _ _ _).obj (ρ ⋙ smallEtaleBaseChange π).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves F T

variable [(restrictInt J ρ).IsEquivalence] [(intImage π).Additive]
    [(imageFunctor π J ρ).Additive]
    [EnoughInjectives (modules X)] [EnoughInjectives (AbEt X)]

def integral_image (M : modules X) (A : AbEt X) (i : (forgetEt X).obj M ≅ A) (q : ℕ) :
    (((imageFunctor π J ρ).rightDerived q).obj A).obj ≅
      ((restrictInt J ρ).obj (((intImage π).rightDerived q).obj M)).obj ⋙ forgetInt.{u} := by
  let H := restrictInt J ρ ⋙ sheafCompose J forgetInt.{u}
  have : (forgetEt X).IsEquivalence := equivalent_coeff X
  have : (forgetEt X).Additive := ⟨by intros; rfl⟩
  have : (sheafCompose J forgetInt.{u}).IsEquivalence :=
    integer_sheaf_equivalence J
  have : H.IsEquivalence := by unfold H; infer_instance
  have : H.Additive := ⟨by intros; rfl⟩
  let e : forgetEt X ⋙ imageFunctor π J ρ ≅ intImage π ⋙ H := Iso.refl _
  exact (sheafToPresheaf J AddCommGrpCat.{u+1}).mapIso
    (((imageFunctor π J ρ).rightDerived q).mapIso i.symm ≪≫
      derived_change (forgetEt X) (intImage π) (imageFunctor π J ρ) H e M q)

end BCHM.Session1.Lattice
end
