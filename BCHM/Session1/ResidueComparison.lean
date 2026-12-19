module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Compute the right derived direct image before restricting the
target site and forgetting the integral module structure. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace BCHM.Session1.Lattice

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
    [Abelian C] [Abelian C'] [Abelian D] [Abelian D']
    (e : C ⥤ C') [e.IsEquivalence] [e.Additive]
    (F : C ⥤ D) [F.Additive] (G : C' ⥤ D') [G.Additive]
    (H : D ⥤ D') [H.Additive] [H.PreservesHomology]

def resolution_change {X : C} (I : InjectiveResolution X) :
    InjectiveResolution (e.obj X) where
  cocomplex := (e.mapHomologicalComplex _).obj I.cocomplex
  injective n := e.injective_obj_of_injective (I.injective n)
  ι := (singleMapHomologicalComplex e (ComplexShape.up ℕ) 0).inv.app X ≫
    (e.mapHomologicalComplex _).map I.ι
  quasiIso := by infer_instance

def derived_change [EnoughInjectives C] [EnoughInjectives C'] (i : e ⋙ G ≅ F ⋙ H)
    (X : C) (n : ℕ) :
    (G.rightDerived n).obj (e.obj X) ≅ H.obj ((F.rightDerived n).obj X) := by
  let I := InjectiveResolution.of X
  let J := resolution_change e I
  let K := (F.mapHomologicalComplex _).obj I.cocomplex
  let a : (G.mapHomologicalComplex _).obj J.cocomplex ≅
      (H.mapHomologicalComplex _).obj K :=
    HomologicalComplex.Hom.isoOfComponents (fun m => i.app (I.cocomplex.X m))
      (fun p q _ => (i.hom.naturality (I.cocomplex.d p q)).symm)
  refine J.isoRightDerivedObj G n ≪≫ (homologyFunctor D' _ n).mapIso a ≪≫ ?_ ≪≫
    H.mapIso (I.isoRightDerivedObj F n).symm
  exact (K.sc n).mapHomologyIso H

end BCHM.Session1.Lattice
end