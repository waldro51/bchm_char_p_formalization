module

public import BCHM.Session1.KleimanSupport
import all StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TwistSectionRing

/-! Tensoring the multiplication map by an invertible module.
The two routes through the tensor products agree on every pure
tensor, including after a chosen identification of the source. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules
open Stacks.Cohomology.TwistedGradedModule (twist)
open Stacks.Cohomology.TwistedLocalizationMap (twistHom)
open Stacks.SheafOfModules.SectionPowerComposition (mul_app)
universe u
namespace BCHM.Session1.Kleiman

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf Tensor.sheafTensor

variable {X : Scheme.{u}} (L : X.Modules)
    [Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] Stacks.SheafOfModules.tensorRightEquiv

variable (s : L.sections)

private abbrev powerOne : X.Modules :=
  TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L ((1 : ℕ) : ℤ)

private abbrev value (U : X.Opens) : (powerOne L).val.obj (op U) :=
  (powerOne L).val.map (terminal.from U).op (sectionPower X L s 1)

private theorem multiply (F : X.Modules) (U : X.Opens) (x : F.val.obj (op U)) :
    (twistHom X L s F 1).val.app (op U) x =
      tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) F (powerOne L) x
        (value L s U) :=
  mul_app X L s F 1 U x

private theorem tensor_apply (P : X.Modules) {A B : X.Modules} (φ : A ⟶ B) (U : X.Opens)
    (x : A.val.obj (op U)) (y : P.val.obj (op U)) :
    ((tensorBy (X := X) P).map φ).val.app (op U)
        (tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) A P x y) =
      tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) B P (φ.val.app (op U) x) y :=
  tensorSections_tensorMapAt X.presheaf X.ringCatSheaf.property (op U) A B P P φ (𝟙 P) x y

private theorem multiply_iso (G H : X.Modules) (e : G ≅ H) :
    twistHom X L s G 1 ≫
      (Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property e (Iso.refl (powerOne L))).hom =
      e.hom ≫ twistHom X L s H 1 := by
  apply _root_.SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  ext x
  refine (congrArg (fun y =>
    (Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property e
      (Iso.refl (powerOne L))).hom.val.app (op U) y) (multiply L s G U x)).trans ?_
  exact (tensorSections_tensorProductIsoAt X.presheaf X.ringCatSheaf.property (op U)
    G H (powerOne L) (powerOne L) e (Iso.refl _) x (value L s U)).trans
      (multiply L s H U (e.hom.val.app (op U) x)).symm

private theorem multiply_tensor (F P : X.Modules) :
    let T := tensorBy (X := X) P
    let R := X.presheaf
    let a := Invertible.tensorProductAssociator R X.ringCatSheaf.property F P (powerOne L)
    let b := Invertible.tensorProductAssociator R X.ringCatSheaf.property F (powerOne L) P
    let c := Invertible.tensorProductIso R X.ringCatSheaf.property (Iso.refl F)
      (Invertible.tensorProductBraiding R X.ringCatSheaf.property P (powerOne L))
    twistHom X L s (T.obj F) 1 ≫ a.hom ≫ c.hom =
      T.map (twistHom X L s F 1) ≫ b.hom := by
  intro T R a b c
  refine Stacks.SheafOfModules.tensorSheaf_hom_ext X.presheaf X.ringCatSheaf.property
    (F := F) (G := P) ?_
  rintro ⟨U⟩ x y
  let z := value L s U
  let w := tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) F P x y
  refine (congrArg (fun t => c.hom.val.app (op U) (a.hom.val.app (op U) t))
    (multiply L s (T.obj F) U w)).trans ?_
  refine (congrArg (fun t => c.hom.val.app (op U) t)
    (tensorSections_associatorAt X.presheaf X.ringCatSheaf.property (op U) F P (powerOne L)
      x y z)).trans ?_
  let d := Invertible.tensorProductBraiding X.presheaf X.ringCatSheaf.property P (powerOne L)
  refine (tensorSections_tensorProductIsoAt X.presheaf X.ringCatSheaf.property (op U)
    F F _ _ (Iso.refl F) d x _).trans ?_
  refine (congrArg (tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) F _ x)
    (tensorSections_braidingAt X.presheaf X.ringCatSheaf.property (op U)
      P (powerOne L) y z)).trans ?_
  symm
  refine (congrArg (fun t => b.hom.val.app (op U) t)
    (tensor_apply P (twistHom X L s F 1) U x y)).trans ?_
  refine (congrArg (fun t => b.hom.val.app (op U)
    (tensorSectionsAt X.presheaf X.ringCatSheaf.property (op U) _ P t y))
      (multiply L s F U x)).trans ?_
  exact tensorSections_associatorAt X.presheaf X.ringCatSheaf.property (op U)
    F (powerOne L) P x z y

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

private theorem onto_square {A B C D : X.Modules} (φ : A ⟶ B)
    (ψ : C ⟶ D) (a : A ≅ C) (b : B ≅ D)
    (h : φ ≫ b.hom = a.hom ≫ ψ)
    (hs : Function.Surjective (cohomologyOverFieldMap k f ψ 1)) :
    Function.Surjective (cohomologyOverFieldMap k f φ 1) := by
  have he : φ = a.hom ≫ ψ ≫ b.inv := by rw [← Category.assoc, ← h, Category.assoc,
    b.hom_inv_id, Category.comp_id]
  rw [he,cohomologyOverFieldMap_comp,cohomologyOverFieldMap_comp]
  exact (onto_iso k f b.symm 1).comp (hs.comp (onto_iso k f a 1))

set_option backward.isDefEq.respectTransparency false in
theorem onto_twist (F P G : X.Modules) (e : G ≅ (tensorBy (X := X) P).obj F)
    (h : Function.Surjective (cohomologyOverFieldMap k f
      ((tensorBy (X := X) P).map (twistHom X L s F 1)) 1)) :
    Function.Surjective (cohomologyOverFieldMap k f (twistHom X L s G 1) 1) := by
  let T := tensorBy (X := X) P
  have h' : Function.Surjective (cohomologyOverFieldMap k f (twistHom X L s (T.obj F) 1) 1) := by
    let a := Invertible.tensorProductAssociator X.presheaf X.ringCatSheaf.property F P (powerOne L)
    let b := Invertible.tensorProductAssociator X.presheaf X.ringCatSheaf.property F (powerOne L) P
    let c := Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property (Iso.refl F)
      (Invertible.tensorProductBraiding X.presheaf X.ringCatSheaf.property P (powerOne L))
    refine onto_square k f _ _ (Iso.refl _) (a ≪≫ c ≪≫ b.symm) ?_ h
    change twistHom X L s (T.obj F) 1 ≫ a.hom ≫ c.hom ≫ b.inv = 𝟙 _ ≫ _
    rw [Category.id_comp,← Category.assoc,← Category.assoc]
    have hm : twistHom X L s (T.obj F) 1 ≫ a.hom ≫ c.hom =
        T.map (twistHom X L s F 1) ≫ b.hom := multiply_tensor L s F P
    rw [Category.assoc _ a.hom,hm,Category.assoc,b.hom_inv_id]
    exact Category.comp_id (T.map (twistHom X L s F 1))
  exact onto_square k f _ _ e (Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property
    e (Iso.refl (powerOne L))) (multiply_iso L s G _ e) h'

end BCHM.Session1.Kleiman
end
