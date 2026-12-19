module

public import BCHM.Session1.ResidueComap
public import BCHM.Session1.ResidueStrata
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Point tests on one stratum. The site point used for a point of the
stratum is its composite with the geometric morphism to the ambient site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits GrothendieckTopology AlgebraicGeometry
universe u
namespace BCHM.Session1.Lattice

abbrev Top (B : BigEtaleSite.{u}) (X : B.Scheme) :=
  SmallEtale.topology B X.obj X.property

abbrev Gp (B : BigEtaleSite.{u}) (X : B.Scheme) (x : X.obj) :=
  geometricPointSitePoint B X.obj X.property (GeometricPoint.ofPoint X.obj x)

abbrev IntEt (B : BigEtaleSite.{u}) (X : B.Scheme) :=
  Sheaf (Top B X) (ModuleCat.{u+1} ℤ)

attribute [local instance high] ModuleCat.hasLimitsOfSize

variable (B : BigEtaleSite.{u}) {S T : B.Scheme} (f : T ⟶ S)
    (g : SmallEtale B S.obj S.property ⥤ SmallEtale B T.obj T.property)
    [RepresentablyFlat g] [g.IsContinuous (Top B S) (Top B T)]
    [(g.sheafPushforwardContinuous (ModuleCat.{u+1} ℤ) (Top B S) (Top B T)).IsRightAdjoint]
    (h : ∀ x : T.obj, geometricPointFiber B S.obj S.property
      ((GeometricPoint.ofPoint T.obj x).map (B.inclusion.map f)) ≅ g ⋙ (Gp B T x).fiber)

include h in
theorem small_composite (x : T.obj) :
    InitiallySmall.{u} (g ⋙ (Gp B T x).fiber).Elements := by
  let p := geometricPointSitePoint B S.obj S.property
    ((GeometricPoint.ofPoint T.obj x).map (B.inclusion.map f))
  let e := CategoryOfElements.equivalenceOfNatIso (h x)
  have h₁ : Functor.Initial (fromInitialModel.{u} p.fiber.Elements) := inferInstance
  have h₂ : e.functor.IsEquivalence := e.isEquivalence_functor
  exact ⟨_,inferInstance,fromInitialModel.{u} p.fiber.Elements ⋙ e.functor,
    @Functor.initial_comp_equivalence _ _ _ _ _ _ (fromInitialModel.{u} p.fiber.Elements)
      e.functor h₁ h₂⟩

include h in
theorem stratum_tests [TopologicalSpace.NoetherianSpace T.obj] (E : ℕ → IntEt B S)
    (hf : ∀ x, Module.Finite ℤ (((Gp B T x).sheafFiber (A := ModuleCat.{u+1} ℤ)).obj
      ((g.sheafPullback (ModuleCat.{u+1} ℤ) (Top B S) (Top B T)).obj (E 2))))
    (hz : ∀ x y, y ⤳ x → ∃ e : Gp B T y ⟶ Gp B T x, ∀ q, q ≤ 2 →
      IsIso (e.sheafFiber.app
        ((g.sheafPullback (ModuleCat.{u+1} ℤ) (Top B S) (Top B T)).obj (E q)))) :
    ∃ (P : T.obj → Point.{u} (Top B S)) (Z : Set T.obj), Z.Finite ∧
      (∀ x V, (P x).fiber.obj V →
        (B.inclusion.map f) x ∈ Set.range ((SmallEtale.toEtaleSite B S.obj S.property).obj V).hom) ∧
      (∀ y ∈ Z, Module.Finite ℤ (((P y).sheafFiber (A := ModuleCat.{u+1} ℤ)).obj (E 2))) ∧
      (∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 → IsIso (e.sheafFiber.app (E q))) := by
  have hs : ∀ x, InitiallySmall.{u} (g ⋙ (Gp B T x).fiber).Elements := small_composite B f g h
  let hg : CoverPreserving (Top B S) (Top B T) g := CoverPreserving.of_isContinuous g _ _
  obtain ⟨Z,hZ,hgen⟩ := generic_samples (Set.univ : Set T.obj) isOpen_univ.isLocallyClosed
  refine ⟨fun x => (Gp B T x).comap g hg,Z,hZ,?_,?_,?_⟩
  · intro x V v
    let w := (h x).inv.app V v
    refine ⟨w.val default,?_⟩
    change (w.val ≫ B.inclusion.map V.obj.hom) default = (B.inclusion.map f) x
    rw [w.property]
    exact congrArg (fun t => B.inclusion.map f t) (GeometricPoint.ofPoint_liesOver _ _)
  · intro y _
    let a := ((Gp B T y).sheafFiberComapIso g hg (ModuleCat.{u+1} ℤ)).app (E 2)
    have : Module.Finite ℤ ((g.sheafPullback (ModuleCat.{u+1} ℤ) (Top B S) (Top B T) ⋙
        (Gp B T y).sheafFiber).obj (E 2)) := hf y
    exact Module.Finite.of_surjective a.inv.hom
      ((ConcreteCategory.bijective_of_isIso a.inv).2)
  · intro x
    obtain ⟨y,hy,_,hyx⟩ := hgen x trivial
    obtain ⟨e,he⟩ := hz x y hyx
    exact ⟨y,hy,over_map e g hg,fun q hq => specialization_over e g hg _ (he q hq)⟩

end BCHM.Session1.Lattice
end