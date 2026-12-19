module

public import StacksFrontier.AlgebraicGeometry.AssociatedPointsMono.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finite
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.FromAmple
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.SectionPowerCohomology.CokernelSupport
import StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian

/-! On the scheme supporting the fixed quotient, a section of an
ample power can be chosen nonvanishing at all associated points.
The resulting injection is valid even for nonreduced divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.AlgebraicGeometry.AssociatedPointsMono
open Stacks.Cohomology.TwistedLocalizationMap (twistHom bijective_twistHom_app)
open Stacks.Cohomology.TwistedGradedModule (twist)
open Stacks.AlgebraicGeometry.CoherentTFAE
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
variable {X : Scheme.{u}} {F G : X.Modules}

/-- A version of the associated-point criterion using injectivity
on all sections over a neighbourhood. -/
theorem mono_on_open [IsLocallyNoetherian X]
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) (U : X.Opens)
    (hU : associatedPoints F ⊆ (U : Set X))
    (h : ∀ V : X.Opens, V ≤ U → Function.Injective (f.app V)) :
    Mono f := by
  apply mono_of_stalk_injective_on_associatedPoints
  intro x
  by_cases hx : x ∈ associatedPoints F
  · left
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨V,hxV,s,rfl⟩ := F.presheaf.exists_germ_eq z
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf s,
      Scheme.Modules.mapPresheaf_app] at hz
    have hz' : G.presheaf.germ V x hxV (f.app V s) = G.presheaf.germ V x hxV (0 : Γ(G,V)) :=
      hz.trans (map_zero _).symm
    obtain ⟨W,hxW,iV,iV',hres⟩ :=
      TopCat.Presheaf.germ_eq G.presheaf x hxV hxV (f.app V s) (0 : Γ(G,V)) hz'
    let B := W ⊓ U
    have hxB : x ∈ B := ⟨hxW,hU hx⟩
    have hBW : B ≤ W := inf_le_left
    have hBV : B ≤ V := hBW.trans iV.le
    have hres0 : G.presheaf.map (homOfLE hBV).op (f.app V s) = 0 := by
      have hfac : (homOfLE hBV : B ⟶ V) = homOfLE hBW ≫ iV := Subsingleton.elim _ _
      rw [hfac,show ((homOfLE hBW ≫ iV : B ⟶ V)).op = iV.op ≫ (homOfLE hBW).op from rfl,
        Functor.map_comp_apply,hres,map_zero,map_zero]
    have hnat : f.app B (F.presheaf.map (homOfLE hBV).op s) =
        G.presheaf.map (homOfLE hBV).op (f.app V s) := by
      simpa only [ConcreteCategory.comp_apply,Scheme.Modules.mapPresheaf_app] using
        congr($(f.mapPresheaf.naturality (homOfLE hBV).op) s)
    have hs0 : F.presheaf.map (homOfLE hBV).op s = 0 := by
      apply h B inf_le_right
      rw [hnat,hres0,map_zero]
    rw [← F.presheaf.germ_res_apply (homOfLE hBV) x hxB s,hs0]
    exact map_zero _
  exact Or.inr hx

section
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

private theorem avoid (L : X.Modules) [IsInvertibleModule X L] (ha : IsAmple X L)
    (S : Set X) (hs : S.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : (tensorPowModule X L (n : ℤ)).sections,
      S ⊆ (Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace)
        (tensorPowModule X L (n : ℤ)) s : Set X) := by
  obtain ⟨d,a,hd,ha'⟩ := Stacks.AmpleFiniteAvoidance.exists_nvLocus_containing_finite L ha hs
  have heq : (Stacks.TensorPowers.natTensorPow L d : X.Modules) = tensorPowModule X L (d : ℤ) :=
    Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L d
  let e : (Stacks.TensorPowers.natTensorPow L d : X.Modules) ≅ tensorPowModule X L (d : ℤ) :=
    eqToIso (C := X.Modules) heq
  let M := tensorPowModule X L (d : ℤ)
  let z := e.hom.app ⊤ (Stacks.SectionProduct.globalSection X _ a)
  refine ⟨d,hd,(Stacks.NonvanishingSpelling.sectionsEquiv X M).symm z,?_⟩
  have he : (Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M
        ((Stacks.NonvanishingSpelling.sectionsEquiv X M).symm z) : Set X) =
      Stacks.AmpleFiniteAvoidance.nvLocus L a :=
    (Stacks.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq X M _).trans
      (Stacks.Ample.nonvanishingLocus_congr e _)
  exact ha'.trans he.ge

end

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars Stacks.SheafOfModules.TensorSheafification.structureSheaf

theorem ample_injection [IsLocallyNoetherian X] (L : X.Modules) [IsInvertibleModule X L]
    (ha : IsAmple X L) (N : X.Modules) [N.IsCoherent] :
    ∃ n : ℕ, 0 < n ∧ ∃ g : N ⟶ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).obj N).obj
      (tensorPowModule X L (n : ℤ)), Mono g := by
  have : CompactSpace X := ha.1
  have hs : (associatedPoints N).Finite := by
    simpa using associatedPoints_inter_finite N ⊤ (by simpa using isCompact_univ (X := ↥X))
  obtain ⟨n,hn,s,hS⟩ := avoid L ha _ hs
  let M := tensorPowModule X L (n : ℤ)
  have hM : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property M := inferInstanceAs (IsInvertibleModule X M)
  have := Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
    (Stacks.SheafOfModules.sectionSiteRing X) (Stacks.SheafOfModules.sectionSiteSheaf X) M
  let φ := twistHom X M s N 1
  let P := Stacks.SheafOfModules.TensorPower.tensorPower (Stacks.SheafOfModules.sectionSiteRing X)
    (Stacks.SheafOfModules.sectionSiteSheaf X) M ((1 : ℕ) : ℤ)
  have hP : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
        (structureSheafRing X.toRingedSpace).property M _)
  have hcoh : (twist X M N ((1 : ℕ) : ℤ)).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X N P
  have : N.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent N).1
  have : (twist X M N ((1 : ℕ) : ℤ)).IsQuasicoherent :=
    (isQuasicoherent_isFiniteType_of_isCoherent _).1
  have hφ : Mono φ := mono_on_open φ _ hS (fun V hv =>
    (bijective_twistHom_app X M s N 1 hv).1)
  let e : P ≅ M := by
    simpa only [P,Nat.cast_one] using
      Stacks.SheafOfModules.TensorPower.tensorPowerOneIso (Stacks.SheafOfModules.sectionSiteRing X)
        (Stacks.SheafOfModules.sectionSiteSheaf X) M
  let i := ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj N).mapIso e
  exact ⟨n,hn,φ ≫ i.hom,mono_comp' hφ (inferInstanceAs (Mono i.hom))⟩

end BCHM.Session1.Kleiman
end
