module

public import BCHM.Session1.KleimanTensor

/-! Ampleness from the lower-dimensional cases and a single affine
nonvanishing locus. Neither regularity nor a dimension bound on the
ambient scheme is needed for this step. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.SheafOfModules (nonvanishingOpen)
open Stacks.Cohomology.TwistedGradedModule (twist)
open Stacks.Cohomology.TwistedLocalizationMap
universe u
namespace BCHM.Session1.Kleiman
attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance] Stacks.SheafOfModules.tensorRightEquiv

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]

include f in
theorem ample_of_affine_section (h : OnSmaller L)
    (s : L.sections) (hu : IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) L s))
    (hne : (↑(nonvanishingOpen (X := X.toRingedSpace) L s) : Set X).Nonempty) :
    Scheme.Modules.IsAmple X L := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ L hL
  refine ample_of_onto k f L s hu fun J hJ => ?_
  let U := nonvanishingOpen (X := X.toRingedSpace) L s
  have hinvPow : Stacks.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (Stacks.SheafOfModules.TensorPower.tensorPower (Stacks.SheafOfModules.sectionSiteRing X)
        (Stacks.SheafOfModules.sectionSiteSheaf X) L ((1 : ℕ) : ℤ)) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
      (structureSheafRing X.toRingedSpace).property L _
  have _ : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (Stacks.SheafOfModules.TensorPower.tensorPower (Stacks.SheafOfModules.sectionSiteRing X)
        (Stacks.SheafOfModules.sectionSiteSheaf X) L ((1 : ℕ) : ℤ)) :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hinvPow
  have _ : _root_.SheafOfModules.IsCoherent (twist X L J ((1 : ℕ) : ℤ)) :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X J _
  let φ := twistHom X L s J 1
  have _ : (cokernel φ).IsCoherent := isCoherent_cokernel φ
  have _ : (Abelian.image φ).IsCoherent := isCoherent_kernel (cokernel.π φ)
  have _ : (kernel (Abelian.factorThruImage φ)).IsCoherent :=
    isCoherent_kernel (Abelian.factorThruImage φ)
  have hs (A : X.Modules) [A.IsCoherent]
      (ha : _root_.SheafOfModules.supp A ⊆ (↑U : Set X)ᶜ) :
      Stacks.HighTwistVanishing.HasHighTwistVanishing L A :=
    supported_vanishing k f L h A fun he =>
      Set.compl_ne_univ.mpr hne (Set.eq_univ_of_univ_subset (he ▸ ha))
  obtain ⟨N,hN⟩ := onto_tensor k f L φ
    (hs _ (supp_kernel (Abelian.factorThruImage φ) (Abelian.image.ι φ) U
      (fun V hv => by
        rw [Abelian.image.fac]
        exact (bijective_twistHom_app X L s J 1 hv).1)))
    (hs _ (supp_cokernel_twistHom_subset_compl X L s J 1))
  refine ⟨N,fun n hn G e => ?_⟩
  let i := Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (n : ℤ)
  exact onto_twist L s k f J _ G
    (e ≪≫ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} X.sheaf).obj J).mapIso i)
    (hN n hn)

end BCHM.Session1.Kleiman
end
