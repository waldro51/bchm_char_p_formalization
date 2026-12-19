module

public import BCHM.Session4.JetPower
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.StructureSheafCoherent
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction Stacks.Ample
open scoped Classical
universe u
namespace BCHM.BPF
variable {S T B : Scheme.{u}} (i : T ⟶ S)

set_option backward.isDefEq.respectTransparency false in
private theorem closedIdealCoherent [IsClosedImmersion i] [IsLocallyNoetherian S] :
    (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).IsCoherent :=
  @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono S _
    (SheafOfModules.unit S.ringCatSheaf) (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)
    (Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit S)
    (Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf i)
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom))
    (inferInstanceAs
      (Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom))))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Global sections of a sufficiently high tensor power of an ample line
surject onto sections on a closed subscheme. This is relative Serre
vanishing over an affine Noetherian base, applied to the coherent ideal. -/
theorem serreUnit (q : S ⟶ B) [IsProper q] [IsAffine B] [IsLocallyNoetherian B]
    [IsClosedImmersion i] (P : Line S)
    (ha : letI := Jets.invModule P 1; IsAmple S (P.tensorModule 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : Γ((modulePullback i.toLRSHom.toShHom).obj (P.tensorModule n),⊤),
      ∃ s : Γ(P.tensorModule n,⊤),
        Stacks.RingedSpace.pullbackUnit i.toLRSHom.toShHom (P.tensorModule n) (op ⊤) s = t := by
  let I : S.Modules := Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom
  have : IsNoetherianRing Γ(B,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top B⟩
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian q
  have : _root_.SheafOfModules.IsCoherent I := closedIdealCoherent i
  have := Jets.invModule P 1
  obtain ⟨n₀,hn₀⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      (R := Γ(B,⊤)) (q ≫ B.isoSpec.hom) I (P.tensorModule 1) ha
  refine ⟨n₀,fun n hn t => ?_⟩
  have e := Stacks.RelativeVeryAmple.tensorModulesMapIso S (Iso.refl I) (Jets.powerIso P n)
  have h₁ := (hn₀ n 1 hn one_pos).of_iso
      ((_root_.Hfunctor S.ringCatSheaf ⊤ 1).mapIso e).symm
  have h₂ := (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    S.ringCatSheaf ⊤ 1 _).2 h₁
  have := P.tensorModuleInvertible n
  have h₃ := Stacks.Cohomology.AmpleH1.epi_globalSections_map_unit_app i (P.tensorModule n) h₂
  exact (ModuleCat.epi_iff_surjective _).mp h₃ t

end BCHM.BPF
end
