module

public import BCHM.Session4.StageSerreCoordinates
public import BCHM.Session4.StageSeparatePoint
import BCHM.Session1.KleimanWeight
import BCHM.Session4.JetModule
import BCHM.Session1.KleimanSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample RingedSpaceModuleAdjunction
open scoped Classical
universe u
namespace BCHM.BPF
open Session1.Kleiman
open Foundations.Rational
variable {X T B : Scheme.{u}} {k : Type u} [Field k] {Y U : Variety k}

set_option backward.isDefEq.respectTransparency false in
theorem Line.extendibleOfAmple (q : X ⟶ B) [IsProper q] [IsAffine B] [IsLocallyNoetherian B]
    (P : Line X) (ha : letI := Jets.invModule P 1; IsAmple X (P.tensorModule 1)) :
    P.Extendible := by
  intro T i _ n hn t
  obtain ⟨r,s,hr,hs,he⟩ := serreExtendPower q i P ha hn t.matching
  refine ⟨r,⟨s,hs⟩,hr,?_⟩
  apply PatchSection.ext
  intro j x hj
  rw [PatchSection.value_pull]
  unfold PatchSection.value PatchSection.power
  dsimp only
  erw [Scheme.Hom.germ_stalkMap_apply,he]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem Line.extendibleOnAffine {q : Y.S ⟶ U.S} (hq : ProjectiveOver q)
    (hy : IsNormal Y.S) {D : Divisor Y} (ha : AmpleCartier q D)
    {P : Line Y.S} (hP : Presents P D) (O : U.S.affineOpens) :
    (P.pull (q ⁻¹ᵁ O.1).ι).Extendible := by
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq.1
  have : IsAffine O.1.toScheme := O.2
  have : IsLocallyNoetherian O.1.toScheme := LocallyOfFiniteType.isLocallyNoetherian O.1.ι
  apply Line.extendibleOfAmple (q ∣_ O.1)
  have : IsInvertibleModule Y.S (sheaf hy D) := invertible hy D ha.1
  have harr := ((relatively_ample hy D hq ha.1).mpr ha).2 O.1 O.2
  obtain ⟨e⟩ := Jets.presentationIso hy hP
  let j := (q ⁻¹ᵁ O.1).ι
  have := Jets.invModule (P.pull j) 1
  have := Stacks.InvertiblePullback.isInvertibleModule_pullback j (sheaf hy D)
  exact transport ((modulePullback j.toLRSHom.toShHom).mapIso e ≪≫ Jets.pullIso P j) harr

end BCHM.BPF
end
