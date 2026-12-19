module

public import BCHM.Session5.PicardRigid
public import BCHM.Session5.PicardComponent
import BCHM.Session5.PicardDegree
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurveRegistered
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVarietyProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Flat
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

/-! The degree-zero component of the rigidified Picard scheme of a smooth projective curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical CategoryTheory.MonObj
universe u
namespace BCHM.NR.Line
open Stacks.RigidifiedPicard Stacks.Picard
variable {k : Type u} [Field k] {C X : Variety k}

theorem subgroup_projective {Y : Over (Spec (.of k))} [IsProperVariety k Y.hom]
    (K : Grp (Over (Spec (.of k)))) (i : Y ≅ K.X) : IsProjectiveMorphism Y.hom := by
  have : IsProperVariety k K.X.hom := isProperVariety_of_iso i.symm
  exact projective_iso i (isProjectiveMorphism_of_isProjective_of_isAffine _
    (isProjective_of_isQuasiProjective_of_isProper_over_field k K.X.hom
      (isQuasiProjective_of_groupScheme_over_field K)))

variable [IsAlgClosed k]

def zeroDegree (C : Variety k) (hd : topologicalKrullDim C.S = 1)
    (hp : Stacks.HProjective.IsHProjective C.toSpec) (c : ofScheme C.S) : Prop :=
  letI : IsProper C.toSpec := isProper_of_isProjectiveMorphism _ hp
  invertibleCurveDegreeHom k C.toSpec hd.le c = 0

set_option maxHeartbeats 1500000 in
theorem classifies (C : Variety k) (hs : NV.Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : Stacks.HProjective.IsHProjective C.toSpec) :
    Nonempty (Classifier C (zeroDegree C hd hp)) := by
  have : IsCurve k C.toSpec := isCurve hd hp
  have : IsProper C.toSpec := isProper_of_isProjectiveMorphism _ hp
  have hc : AlgebraicGeometry.IsRegular C.S :=
    ((isRegular_tfae C.S).out 1 2 rfl rfl).mpr ⟨inferInstance,hs⟩
  have hn : IsNormal C.S := isNormal_of_isRegular _ hc
  have : Smooth C.toSpec := smooth_of_isRegular_over_perfectField C.toSpec hc
  have : GeometricallyIrreducible C.toSpec := geometricallyIrreducible_of_isCurve_of_isSepClosed k _
  have : SmoothOfRelativeDimension 1 C.toSpec := smoothOfRelativeDimension_one_of_isCurve k _
  obtain ⟨σ,hσ,P,e,_,_,hv,hb,⟨K,i,_⟩,_⟩ := exists_picardScheme k C.toSpec hp
  let hdim := topologicalKrullDim_fiber_le_one_of_isCurve k C.toSpec
  let U := degreeLocus C.toSpec hdim σ hσ P e 0
  let Z := degreeLocusOver C.toSpec hdim σ hσ P e 0
  have : IsProperVariety k (U.ι ≫ P.X.hom) := (hv 0).2.1
  have : IsProperVariety k Z.hom := (hv 0).2.1
  have : SmoothOfRelativeDimension (genus C.toSpec) (U.ι ≫ P.X.hom) := (hv 0).2.2.1
  have : Smooth (U.ι ≫ P.X.hom) := SmoothOfRelativeDimension.smooth (genus C.toSpec) _
  have hz := subgroup_projective (Y := Z) K.carrier i
  refine component (Y := P.X) hn _ U hz (universalClass C.toSpec σ hσ P e) ?_ ?_
    (allFamilies C σ hσ P e)
  · rw [point_comparison]
    exact hb 0
  · intro r hr
    rw [point_comparison] at hr
    apply (range_subset_degreeLocus_iff C.toSpec hdim σ hσ P e r 0).mpr
    intro s
    exact (degree_pointClassOf C.toSpec hd.le hdim σ hσ P e r s).trans hr

theorem jacobian (C : Variety k) (hs : NV.Regular C) (hd : topologicalKrullDim C.S = 1)
    (hp : Stacks.HProjective.IsHProjective C.toSpec) : Nonempty (Jacobian C) := by
  obtain ⟨R⟩ := classifies C hs hd hp
  have hn : IsNormal C.S := isNormal_of_isRegular _
    (((isRegular_tfae C.S).out 1 2 rfl rfl).mpr ⟨inferInstance,hs⟩)
  exact R.jacobian hn (picardDegree_zero_iff C hs hn hd hp)

theorem seeSaw (hn : IsNormal X.S) (C : Variety k) (hs : NV.Regular C)
    (hd : topologicalKrullDim C.S = 1) (hp : Stacks.HProjective.IsHProjective C.toSpec)
    (P : Product X C) (D : Divisor P.W) (hc : Cartier D)
    (hz : ∀ x : X.S, IsClosed ({x} : Set X.S) → P.atFirst D x 0) :
    ∃ A : Divisor X, RestrictsCartier P.fst A D := by
  obtain ⟨R⟩ := classifies C hs hd hp
  have hC : IsNormal C.S := isNormal_of_isRegular _
    (((isRegular_tfae C.S).out 1 2 rfl rfl).mpr ⟨inferInstance,hs⟩)
  have : IsProper C.toSpec := isProper_of_isProjectiveMorphism _ hp
  exact R.seeSaw hC (map_zero (invertibleCurveDegreeHom k C.toSpec hd.le)) hn P D hc hz

end BCHM.NR.Line
end
