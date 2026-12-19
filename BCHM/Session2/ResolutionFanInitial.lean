module

public import BCHM.Session2.ResolutionPlace
import BCHM.Session3.Frames
public import BCHM.Session2.ResolutionChart
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! The local rings of the normalized blowup are minimal among normal
local subrings which principalize the centre. This form of the universal
property works also for comparison rings which are not of finite type. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup
open Resolution
variable {k : Type u} [Field k] {X Y T : Variety k}

theorem genericOfImage (a : Modification T X) (y : T.S)
    (h : a.f y = genericPoint X.S) : y = genericPoint T.S := by
  obtain ⟨V,hv,hi⟩ := iso_generic a
  have hη := ((tfae_isDominant_of_isIntegral a.f).out 1 2).mp (birational a).isDominant
  let v : a.f ⁻¹ᵁ V := ⟨y,show a.f y ∈ V by rw [h];exact hv⟩
  let w : a.f ⁻¹ᵁ V := ⟨genericPoint T.S,show a.f _ ∈ V by rw [hη];exact hv⟩
  have e : (a.f ∣_ V) v = (a.f ∣_ V) w := by
    apply Subtype.ext
    change ((a.f ∣_ V) ≫ V.ι) v = ((a.f ∣_ V) ≫ V.ι) w
    rw [morphismRestrict_ι]
    exact h.trans hη.symm
  exact congrArg Subtype.val ((a.f ∣_ V).isOpenEmbedding.injective e)

theorem normalUniversal (T : Variety k) :
    ∃ (Y : Variety k) (b : Modification Y T), IsNormal Y.S ∧ AlgebraicGeometry.IsFinite b.f ∧
      ∀ (Z : Scheme.{u}) [AlgebraicGeometry.IsIntegral Z] [IsNormal Z] (f : Z ⟶ T.S),
        f (genericPoint Z) = genericPoint T.S → ∃! j : Z ⟶ Y.S, j ≫ b.f = f := by
  have := T.locallyFiniteType
  let hT := finite_irreducibleComponents_of_locallyOfFiniteType k T.toSpec
  let ν := T.S.normalization hT
  have hν : AlgebraicGeometry.IsFinite ν := isFinite_normalizationOverField k T.toSpec
  have hp := finiteProjective (X := T) ν
  have : IsLocallyNoetherian (T.S.normalizationScheme hT) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  let Y : Variety k := ⟨T.S.normalizationScheme hT, ν ≫ T.toSpec,
    quasiProjective_comp (X := T) ν hp⟩
  obtain ⟨a, ha⟩ := modification_of_birational (T := Y) (X := T) ν ⟨hp, rfl⟩
    (T.S.isBirational_normalization hT)
  refine ⟨Y, a, T.S.isNormal_normalizationScheme hT, ha.symm ▸ hν, fun Z _ _ g hg => ?_⟩
  rw [ha]
  apply Scheme.existsUnique_lift_normalization
  rintro ⟨η,hη⟩
  rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hη
  change g η ∈ genericPoints T.S
  rw [hη,hg,genericPoints_eq_singleton]
  rfl

def Universal (I : X.S.IdealSheafData) (a : Modification Y X) : Prop :=
  IsEffectiveCartierDivisor (I.comap a.f) ∧
    ∀ (Z : Scheme.{u}) [AlgebraicGeometry.IsIntegral Z] [IsNormal Z] (g : Z ⟶ X.S),
      g (genericPoint Z) = genericPoint X.S → IsEffectiveCartierDivisor (I.comap g) →
        ∃! j : Z ⟶ Y.S, j ≫ a.f = g

theorem universal (I : X.S.IdealSheafData) (hn : I ≠ ⊥) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ Universal I a := by
  have := isIntegral_blowUp I hn
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I, blowUpToBase I ≫ X.toSpec, quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨a, ha⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp, rfl⟩ (isBirational_blowUpToBase I hn)
  obtain ⟨Y,b,hy,_,hl⟩ := normalUniversal T
  refine ⟨Y,compose a b,hy,?_,?_⟩
  · change IsEffectiveCartierDivisor (I.comap (b.f ≫ a.f))
    rw [Scheme.IdealSheafData.comap_comp]
    have hu : IsEffectiveCartierDivisor (I.comap a.f) := by
      rw [ha]
      exact Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
    have h := invertible_pull b (I.comap a.f) (fun x => by
      obtain ⟨U,hU,hx,t,ht,he⟩ := exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hu x
      exact ⟨⟨U,hU⟩,hx,t,isRegular_iff_mem_nonZeroDivisors.mp ht,he⟩)
    refine isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun y => ?_
    obtain ⟨U,hy,t,ht,he⟩ := h y
    exact ⟨U.val,U.property,hy,t,isRegular_iff_mem_nonZeroDivisors.mpr ht,he⟩
  intro Z _ _ g hg hi
  let i : Z ⟶ T.S := blowUpLift I g hi
  have he : i ≫ a.f = g := by rw [ha]; exact blowUpLift_comp I g hi
  obtain ⟨j,hj,hj'⟩ := hl Z i (genericOfImage a _
    (show (i ≫ a.f) (genericPoint Z) = _ by rw [he,hg]))
  refine ⟨j,?_,fun l hl' => hj' _ ?_⟩
  · change j ≫ b.f ≫ a.f = g
    rw [← Category.assoc,hj,he]
  apply blowUpLift_unique I g hi
  rw [← ha,Category.assoc]
  exact hl'

end BCHM.Comparison.FanBlowup
end
end
