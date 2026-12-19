module

public import BCHM.Session2.ResolutionLocus
public import BCHM.Types.BasePointFree
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! The open where the normalized blowup is unchanged. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Z W : Variety k} {I : X.S.IdealSheafData}

def outside {S : Scheme.{u}} (J : S.IdealSheafData) : S.Opens :=
  ⟨(J.support : Set S)ᶜ,J.support.isClosed.isOpen_compl⟩

/-- Over a chart of the isomorphism locus of the blowup, its finite
normalization is a finite birational morphism to a normal scheme. -/
theorem isoOutside (hx : IsNormal X.S) (q : Modification Z X)
    (hq : ∀ x, x ∉ I.support → IsoAt q.f x)
    (b : Modification W Z) (hb : IsFinite b.f)
    (r : Modification W X) (hr : b.f ≫ q.f = r.f) : IsIso (r.f ∣_ outside I) := by
  apply Resolution.iso_of_local
  intro x hx'
  obtain ⟨V,hxV,hiso⟩ := hq x hx'
  obtain ⟨w,hw⟩ := Resolution.surjective r x
  have hw' : q.f (b.f w) ∈ V := by
    rw [← Scheme.Hom.comp_apply,hr,hw]; exact hxV
  let U := q.f ⁻¹ᵁ V
  have : Nonempty U.toScheme := ⟨⟨b.f w,hw'⟩⟩
  have : Nonempty (b.f ⁻¹ᵁ U).toScheme := ⟨⟨w,hw'⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_of_isOpenImmersion (b.f ⁻¹ᵁ U).ι
  have : IsNormal U.toScheme := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro y
    let i := (q.f ∣_ V) ≫ V.ι
    have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion ((q.f ∣_ V) ≫ V.ι))
    let e := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
    have : IsDomain (U.toScheme.presheaf.stalk y) :=
      Function.Injective.isDomain e.symm e.symm.injective
    exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩
  have : IsFinite (b.f ∣_ U) := inferInstance
  have hi := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (b.birational.morphismRestrict U)
  exact ⟨V,hxV,hr ▸ Resolution.restrict_comp b.f q.f V hi hiso⟩

/-- Transport an affine open contained in an isomorphism locus to
the original variety, keeping track of the full inverse image. -/
theorem oldChart (r : Modification W X) {O : X.S.Opens}
    (hiso : IsIso (r.f ∣_ O)) {V : W.S.Opens} (hV : V ≤ r.f ⁻¹ᵁ O)
    (ha : IsAffineOpen V) :
    ∃ U : X.S.Opens, IsAffineOpen U ∧ U ≤ O ∧ ∀ w : W.S, r.f w ∈ U ↔ w ∈ V := by
  let j := (r.f ⁻¹ᵁ O).ι
  let i := j ≫ r.f
  have hi : IsOpenImmersion i := by
    rw [show i = (r.f ∣_ O) ≫ O.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hv : IsAffineOpen (j ⁻¹ᵁ V) := by
    apply j.isAffineOpen_iff_of_isOpenImmersion.mp
    rw [j.image_preimage_eq_opensRange_inf]
    change IsAffineOpen ((r.f ⁻¹ᵁ O).ι.opensRange ⊓ V)
    rwa [Scheme.Opens.opensRange_ι,inf_eq_right.mpr hV]
  refine ⟨i ''ᵁ (j ⁻¹ᵁ V),i.isAffineOpen_iff_of_isOpenImmersion.mpr hv,?_,?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact w.property
  intro w
  constructor
  · rintro ⟨z,hz,he⟩
    have hw : r.f w ∈ O := he ▸ (show i z ∈ O from z.property)
    have he' : i z = i (⟨w,hw⟩ : (r.f ⁻¹ᵁ O).toScheme) := he
    exact (show j z = w from congrArg j (i.isOpenEmbedding.injective he')) ▸
      (show j z ∈ V from hz)
  · intro hw
    exact ⟨⟨w,hV hw⟩,hw,rfl⟩

theorem oldStalk (r : Modification W X) {O : X.S.Opens}
    (hiso : IsIso (r.f ∣_ O)) (w : W.S) (hw : r.f w ∈ O) :
    IsIso (r.f.stalkMap w) := by
  let j := (r.f ⁻¹ᵁ O).ι
  let y : (r.f ⁻¹ᵁ O).toScheme := ⟨w, hw⟩
  have hq : IsOpenImmersion (j ≫ r.f) := by
    rw [show j ≫ r.f = (r.f ∣_ O) ≫ O.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ r.f).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (r.f.stalkMap (j y)) (j.stalkMap y) inferInstance hjq

end BCHM.BPF.Patch
end
