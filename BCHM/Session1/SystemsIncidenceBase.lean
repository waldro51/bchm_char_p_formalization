module

public import BCHM.Types.Systems
import BCHM.Session4.Stein
import BCHM.Session4.FibreDimensions
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective


/-! Flat base change of contractions, in particular for an affine-line
parameter. Flatness is used on each affine chart of the new base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] {X Y U V : Variety k}
    {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} {i : Y.S ⟶ X.S} {r : V.S ⟶ U.S}

private theorem baseApp (hs : IsPullback i q π r) [Flat r] (h : Contraction π)
    (A : U.S.Opens) (W : V.S.Opens) (ha : IsAffineOpen A) (hw : IsAffineOpen W)
    (hle : W ≤ r ⁻¹ᵁ A) : IsIso (q.app W) := by
  have := isProper_of_isProjectiveMorphism π h.1.1
  have hq := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hs hle le_rfl
    (UY := q ⁻¹ᵁ W) (by
      simp_rw [← Scheme.Hom.comp_preimage,hs.w,Scheme.Hom.comp_preimage,
        ← Scheme.Hom.preimage_inf,inf_eq_right.mpr hle])
    ha hw (π.isCompact_preimage ha.isCompact) (π.isQuasiSeparated_preimage ha.isQuasiSeparated)
  have eq := (isIso_pushoutSection_iff ..).mp hq
  rw [Scheme.Hom.app_eq_appLE]
  exact eq.isIso_inr_of_isIso (by rw [← Scheme.Hom.app_eq_appLE]; exact h.2.2.2 _)

set_option maxHeartbeats 850000 in
theorem flatContraction (hs : IsPullback i q π r) [Flat r] (h : Contraction π)
    (hy : IsNormal Y.S) (hv : IsNormal V.S) (hi : i ≫ X.toSpec = Y.toSpec)
    (hr : r ≫ U.toSpec = V.toSpec) : Contraction q := by
  have hp : ProjectiveOver q := by
    refine ⟨IsProjectiveMorphism.of_iso hs.isoPullback.symm (Iso.refl _) (by simp)
      (IsProjectiveMorphism.baseChange h.1.1 r),?_⟩
    rw [← hr,← Category.assoc,← hs.w,Category.assoc,h.1.2,hi]
  have : Surjective π := ⟨h.2.2.1⟩
  have : Surjective q := MorphismProperty.of_isPullback hs inferInstance
  refine ⟨hp,hv,this.surj,?_⟩
  obtain ⟨Z,f,g,hf,hg,hfin,he⟩ := Session4.stein q hp hy
  have : IsIso g := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun z => ?_
    obtain ⟨A,ha,hz,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (r z))
    obtain ⟨W,hw,hz',hle⟩ := exists_isAffineOpen_mem_and_subset
      (show z ∈ r ⁻¹ᵁ A from hz)
    have hq := baseApp hs h A W ha hw hle
    rw [← he,Scheme.Hom.comp_app] at hq
    have hg' := @IsIso.of_isIso_comp_right _ _ _ _ _ (g.app W) (f.app _) (hf.2.2.2 _) hq
    exact ⟨W,hz',(isIso_morphismRestrict_iff_isIso_app g hw).mpr hg'⟩
  intro W
  rw [← he,Scheme.Hom.comp_app]
  exact IsIso.comp_isIso' inferInstance (hf.2.2.2 _)

end BCHM.Bounded.Incidence
end
