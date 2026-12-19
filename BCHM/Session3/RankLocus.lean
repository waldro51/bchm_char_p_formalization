module
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.RestrictBase
import Mathlib.AlgebraicGeometry.Fiber

/-! Relative ampleness on the image of a scalar extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
variable {X Y V W Z T : Scheme.{u}}

theorem affine_ample (f : X ⟶ Y) [IsAffine Y] (L : X.Modules) [IsInvertibleModule X L]
    (h : IsRelativelyAmple f L) : IsAmple X L := by
  let i := (f ⁻¹ᵁ (⊤ : Y.Opens)).ι
  have : IsIso i := inferInstanceAs (IsIso X.topIso.hom)
  have h' := Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso (inv i) (pullbackModule i L)
    (h.2 ⊤ (isAffineOpen_top Y))
  refine (isAmple_congr _ _ ?_).mp h'
  exact (pullbackModuleCompIso (inv i) i L).symm ≪≫
    pullbackModuleCongr (IsIso.inv_hom_id i) L ≪≫ (Scheme.Modules.pullbackId X).app L

/-- The image of the second change of base factors through the first one. -/
theorem ample_factor {f : X ⟶ Y} {g : V ⟶ W} {h : Z ⟶ T}
    {i : V ⟶ X} {j : W ⟶ Y} {p : Z ⟶ X} {q : T ⟶ Y}
    (hi : IsPullback i g f j) (hp : IsPullback p h f q) (b : T ⟶ W) (he : b ≫ j = q)
    (L : X.Modules) [IsInvertibleModule X L]
    (ha : IsRelativelyAmple g (pullbackModule i L)) :
    IsRelativelyAmple h (pullbackModule p L) := by
  subst q
  let a := hi.lift p (h ≫ b) (by rw [Category.assoc,hp.w])
  have h₁ : a ≫ i = p := by simp [a]
  have h₂ : a ≫ g = h ≫ b := by simp [a]
  have hs : IsPullback a h g b := IsPullback.of_right (by rw [h₁];exact hp) h₂ hi
  refine (isRelativelyAmple_congr _ _ _ ?_).mp
    (Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback hs _ ha)
  exact (pullbackModuleCompIso a i L).symm ≪≫ pullbackModuleCongr h₁ L

def ampleLocus (f : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L] : Set Y :=
  {y | ∃ U : Y.Opens, y ∈ U ∧ IsRelativelyAmple (f ∣_ U) (pullbackModule (f ⁻¹ᵁ U).ι L)}

theorem open_ampleLocus (f : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L] :
    IsOpen (ampleLocus f L) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨U,hy,ha⟩
  exact ⟨U,fun z hz => ⟨U,hz,ha⟩,U.isOpen,hy⟩

theorem relative_of_image {f : X ⟶ Y} {g : V ⟶ W}
    {i : V ⟶ X} {j : W ⟶ Y} (hi : IsPullback i g f j)
    (hg : QuasiCompact g) (L : X.Modules) [IsInvertibleModule X L]
    (h : ∀ w : W, j w ∈ ampleLocus f L) :
    IsRelativelyAmple g (pullbackModule i L) := by
  apply Stacks.RelativeAmpleRestrictBase.isRelativelyAmple_of_forall_exists_isRelativelyAmple
    g _ hg
  intro w
  obtain ⟨U,hu,ha⟩ := h w
  let A := j ⁻¹ᵁ U
  have hp := (isPullback_morphismRestrict g A).flip.paste_horiz hi
  have hb := ample_factor (isPullback_morphismRestrict f U).flip hp (j ∣_ U)
    (morphismRestrict_ι j U) L ha
  exact ⟨A,hu,(isRelativelyAmple_congr _ _ _ (pullbackModuleCompIso (g ⁻¹ᵁ A).ι i L)).mp hb⟩

theorem fibre_of_factor {f : X ⟶ Y} {g : V ⟶ W} {i : V ⟶ X} {j : W ⟶ Y}
    (hi : IsPullback i g f j) (y : Y) (b : Spec (Y.residueField y) ⟶ W)
    (he : b ≫ j = Y.fromSpecResidueField y)
    (L : X.Modules) [IsInvertibleModule X L]
    (ha : IsRelativelyAmple g (pullbackModule i L)) :
    IsAmple (f.fiber y) (pullbackModule (f.fiberι y) L) := by
  exact affine_ample (f.fiberToSpecResidueField y) _
    (ample_factor hi (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) b he L ha)

end BCHM.Session3.Rank
end
