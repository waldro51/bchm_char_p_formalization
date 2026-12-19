module

public import BCHM.Session1.KleimanDegree
public import BCHM.Session1.KleimanLinear
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.AmpleQuasiAffinePullback.Basic
import Mathlib.Tactic.Positivity

/-! Numerical tests for integral divisors over any ground field. We
use the Picard degree on each finite parametrized curve, retaining
residue field degrees when the ground field is imperfect. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational

theorem transport {Z : Scheme.{u}} {L M : Z.Modules} [IsInvertibleModule Z L]
    [IsInvertibleModule Z M] (e : L ≅ M) (h : Stacks.Ample.IsAmple Z L) :
    Stacks.Ample.IsAmple Z M := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  exact Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple _ _
    (Scheme.Modules.isAmple_of_iso e (Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _ h))

variable {k : Type u} [Field k] {X Y : Variety k}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (g : Y.S ⟶ X.S)

theorem pulled (D : integral X) :
    ∃ E : integral Y, schemePullbackClass g (pic hx D) = pic hy E ∧
      Nonempty ((Scheme.Modules.pullback g).obj (sheaf hx D.val) ≅ sheaf hy E.val) := by
  obtain ⟨E,h⟩ := represented hy (schemePullbackClass g (pic hx D))
  refine ⟨E,h.symm,?_⟩
  have e := (pullbackClass_classOf g.toLRSHom.toShHom (sheaf hx D.val)
    (invertible hx D.val D.property)).symm.trans h.symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp e

variable {D H : Divisor X} (C : Curve X)

def testHom : integral X →+ ℤ :=
  (deg C).comp ((schemePullbackClassHom C.f).comp (pic hx))

/-- A real-valued extension of the integral pairing. We only apply
the numerical tests to Cartier divisors on normal varieties. -/
def weight (C : Curve X) (D : Divisor X) : ℝ :=
  if h : IsNormal X.S ∧ Cartier D then (testHom h.1 C ⟨D,h.2⟩ : ℝ) else 0

include hx

theorem weight_eq (hd : Cartier D) :
    weight C D = (testHom hx C ⟨D,hd⟩ : ℝ) := dif_pos ⟨hx,hd⟩

theorem weight_sum (hd : Cartier D) (hh : Cartier H) :
    weight C (D+H) = weight C D + weight C H := by
  rw [weight_eq hx C (cartier_add hd hh),weight_eq hx C hd,weight_eq hx C hh]
  change ((testHom hx C ((⟨D,hd⟩ : integral X) + ⟨H,hh⟩) : ℤ) : ℝ) = _
  rw [map_add, Int.cast_add]

theorem weight_sub (hd : Cartier D) (hh : Cartier H) :
    weight C (D-H) = weight C D - weight C H := by
  have h := weight_sum hx C (cartier_add hd (cartier_neg hh)) hh
  rw [neg_add_cancel_right] at h
  rw [sub_eq_add_neg]
  exact eq_sub_of_add_eq h.symm

theorem weight_natural (hd : Cartier D) (n : ℕ) :
    weight C (n • D) = (n : ℝ)*weight C D := by
  rw [weight_eq hx C (multiple_cartier D hd n),weight_eq hx C hd]
  change (↑(testHom hx C (n • (⟨D,hd⟩ : integral X))) : ℝ) = _
  rw [map_nsmul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]

theorem weight_equivalent (he : LinEq D H) (hd : Cartier D) (hh : Cartier H) :
    weight C D = weight C H := by
  have h : pic hx ⟨D,hd⟩ = pic hx ⟨H,hh⟩ :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ (invertible hx D hd)
      (invertible hx H hh)).mpr (Linear.equivalent hx he)
  rw [weight_eq hx C hd,weight_eq hx C hh]
  simp only [testHom,AddMonoidHom.comp_apply,h]

theorem weight_positive (hp : IsHProjective X.toSpec)
    (hh : AmpleCartier (toBase X) H) (hf : AlgebraicGeometry.IsFinite C.f) :
    0 < weight C H := by
  let M : integral X := ⟨H,hh.1⟩
  obtain ⟨E,he,⟨e⟩⟩ := pulled hx C.normal C.f M
  have : IsInvertibleModule X.S (sheaf hx M.val) := invertible hx _ M.property
  have : IsInvertibleModule C.T.S ((Scheme.Modules.pullback C.f).obj (sheaf hx M.val)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback C.f _
  have : IsInvertibleModule C.T.S (sheaf C.normal E.val) := invertible C.normal _ E.property
  have ha := Stacks.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isAffineHom C.f
    (sheaf hx M.val) ((absolute_ample hx hp M.property).mpr hh)
  rw [weight_eq hx C hh.1]
  change 0 < (deg C (schemePullbackClass C.f (pic hx M)) : ℝ)
  rw [he,Int.cast_pos]
  exact (ample_iff C E).mp ((absolute_ample C.normal C.proper E.property).mp (transport e ha))

end BCHM.Session1.Kleiman
end