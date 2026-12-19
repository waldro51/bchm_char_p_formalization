module

public import BCHM.Session1.KleimanEuler
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
import Mathlib.Tactic.Linarith

/-! Comparison on a fixed Cartier divisor. The equality for the first
difference of section counts only needs eventual vanishing for two
fixed coherent sheaves. A monomorphism on the quotient sheaf gives
the required inequality after twisting. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open Stacks.Ample Stacks.SheafOfModules.Invertible
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {T D E : Divisor X} [IsProper X.toSpec]

lemma times_coherent (F P : X.S.Modules) [F.IsCoherent] [IsInvertibleModule X.S P] :
    (times (Y := X.S) F P).IsCoherent := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf X.S.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  exact AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X.S F P

def times_add (F : X.S.Modules) (hd : Cartier D) (he : Cartier E) :
    times (Y := X.S) (times (Y := X.S) F (sheaf hx D)) (sheaf hx E) ≅
      times (Y := X.S) F (sheaf hx (D+E)) :=
  tensorProductAssociator X.S.presheaf X.S.ringCatSheaf.property F (sheaf hx D) (sheaf hx E) ≪≫
    tensorCongr (Y := X.S) (Iso.refl F) (tensorIso hx D E hd he)

variable (ht : Cartier T) [IsInvertibleModule X.S (sheaf hx T)]
  (hp : Stacks.Ample.IsAmple X.S (sheaf hx T))

include ht hp in
lemma eventual_positive (F : X.S.Modules) [F.IsCoherent] (hd : Cartier D) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ euler X.toSpec (times (Y := X.S) F (sheaf hx (D+m • T))) := by
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  have := times_coherent (X := X) F (sheaf hx D)
  filter_upwards [eventually_gt_atTop 0,
    eventual_euler X.toSpec (times (Y := X.S) F (sheaf hx D)) (sheaf hx T) hp]
    with m hm h
  let e := tensorCongr (Y := X.S) (Iso.refl (times (Y := X.S) F (sheaf hx D)))
    (powerIso hx T ht m hm) ≪≫ times_add hx F hd (multiple_cartier T ht m)
  rw [← euler_iso X.toSpec e,h]
  exact Int.natCast_nonneg _

include ht hp in
theorem increment (g : sheaf hx 0 ⟶ sheaf hx T) [hg : Mono g] (hd : Cartier D) :
    ∀ᶠ m : ℕ in atTop, (size ((m+1) • T+D) : ℤ) = size (m • T+D) +
      euler X.toSpec (times (Y := X.S) (cokernel g) (sheaf hx (D+m • T))) := by
  have := coherent hx T ht
  have := coherent hx 0 (zero_cartier X)
  filter_upwards [eventual_size hx D hd ht hp,
    eventual_size hx (T+D) (cartier_add ht hd) ht hp] with m h h'
  have hE := cartier_add hd (multiple_cartier T ht m)
  have : IsInvertibleModule X.S (sheaf hx (D+m • T)) := invertible hx _ hE
  have hs := euler_twist_add X.toSpec (hg := hg) (F := sheaf hx 0) (G := sheaf hx T) g (sheaf hx (D+m • T))
  rw [euler_iso X.toSpec (tensorIso hx _ _ ht hE),
    euler_iso X.toSpec (tensorIso hx _ _ (zero_cartier X) hE),
    zero_add,← add_assoc,h,h'] at hs
  rw [add_comm (m • T) D,succ_nsmul,add_comm (m • T) T,add_right_comm T (m • T) D]
  exact hs

include ht hp in
theorem fixed_increment (g : sheaf hx 0 ⟶ sheaf hx T) [hg : Mono g]
    (hd : Cartier D) (he : Cartier E) {l : ℕ} (h : E+D = l • T)
    (i : cokernel g ⟶ times (Y := X.S) (cokernel g) (sheaf hx E)) [hi : Mono i] :
    ∀ᶠ m : ℕ in atTop, size ((m+1) • T+D) + size ((m+l) • T) ≤
      size ((m+1+l) • T) + size (m • T+D) := by
  have := coherent hx T ht
  have := coherent hx 0 (zero_cartier X)
  have : IsInvertibleModule X.S (sheaf hx _) := invertible hx _ he
  have := isCoherent_cokernel g
  have := times_coherent (X := X) (cokernel g) (sheaf hx E)
  have := isCoherent_cokernel i
  filter_upwards [increment hx ht hp g hd,increment hx ht hp g (multiple_cartier T ht l),
    eventual_positive hx ht hp (cokernel i) hd] with m h₁ h₂ h₃
  have hm := cartier_add hd (multiple_cartier T ht m)
  have : IsInvertibleModule X.S (sheaf hx (D+m • T)) := invertible hx _ hm
  have h₄ := euler_twist_add X.toSpec (hg := hi) (F := cokernel g) (G := times (Y := X.S) (cokernel g) (sheaf hx E)) i (sheaf hx (D+m • T))
  rw [euler_iso X.toSpec (times_add hx (cokernel g) he hm),← add_assoc,h] at h₄
  rw [add_nsmul T (m+1) l,add_nsmul T m l]
  have h₅ := (le_add_of_nonneg_right h₃).trans_eq h₄.symm
  omega

end BCHM.Session1.Kleiman
end
