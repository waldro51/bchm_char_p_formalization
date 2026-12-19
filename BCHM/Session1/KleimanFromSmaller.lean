module

public import BCHM.Session1.KleimanAdvance
public import BCHM.Session1.KleimanPush
public import BCHM.Session1.KleimanAffine
public import BCHM.Session1.KleimanLocus
public import BCHM.Session1.KleimanUpper
public import BCHM.Session1.KleimanRemoval
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Positivity

/-! The higher dimensional induction step. The induction hypothesis
is used twice. It gives a comparison on the fixed divisor and allows
one to deduce ampleness from the resulting affine chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open Stacks.Ample Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}

theorem from_smaller [Infinite k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {n : ℕ} (hn : 2 ≤ n) (hdim : topologicalKrullDim X.S = n)
    (ih : ∀ L : Divisor X, ∀ hl : Cartier L, Uniform L →
      @OnSmaller X.S (sheaf hx L) (invertible hx L hl))
    (hd : Cartier D) (h : Uniform D) : AmpleCartier (toBase X) D := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  refine descent hx hp (2*(2^(n+1)+1)) hd h ?_
  intro T H ht ht₀ hh hh₀ a d r c ha hd' hr hc hgap hE hG
  let E := d • T-a • H
  let G := r • T-c • H
  have he : Cartier E := subCartier (multiple_cartier _ ht.1 d) (multiple_cartier _ hh.1 a)
  have hg : Cartier G := subCartier (multiple_cartier _ ht.1 r) (multiple_cartier _ hh.1 c)
  have : IsInvertibleModule X.S (sheaf hx T) := invertible hx T ht.1
  have : IsInvertibleModule X.S (sheaf hx E) := invertible hx E he
  have haT := ample_of_system ht
  have hT : Stacks.Ample.IsAmple X.S (sheaf hx T) := (absolute_ample hx hp ht.1).mpr haT
  obtain ⟨q,hq,hfix⟩ := compare_increments hx ht.1 ht₀ hT hh.1 he (ih E he hE)
    (show E + a • H = d • T from sub_add_cancel _ _)
  obtain ⟨m,hm,z,hz,hs⟩ := subtract_sections hx (finite_spaces hx hp)
    (base_iso k) haT (pencil_of_free hx ht ht₀) hh.1 (pencil_of_free hx hh hh₀)
    hn hdim hd' ha hr hc hq hgap (sections_upper hx ht.1 hT hdim) hfix
  have hmG := multiple_cartier G hg m
  have : IsInvertibleModule X.S (sheaf hx (m • G)) := invertible hx _ hmG
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.S.presheaf X.S.ringCatSheaf.property
      (sheaf hx (m • G)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp (invertible hx _ hmG)
  obtain ⟨t,V,hV,hchart⟩ := affine_chart hx (hh.power (Nat.mul_pos hq ha)) hmG hz hs
  obtain ⟨s,hs₁,hs₂⟩ := chart_to_section hx hmG hV hchart
  have hA := ample_of_affine_section k X.toSpec (sheaf hx (m • G))
    (ih _ hmG (hG m hm)) s hs₁ hs₂
  exact ample_root hg hm ((absolute_ample hx hp hmG).mp
    (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple _ _ hA))

end BCHM.Session1.Kleiman
end
