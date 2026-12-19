module

public import BCHM.Intersection
import BCHM.Divisors
import BCHM.Session1.BoundedDegree
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BBVeryAmple
import BCHM.Session5.AmpleSums
import BCHM.Session2.DilutionRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding linear systems on a regular surface

Use a very ample multiple of the polarization. An effective integral divisor of
bounded mixed degree is contained in a hypersurface of bounded degree. This
gives a uniform injection on section spaces, including for degree zero.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Foundations.Surface
open Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H P D : Divisor X}

/-- Changing a rational trivialization scales all projective coordinates
by the same function, preserving their generating loci and all ratios. -/
private theorem shift {t : X.F} (he : CanEmbed (complete H 1) H) (ht : Principal P t)
    (m : ℕ) : CanEmbed (complete (H - m • P) 1) (H - m • P) := by
  obtain ⟨n,s,⟨hc,hs,hg,hc'⟩,_⟩ := he
  have h0 := pow_ne_zero m ht.1
  let u := fun i => s i * t^m
  have hu (i) : u i ≠ 0 := mul_ne_zero (hs i).1 h0
  have h (i) (R : Prime X) :
      (ord R (u i) : ℝ) + (↑(1:ℕ) : ℝ) * (H - m • P) R =
      (ord R (s i) : ℝ) + (↑(1:ℕ) : ℝ) * H R := by
    simp only [u,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,ht.2,ord,
      Scheme.ord_mul (hs i).1 h0,Scheme.ord_pow,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,Nat.cast_one,one_mul]
    ring
  have hs' (i) : u i ∈ complete (H - m • P) 1 := by
    apply (unroundedSectionTest _ _ _ _ (hu i)).mpr
    intro R hr
    rw [h]
    exact (unroundedSectionTest _ _ _ _ (hs i).1).mp (hs i).2 R hr
  have hg' (i) (x : X.S) : GeneratesAt (H - m • P) 1 (u i) x ↔ GeneratesAt H 1 (s i) x := by
    constructor
    · rintro ⟨_,V,hx,hV⟩
      exact ⟨(hs i).1,V,hx,fun R hr => (h i R).symm.trans (hV R hr)⟩
    · rintro ⟨_,V,hx,hV⟩
      exact ⟨hu i,V,hx,fun R hr => (h i R).trans (hV R hr)⟩
  refine ⟨n,u,⟨?_,fun i => ⟨hu i,hs' i⟩,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨V,a,hx,ha,hV⟩ := hc x
    refine ⟨V,a/t^m,hx,div_ne_zero ha h0,fun R hr => ?_⟩
    simp [hV R hr,ht.2,ord,Scheme.ord_div _ ha h0,nsmul_eq_mul]
  · intro x
    obtain ⟨i,hi⟩ := hg x
    exact ⟨i,(hg' i x).mpr hi⟩
  · intro i
    obtain ⟨V,hn,hv,hi,hr⟩ := hc' i
    refine ⟨V,hn,hv,fun x => (hi x).trans (hg' i x).symm,?_⟩
    simpa only [u,mul_div_mul_right _ _ h0] using hr
  · rintro _ ⟨i,rfl⟩
    exact hs' i

/-- All translates by negative integral multiples of a principal divisor are
still very ample. Their mixed degrees are bounded below, so the principal
divisor has nonpositive degree. -/
private theorem principal_le (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X 2) (he : CanEmbed (complete H 1) H)
    (d : Divisor X →ₗ[ℝ] ℝ) (hd : ∀ A, d A = I.value (Fin.cons A (fun _ => H)))
    {t : X.F} (ht : Principal P t) : d P ≤ 0 := by
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt (d H / d P)
  have hl := GrowthBound.mixedDegree hx hp hr I he (shift he ht m)
  rw [← hd,map_sub,map_nsmul,nsmul_eq_mul] at hl
  linarith [(div_lt_iff₀ h).mp hm]

private theorem section_bound (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X 2) (he : CanEmbed (complete H 1) H)
    (d : Divisor X →ₗ[ℝ] ℝ) (hd : ∀ A, d A = I.value (Fin.cons A (fun _ => H)))
    (m : ℕ) (hi : IntegralDiv D) (hle : d D ≤ m) :
    hZero D ≤ hZero (m • H) := by
  by_cases hz : hZero D = 0
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ complete D 1, t ≠ 0 := by
    by_contra! h
    have hb : Submodule.span k (complete D 1) = ⊥ := Submodule.span_eq_bot.mpr h
    apply hz
    change Module.finrank k (Submodule.span k (complete D 1)) = 0
    rw [hb]
    simp
  obtain ⟨A,hA,_⟩ := principalExists t ht'
  have hdA : d (D+A) ≤ m := by
    rw [map_add]
    exact (add_le_of_nonpos_right (principal_le hx hp hr I he d hd hA)).trans hle
  have hI : IntegralDiv (D+A) := by
    intro R
    obtain ⟨z,hz⟩ := hi R
    exact ⟨z + ord R t,by rw [Finsupp.add_apply,hz,hA.2,Int.cast_add]⟩
  have hn : 0 ≤ D+A := by
    intro R
    have hv := (unroundedSectionTest D ⊤ 1 t ht').mp ht R trivial
    simpa [hA.2,add_comm] using hv
  obtain ⟨Z,hZ,_,v,hv⟩ := GrowthBound.enlargement hx hp hr I he d hd m hI hn hdA
  obtain ⟨n,s,hs,_⟩ := he
  have hf := GrowthBound.finite_all hx hp hs (m • H)
  have hw := div_ne_zero hv.1 ht'
  let T := Units.mulLeftLinearEquiv k X.F (Units.mk0 _ hw)
  have hw' : v/t ∈ complete (m • H - D) 1 := by
    apply (unroundedSectionTest _ _ _ _ hw).mpr
    intro R _
    have h2 := hZ R
    have h3 := hv.2 R
    rw [Finsupp.add_apply,hA.2] at h2
    rw [Finsupp.sub_apply] at h3
    rw [Finsupp.sub_apply,Nat.cast_one,one_mul]
    unfold ord at *
    rw [Scheme.ord_div _ hv.1 ht',Int.cast_sub]
    linarith only [h2,h3]
  have hsub : (Submodule.span k (complete D 1)).map T.toLinearMap ≤
      Submodule.span k (complete (m • H) 1) := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    intro x hxs
    change v/t*x ∈ Submodule.span k (complete (m • H) 1)
    apply Submodule.subset_span
    simpa only [sub_add_cancel] using GrowthBound.multiply hw' hxs
  have h := Submodule.finrank_mono hsub
  rw [T.finrank_map_eq] at h
  exact h

theorem orthogonal (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x))
    (I : IntersectionForm X 2) (H D K : Divisor X)
    (ha : AbsAmple H) (hh : Cartier H) (hc : Cartier D) (hk : IsCanonical K)
    (ho : I.pair H H D = 0) :
    ∃ N : ℕ, ∀ m : ℕ, hZero (m • D) ≤ hZero (0 : Divisor X) ∧ hZero (K - m • D) ≤ N := by
  obtain ⟨U,π,hu,_,ha⟩ := ha
  obtain ⟨a,_,ha⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hh⟩) ha
  obtain ⟨b,_,hb,n,s,hs,hg,hchart⟩ := BB.veryAmplePower hx hp (BB.affinePower hu ha)
  let J := (b*a) • H
  have he : CanEmbed (complete J 1) J := by
    rw [show J = b • a • H from mul_smul b a H]
    refine ⟨n,s,⟨hb,hs,hg,hchart⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hs i).2
  obtain ⟨d,_,hd⟩ := Cost.monotone_degree hx hp hr I J he
  have hzero : d D = 0 := by
    have hfun : (Fin.cons D (fun _ : Fin 1 => J) : Fin 2 → Divisor X) =
        Fin.cons D (Fin.cons J (fun _ => H)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rw [show j = 0 from Subsingleton.elim _ _]
      rfl
    rw [hd,hfun]
    change I.pair H D J = 0
    rw [I.pair_comm]
    have hR := Dilution.realCartierOnRegular hx hr
    have hz : I.pair H 0 D = 0 := by
      have h := I.pair_linear (hR H) (hR 0) (hR 0) (hR D) 1
      simpa using h.symm
    simpa only [zero_add,Nat.cast_smul_eq_nsmul,hz,ho,mul_zero,add_zero,J] using
      I.pair_linear (hR H) (hR 0) (hR H) (hR D) ((b*a : ℕ) : ℝ)
  obtain ⟨l,hl⟩ := exists_nat_gt (d K)
  refine ⟨hZero (l • J),fun m => ?_⟩
  have hI : IntegralDiv (m • D) := by
    intro R
    obtain ⟨z,hz⟩ := Cost.integral_cartier hc R
    exact ⟨m*z,by simp [nsmul_eq_mul,hz]⟩
  have hK : IntegralDiv (K - m • D) := by
    obtain ⟨_,_,_,_,h⟩ := hk
    intro R
    obtain ⟨z,hz,_⟩ := h R
    obtain ⟨w,hw⟩ := hI R
    exact ⟨z-w,by rw [Finsupp.sub_apply,hz,hw,Int.cast_sub]⟩
  constructor
  · simpa only [zero_smul] using section_bound hx hp hr I he d hd 0 hI (by simp [hzero])
  · exact section_bound hx hp hr I he d hd l hK (by simpa [hzero] using hl.le)

end BCHM.Foundations.Surface
