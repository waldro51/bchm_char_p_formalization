module

public import BCHM.Session2.ResolutionPencilModel
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Primitive coordinates on the torus of the normalized pencil. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


def ray (J : PencilWeights C) : Ray := (J.a,J.b)

theorem first (J : PencilWeights C) : J.a * J.g = J.l :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

theorem second (J : PencilWeights C) : J.b * J.g = J.m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left ..)

theorem gcdPos (J : PencilWeights C) : J.g ≠ 0 :=
  (Nat.gcd_pos_of_pos_left J.l J.pos.1).ne'

theorem aPos (J : PencilWeights C) : 0 < J.a :=
  Nat.pos_of_ne_zero fun h => J.pos.2.ne' (by rw [← first J,h,zero_mul])

theorem bPos (J : PencilWeights C) : 0 < J.b :=
  Nat.pos_of_ne_zero fun h => J.pos.1.ne' (by rw [← second J,h,zero_mul])

theorem neighbour (J : PencilWeights C) : ∃ p, det (ray J) p = 1 := by
  have hcop : J.a.Coprime J.b :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left J.l J.pos.1)).symm
  let c := -Nat.gcdB J.a J.b
  let d := Nat.gcdA J.a J.b
  let n : ℤ := max 0 (max (-c) (-d))
  have hn : 0 ≤ n := le_max_left _ _
  have hc : 0 ≤ c+n*J.a := by
    have hp : (1:ℤ) ≤ J.a := by exact_mod_cast aPos J
    have hle : -c ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith
  have hd : 0 ≤ d+n*J.b := by
    have hp : (1:ℤ) ≤ J.b := by exact_mod_cast bPos J
    have hle : -d ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  refine ⟨((c+n*J.a).toNat,(d+n*J.b).toNat),?_⟩
  have h := Nat.gcd_eq_gcd_ab J.a J.b
  rw [hcop.gcd_eq_one,Nat.cast_one] at h
  simp only [det,ray,Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd]
  unfold c d
  linear_combination -h

section Chart
variable {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [IsDomain S] [IsIntegrallyClosed S] {f : R →+* S} [IsLocalHom f] {s t : R}

theorem both (h : FanBlowup.Initial f (Ideal.span {s,t}))
    (hs : f s ≠ 0) (ht : f t ≠ 0)
    (hp : letI := (ResidueField.map f).toAlgebra
          Algebra.trdeg (ResidueField R) (ResidueField S) ≠ 0) :
    f s ∣ f t ∧ f t ∣ f s := by
  let := (ResidueField.map f).toAlgebra
  rcases h.compare with ⟨v,hv⟩|⟨v,hv⟩
  · have hu := (residue_ne_zero_iff_isUnit _).mp (h.transcendental hs hv hp).ne_zero
    exact ⟨⟨v,hv⟩,by rw [hv];exact hu.mul_right_dvd.mpr dvd_rfl⟩
  rw [Set.pair_comm] at h
  have hu := (residue_ne_zero_iff_isUnit _).mp (h.transcendental ht hv hp).ne_zero
  exact ⟨by rw [hv];exact hu.mul_right_dvd.mpr dvd_rfl,⟨v,hv⟩⟩

omit [IsLocalRing R] [IsLocalHom f] in
theorem coordinates (h : FanBlowup.Initial f (Ideal.span {s^J.m,t^J.l}))
    {p : Ray} (hp : det (ray J) p = 1)
    (hs : f s ≠ 0) (ht : f t ≠ 0) (hm : f s ∈ maximalIdeal S)
    (hd : f s^J.m ∣ f t^J.l ∧ f t^J.l ∣ f s^J.m) :
    ∃ u v, f s^p.2 = f t^p.1*u ∧ f t^J.a = f s^J.b*v ∧ u ∈ maximalIdeal _ ∧ IsUnit v ∧
      f s = u^J.a*v^p.1 ∧ f t = u^J.b*v^p.2 ∧ Coordinates f u v := by
  have hd' : f s^J.b ∣ f t^J.a ∧ f t^J.a ∣ f s^J.b := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (gcdPos J),
      ← IsIntegrallyClosed.pow_dvd_pow_iff (a := f t^J.a) (gcdPos J),
      ← pow_mul,← pow_mul,first J,second J]
    exact hd
  obtain ⟨v,hv⟩ := hd'.1
  have hv' : IsUnit v := by
    obtain ⟨w,hw⟩ := hd'.2
    rw [hv,mul_assoc] at hw
    have hvw : v*w = 1 := mul_left_cancel₀ (pow_ne_zero _ hs) (hw.symm.trans (mul_one _).symm)
    exact isUnit_of_mul_isUnit_left (hvw.symm ▸ isUnit_one : IsUnit (v*w))
  have hu : f t^p.1 ∣ f s^p.2 := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff (aPos J).ne',← pow_mul,← pow_mul]
    have he : J.b*p.1 + 1 = p.2*J.a := by
      rw [Nat.mul_comm p.2]
      exact_mod_cast ((sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)).symm
    rw [Nat.mul_comm p.1,← he,pow_mul,pow_succ,pow_mul]
    exact (pow_dvd_pow_of_dvd hd'.2 _).trans (dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨hs',ht'⟩ := interpolate (ray J) p hp hs ht hu hv
  refine ⟨u,v,hu,hv,fun e => hm (hs'.symm ▸ ((e.pow _).mul (hv'.pow _))),hv',hs',ht',?_⟩
  refine h.coordinates _ _ ?_
  intro A _ _ g hg _ hvA
  have hg' (x) : A.subtype (g x) = f x := DFunLike.congr_fun hg x
  have hsA : g s ≠ 0 := by
    intro e
    exact hs (by rw [← hg',e,map_zero])
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow,map_pow]
  refine ⟨_,pow_ne_zero J.m hsA,Ideal.span_pair_eq_span_left_iff_dvd.mpr ⟨(⟨v,hvA⟩ : A)^J.g,?_⟩⟩
  apply A.subtype_injective
  rw [map_mul,map_pow,map_pow,map_pow,hg',hg',← first J,← second J,pow_mul,pow_mul,hv,mul_pow]
  rfl
end Chart

end BCHM.Comparison.PencilBlowup
end
end

