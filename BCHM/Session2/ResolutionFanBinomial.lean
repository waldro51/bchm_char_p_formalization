module

public import BCHM.Session2.ResolutionFanSurface
import BCHM.Divisors
import BCHM.Session3.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The closure of a branch of the binomial s^b = t^a meets the
exceptional fibre at a point where any regular ratio of the two powers
is a unit. This supplies all the rays without invoking connectedness. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}


variable {C : Crossing D} {s t : X.S.presheaf.stalk C.x}

theorem sp_comm {x y : X.S} (h : x ⤳ y) (z : X.S.presheaf.stalk y) :
    algebraMap _ X.S.functionField ((X.S.presheaf.stalkSpecializes h).hom z) =
      algebraMap _ X.S.functionField z :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes x) h)) z

theorem branch (C : Crossing D) {w : X.S.presheaf.stalk C.x} (hw : w ∈ maximalIdeal _) :
    ∃ (Q : Prime X) (h : Q.val ⤳ C.x),
      (X.S.presheaf.stalkSpecializes h).hom w ∈ maximalIdeal _ := by
  by_cases h : w = 0
  · have hcut : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
    exact ⟨D.S,specializes_iff_mem_closure.mpr hcut.1,by rw [h,map_zero];exact Ideal.zero_mem _⟩
  by_contra hn
  have h0 := Scheme.algebraMap_functionField_ne_zero h
  obtain ⟨U,hU,_,he⟩ := equation_of_generization (0 : Divisor X) C.x h0 (by
    intro Q hq
    have hu : IsUnit ((X.S.presheaf.stalkSpecializes hq).hom w) := by_contra fun h => hn ⟨Q,hq,h⟩
    rw [← sp_comm (X := X) hq,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit hu]
    simp)
  obtain ⟨u,hu,hu'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero D.dlt.1.2.1.1 hU _ h0
    (fun Q hQ => by simpa using (he Q hQ).symm)
  exact hw (IsFractionRing.injective _ X.S.functionField hu' ▸ hu)

theorem sp_other {Q P : Prime X} {x : X.S} (hx : IsNormal X.S) (hq : Q.val ⤳ x) (hp : P ≠ Q)
    {w : X.S.presheaf.stalk x} (hw : LocalEquation P.divisor x (algebraMap _ X.S.functionField w)) :
    IsUnit ((X.S.presheaf.stalkSpecializes hq).hom w) := by
  have := primeDVR hx Q
  obtain ⟨U,hU,h0,h⟩ := hw
  have h' := h Q (hq.mem_open U.isOpen hU)
  rw [← sp_comm (X := X) hq] at h' h0
  by_contra hn
  have hm := (Scheme.mem_maximalIdeal_iff_one_le_ord
    (fun he => h0 (by rw [he,map_zero]))).mp hn
  have he : ord Q (algebraMap _ X.S.functionField
      ((X.S.presheaf.stalkSpecializes hq).hom w)) = 0 := by
    simpa [Prime.divisor,hp] using h'.symm
  unfold ord at he
  rw [he] at hm
  exact not_le.mpr zero_lt_one hm

theorem centre_sp {x : X.S} {y : Y.S} {P : Prime Y} {Q : Prime X}
    (e : a.f y = x) (he : a.f P.val = Q.val) (hp : P.val ⤳ y) (hq : Q.val ⤳ x)
    (z : X.S.presheaf.stalk x) :
    (Y.S.presheaf.stalkSpecializes hp).hom (centreMap a e z) =
      centreMap a he ((X.S.presheaf.stalkSpecializes hq).hom z) := by
  apply IsFractionRing.injective _ Y.S.functionField
  rw [sp_comm (X := Y),centreMap.comm,centreMap.comm,sp_comm (X := X)]

theorem branch_unit {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) {x y z : R} (hx : IsUnit (f x) ∨ IsUnit (f y))
    (hd : f (x-y) ∈ maximalIdeal _) (he : x = y*z) : IsUnit z := by
  rw [map_sub] at hd
  by_contra hn
  have hz : z-1 ∈ maximalIdeal R := by
    intro hu
    have hv := IsUnit.map f hu
    have hy : IsUnit (f y) := hx.elim
      (fun h => isUnit_of_mul_isUnit_left (show IsUnit (f y * f z) by rwa [← map_mul,← he])) id
    exact hd (by rw [he,← map_sub,show y*z-y = y*(z-1) by ring,map_mul];exact hy.mul hv)
  have h1 := (maximalIdeal R).sub_mem (show z ∈ maximalIdeal R from hn) hz
  rw [sub_sub_cancel] at h1
  exact h1 isUnit_one

theorem Pair.meeting (h : Pair C s t) (a : Modification Y X)
    {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ∃ (y : Y.S) (e : a.f y = C.x), ∀ z,
      (centreMap a e s^b = centreMap a e t^d*z ∨ centreMap a e t^d = centreMap a e s^b*z) →
        IsUnit z := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨Q,hq,hb'⟩ := branch C (w := s^b-t^d) (by
    apply Ideal.sub_mem
    · exact Ideal.pow_mem_of_mem _ h.axes.1 b hb
    exact Ideal.pow_mem_of_mem _ h.axes.2.1 d hd)
  obtain ⟨P,hP⟩ := (a.primeOver hx Q).exists
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hh : Q.locus ⊆ a.f '' P.locus :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,hP⟩)
      (a.f.isClosedMap _ isClosed_closure)
  obtain ⟨y,hy,e⟩ := hh (specializes_iff_mem_closure.mp hq)
  let hp : P.val ⤳ y := specializes_iff_mem_closure.mpr hy
  let f := (Y.S.presheaf.stalkSpecializes hp).hom
  let x := centreMap a e s^b
  let w := centreMap a e t^d
  have hm : f (x-w) ∈ maximalIdeal _ := by
    unfold f x w
    rw [← map_pow,← map_pow,← map_sub,centre_sp e hP hp hq]
    exact fun hu => hb' ((isUnit_map_iff (centreMap a hP) _).mp hu)
  have hu : IsUnit (f x) ∨ IsUnit (f w) := by
    unfold f x w
    rw [map_pow,map_pow,centre_sp e hP hp hq,centre_sp e hP hp hq]
    by_cases he : D.S = Q
    · have hA : D.A ≠ Q := fun ha => D.distinct (he.trans ha.symm)
      exact Or.inr (((sp_other hx hq hA h.second).map _).pow _)
    exact Or.inl (((sp_other hx hq he h.first).map _).pow _)
  refine ⟨y,e,fun z hz => ?_⟩
  rcases hz with hz|hz
  · exact branch_unit f hu hm hz
  exact branch_unit f hu.symm (by rw [← neg_sub,map_neg];exact (maximalIdeal (Y.S.presheaf.stalk P.val)).neg_mem hm) hz

end BCHM.Comparison.FanBlowup
end
end

