module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! Integral coordinates in a localization of a regular ring. The
ring need not be a domain. Check a common denominator in all local
rings where ordinary integral closedness applies. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality

open scoped nonZeroDivisors
variable {R S : Type u} [CommRing R] [CommRing S]

theorem regular_reduced (R : Type u) [CommRing R] [IsRegularRing R] : IsReduced R := by
  apply isReduced_ofLocalizationMaximal
  intro P hP
  have := IsRegularLocalRing.isDomain (Localization.AtPrime P)
  infer_instance

theorem regular_localization [IsRegularRing R] (M : Submonoid R)
    [Algebra R S] [IsLocalization M S] (hm : M ≤ R⁰)
    {z : S} (hz : IsIntegral R z) : z ∈ (algebraMap R S).range := by
  let i := algebraMap R S
  let I : Ideal R := {
    carrier := {x : R | z * i x ∈ i.range}
    zero_mem' := by change z * i 0 ∈ i.range; rw [map_zero,mul_zero]; exact i.range.zero_mem
    add_mem' := by
      intro a b ha hb
      change z*i (a+b) ∈ i.range
      rw [map_add,mul_add]
      exact i.range.add_mem ha hb
    smul_mem' := by
      intro a b hb
      change z*i (a*b) ∈ i.range
      rw [map_mul,mul_left_comm]
      exact i.range.mul_mem (RingHom.mem_range_self _ _) hb }
  suffices hh : I = ⊤ by
    have he : z * i 1 ∈ i.range := (Ideal.eq_top_iff_one I).mp hh
    simpa [i] using he
  by_contra h
  obtain ⟨P,hP,hI⟩ := Ideal.exists_le_maximal I h
  let A := Localization.AtPrime P
  have : IsDomain A := IsRegularLocalRing.isDomain A
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isRegularLocalRing A
  let L := FractionRing A
  let g := algebraMap R A
  let q := algebraMap A L
  have hu (x : M) : IsUnit ((q.comp g) x.val) := by
    apply isUnit_iff_ne_zero.mpr
    apply (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr
    exact nonZeroDivisors.ne_zero ((IsLocalization.map_nonZeroDivisors_le P.primeCompl A)
      ⟨x.val,hm x.property,rfl⟩)
  let f : S →+* L := IsLocalization.lift hu
  have hfg (x : R) : f (i x) = q (g x) := IsLocalization.lift_eq hu x
  have hi : IsIntegral A (f z) :=
    IsIntegral.map_of_comp_eq g f (RingHom.ext fun a => (hfg a).symm) hz
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M z
  obtain ⟨⟨x,y⟩,hxy⟩ := IsLocalization.surj P.primeCompl t
  change z * i b.val = i a at hab
  change t * g y.val = g x at hxy
  have he : g (a*y.val) = g (x*b.val) := by
    apply IsFractionRing.injective A L
    have hab' := congrArg f hab
    change q _ = q _
    rw [map_mul,hfg,hfg] at hab'
    rw [map_mul,map_mul,map_mul,map_mul,← hab',← ht,← hxy,map_mul,mul_right_comm]
  obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl A).mp he
  apply (P.primeCompl.mul_mem c.property y.property)
  apply hI
  change z * i (c.val*y.val) ∈ i.range
  refine ⟨c.val*x,?_⟩
  apply (IsLocalization.map_units S b).mul_right_cancel
  change i _ * i b.val = z * i _ * i b.val
  rw [← map_mul,mul_assoc,← hc,mul_left_comm c.val a, map_mul i a,← hab]
  ring

end BCHM.Session1.Duality
end
