module
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The complementary-monomial formula extends to the fraction field
and detects membership in the original polynomial ring. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {S H : Type u} [CommRing S] [IsDomain S] [Field H] [Algebra S H] [IsFractionRing S H]

theorem clearFrobenius (S : Type u) [CommRing S] [IsDomain S] [Algebra S H]
    [IsFractionRing S H] (p : ℕ) (hp : 0 < p) (z : H) :
    ∃ a d : S, d ≠ 0 ∧ algebraMap S H a = (algebraMap S H d)^p * z := by
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective S z
  have hy' := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hy'' := (map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hy'
  refine ⟨y^(p-1)*x,y,hy',?_⟩
  rw [map_mul,map_pow,← pow_sub_one_mul hp.ne' _]
  rw [mul_assoc,mul_div_cancel₀ _ hy'']

theorem extendTrace (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    (p : ℕ) (hp : 0 < p) (T : S →+ S) (ht : ∀ x y, T (x^p*y) = x*T y)
    {ι : Type*} [Fintype ι] (c d : ι → S) (he : ∀ t, t = ∑ i, T (t * d i)^p * c i) :
    ∃ U : H →+ H, (∀ x y, U (x^p*y) = x*U y) ∧ (∃ z, U z ≠ 0) ∧
      ∀ t, t ∈ Set.range (algebraMap S H) ↔
        ∀ s : S, U (t * algebraMap S H s) ∈ Set.range (algebraMap S H) := by
  let j := algebraMap S H
  have hj : Function.Injective j := IsFractionRing.injective S H
  choose a b hb h using clearFrobenius S p hp (H := H)
  change ∀ t, j (a t) = (j (b t))^p * t at h
  let u (t : H) := j (T (a t)) / j (b t)
  have spec (t : H) (x y : S) (hy : y ≠ 0) (hx : j x = (j y)^p * t) :
      u t = j (T x) / j y := by
    have hxy : (b t)^p*x = y^p*a t := hj (by
      rw [map_mul,map_pow,hx,map_mul,map_pow,h t]; ring)
    have heq := congrArg T hxy
    rw [ht,ht] at heq
    unfold u
    rw [div_eq_div_iff ((map_ne_zero_iff _ hj).mpr (hb t)) ((map_ne_zero_iff _ hj).mpr hy),
      ← map_mul,← map_mul,mul_comm,mul_comm (T x),← heq]
  have uS (s : S) : u (j s) = j (T s) := by
    rw [spec _ s 1 one_ne_zero (by simp),map_one,div_one]
  have smul (s : S) (z : H) : u ((j s)^p*z) = j s * u z := by
    rw [spec _ (s^p*a z) (b z) (hb z) (by rw [map_mul,map_pow,h]; ring),
        ht,map_mul,mul_div_assoc]
  let U : H →+ H := {
    toFun := u
    map_zero' := by simpa using uS 0
    map_add' := by
      intro x y
      rw [spec _ ((b y)^p*a x+(b x)^p*a y) (b x*b y)
        (mul_ne_zero (hb x) (hb y)) (by simp only [map_add,map_mul,map_pow,h,mul_pow]; ring)]
      rw [map_add,ht,ht,map_add,map_mul,map_mul,map_mul]
      unfold u
      rw [div_add_div _ _ ((map_ne_zero_iff _ hj).mpr (hb x)) ((map_ne_zero_iff _ hj).mpr (hb y))]
      ring }
  have hU (x y : H) : U (x^p*y) = x*U y := by
    obtain ⟨s,t,ht,rfl⟩ := IsFractionRing.div_surjective S x
    have ht' : j t ≠ 0 := (map_ne_zero_iff _ hj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ht)
    change u ((j s/j t)^p*y) = (j s/j t)*u y
    apply mul_left_cancel₀ ht'
    rw [← smul,← mul_assoc,← mul_pow,mul_div_cancel₀ _ ht',smul,← mul_assoc,
      mul_div_cancel₀ _ ht']
  have hex (z : H) : z = ∑ i, (U (z*j (d i)))^p * j (c i) := by
    apply mul_left_cancel₀ (pow_ne_zero p ((map_ne_zero_iff _ hj).mpr (hb z)))
    rw [← h z]
    have hs := congrArg j (he (a z))
    simp only [map_sum,map_mul,map_pow] at hs
    rw [hs,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hU' (s : S) : U (j s) = j (T s) := uS s
    rw [← hU',map_mul,h,mul_assoc,hU,mul_pow,mul_assoc]
  have hn : ∃ z, U z ≠ 0 := by
    by_contra! h₀
    have hs := hex 1
    simp [h₀,zero_pow hp.ne'] at hs
  refine ⟨U,hU,hn,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨s,rfl⟩ r
    refine ⟨T (s*r),?_⟩
    rw [← map_mul]
    exact (uS _).symm
  intro hs
  choose v hv using hs
  refine ⟨∑ i, (v (d i))^p * c i,?_⟩
  rw [map_sum,hex t]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,hv]

end BCHM.Adjunction.Duality
end
