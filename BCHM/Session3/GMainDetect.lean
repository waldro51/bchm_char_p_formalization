module
public import BCHM.Types.Graphs
public import BCHM.Session1.ChartClearing
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A Cartier operator sharp for a canonical divisor at every prime
detects its coefficients. On a normal affine open, use multiplication by
regular functions to compare the two local section lattices. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
variable {k : Type u} [Field k] {X : Variety k} {p : ℕ}
    {K D : Divisor X} {T : X.F →+ X.F}

structure ExactTrace (p : ℕ) (K : Divisor X) (T : X.F →+ X.F) : Prop where
  power : ∀ (a z : X.F), T (a^p*z) = a*T z
  bound : ∀ (P : Prime X) (z : X.F), T z ≠ 0 →
    (ord P z : ℝ) ≤ ((p:ℝ)-1)*(1+K P) + (p:ℝ)*ord P (T z)
  sharp : ∀ (P : Prime X) (m : ℤ), ∃ z : X.F, T z ≠ 0 ∧ ord P (T z) = m ∧
    ((p:ℝ)-1)*(1+K P) + (p:ℝ)*m ≤ (ord P z : ℝ)

theorem ExactTrace.shift (h : ExactTrace p K T) (a : X.F) (ha : a ≠ 0)
    {L : Divisor X} (hL : ∀ P, L P = K P + ord P a) {S : X.F →+ X.F}
    (hs : ∀ z, a * S z = T (a*z)) : ExactTrace p L S := by
  refine ⟨fun x z => ?_,fun P z hn => ?_,fun P m => ?_⟩
  · apply mul_left_cancel₀ ha
    rw [hs,mul_left_comm a, h.power,← hs,mul_left_comm]
  · have he : T (a*z) ≠ 0 := (hs z).symm ▸ mul_ne_zero ha hn
    have hz : z ≠ 0 := by rintro rfl;exact hn (map_zero _)
    have ht := h.bound P (a*z) he
    unfold ord at ht
    rw [← hs,Scheme.ord_mul ha hz,Scheme.ord_mul ha hn,Int.cast_add,Int.cast_add] at ht
    rw [hL]
    unfold ord
    linarith
  · obtain ⟨x,hx,he,hle⟩ := h.sharp P (m + ord P a)
    have hx' : x ≠ 0 := by rintro rfl; exact hx (map_zero _)
    let z := a⁻¹*x
    have hz : z ≠ 0 := mul_ne_zero (inv_ne_zero ha) hx'
    have hzx : a*z = x := mul_inv_cancel_left₀ ha x
    have htx : a * S z = T x := (hs z).trans (congrArg T hzx)
    have hS : S z ≠ 0 := fun e => hx (by rw [← htx,e,mul_zero])
    refine ⟨z,hS,?_,?_⟩
    · unfold ord at he
      rw [← htx,Scheme.ord_mul ha hS] at he
      unfold ord
      omega
    · unfold ord at hle
      rw [← hzx,Scheme.ord_mul ha hz,Int.cast_add,Int.cast_add] at hle
      rw [hL];unfold ord
      linarith

def Checks (D : Divisor X) (U : X.S.Opens) (z : X.F) : Prop :=
  z = 0 ∨ ∀ P : Prime X, P.val ∈ U → 0 ≤ (ord P z : ℝ) + D P

theorem checks_iff_section (D : Divisor X) (U : X.S.Opens) (z : X.F) :
    Checks D U z ↔ IsSection D U 1 z := by
  by_cases hz : z = 0
  · exact iff_of_true (.inl hz) (.inl hz)
  rw [Checks,or_iff_right hz,unroundedSectionTest _ _ _ _ hz]
  simp

def Stable (D : Divisor X) (U : X.S.Opens) (T : X.F →+ X.F) : Prop :=
  ∀ z, Checks D U z ↔ ∀ x, Checks 0 U x → Checks D U (T (x*z))

private theorem after_clearing (hp : 0 < p) (hn : IsNormal X.S) {U : X.S.Opens}
    (hu : IsAffineOpen U) (P : Prime X) (hP : P.val ∈ U)
    {z : X.F} (hz : z ≠ 0) (he : 0 ≤ (ord P z : ℝ) + D P) :
    ∃ a : X.F, a ≠ 0 ∧ ord P a = 0 ∧ Checks D U (a^p*z) := by
  obtain ⟨L,hL,_⟩ := principalExists z hz
  let E := (L+D).erase P
  have he' : E P = (ord P 1 : ℝ) := by simp [E,ord]
  obtain ⟨V,hv,_,hw⟩ := Session1.eqn_at_prime one_ne_zero he'
  obtain ⟨q,hq,hpq⟩ := hu.exists_basicOpen_le (V := V) ⟨P.val,hv⟩ hP
  obtain ⟨g,hg,hzero,hpos⟩ := Session1.basic_boundary hn q P.val hpq
  obtain ⟨r,hr⟩ := Session1.clear_poles (V := X.S.basicOpen q) (W := U)
    D 0 z (g^p) hz (pow_ne_zero _ hg) (by
      intro Q hQ
      by_cases h : Q = P
      · exact h.symm ▸ he
      have hh := hw Q (hq hQ)
      simp only [E,Finsupp.erase_ne h,Finsupp.add_apply,hL.2,ord,Scheme.ord_one,
        Pi.zero_apply, Int.cast_zero] at hh
      exact le_of_eq (by simpa [ord] using hh.symm)) (by
      intro Q hQ
      simp [ord,Scheme.ord_pow,show Scheme.ord g Q.val = 0 from hzero Q hQ])
      (by
        intro Q hQ hQ'
        have hh : 0 < Scheme.ord g Q.val := hpos Q hQ hQ'
        simp only [ord,Scheme.ord_pow,Finsupp.zero_apply,add_zero,Int.cast_mul,Int.cast_natCast]
        positivity)
  refine ⟨g^r,pow_ne_zero _ hg,?_,Or.inr fun Q hQ => ?_⟩
  · rw [ord,Scheme.ord_pow,show Scheme.ord g P.val = 0 from hzero P hpq,mul_zero]
  · simpa only [nsmul_zero,add_zero,mul_comm _ z,← pow_mul,Nat.mul_comm p r] using hr Q hQ

private theorem prescribed (hn : IsNormal X.S) (P : Prime X) (m : ℤ) :
    ∃ z : X.F, z ≠ 0 ∧ ord P z = m := by
  have := primeStalkDVR hn P
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  exact ⟨_,zpow_ne_zero m (Scheme.algebraMap_functionField_ne_zero hu.ne_zero),
    Scheme.ord_zpow_algebraMap_irreducible hu m⟩

private theorem sends (h : ExactTrace p K T) (hp : 1 < p)
    (hi : IntegralDiv D) {U : X.S.Opens} {z : X.F}
    (hz : Checks ((p:ℝ) • D - ((p:ℝ)-1) • K) U z) (x : X.F) (hx : Checks 0 U x) :
    Checks D U (T (x*z)) := by
  by_cases ht : T (x*z) = 0
  · exact Or.inl ht
  have hx' : x ≠ 0 := by rintro rfl; simp at ht
  have hz' : z ≠ 0 := by rintro rfl; simp at ht
  refine Or.inr fun P hP => ?_
  have hzP := (hz.resolve_left hz') P hP
  have hxP := (hx.resolve_left hx') P hP
  have hb := h.bound P _ ht
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] at hzP
  simp only [Finsupp.zero_apply,add_zero] at hxP
  rw [ord,Scheme.ord_mul hx' hz',Int.cast_add] at hb
  obtain ⟨d,hd⟩ := hi P
  rw [hd] at hzP ⊢
  by_contra! he
  have hl : ord P (T (x*z)) + d ≤ -1 := by
    have h' : ord P (T (x*z)) + d < 0 := by exact_mod_cast he
    omega
  have hl' : (ord P (T (x*z)) : ℝ) + d ≤ -1 := by exact_mod_cast hl
  unfold ord at *
  linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) p)]

theorem ExactTrace.coeff (h : ExactTrace p K T) (hp : 1 < p)
    (hn : IsNormal X.S) (hi : IntegralDiv D) (hk : IntegralDiv K)
    {U : X.S.Opens} (hu : IsAffineOpen U) (hU : Stable D U T)
    (P : Prime X) (hP : P.val ∈ U) : K P = D P := by
  obtain ⟨d,hd⟩ := hi P
  obtain ⟨b,hb⟩ := hk P
  have hp' : 1 ≤ (p:ℝ)-1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  apply le_antisymm
  · by_contra! he
    have hs : 1 ≤ K P - D P := by
      rw [hb,hd] at he ⊢
      have : d < b := by exact_mod_cast he
      exact_mod_cast (show 1 ≤ b-d by omega)
    obtain ⟨z,hz,hm,hord⟩ := h.sharp P (-d-1)
    have hz' : z ≠ 0 := by rintro rfl; exact hz (map_zero _)
    have htest : 0 ≤ (ord P z : ℝ) + D P := by
      have hl := one_le_mul_of_one_le_of_one_le hp' hs
      rw [Int.cast_sub,Int.cast_neg,Int.cast_one] at hord
      rw [hd] at hl ⊢
      linarith
    obtain ⟨a,ha,ho,hzA⟩ := after_clearing (Nat.zero_lt_of_lt hp) hn hu P hP hz' htest
    have ht := (hU _).mp hzA 1 (Or.inr fun Q hQ => by simp [ord])
    rw [one_mul,h.power] at ht
    have hh := (ht.resolve_left (mul_ne_zero ha hz)) P hP
    rw [ord,Scheme.ord_mul ha hz,show Scheme.ord a P.val = 0 from ho,
      zero_add,show Scheme.ord (T z) P.val = -d-1 from hm,hd,Int.cast_sub,
      Int.cast_one,Int.cast_neg] at hh
    linarith
  · by_contra! he
    have hs : 1 ≤ D P - K P := by
      rw [hb,hd] at he ⊢
      have : b < d := by exact_mod_cast he
      exact_mod_cast (show 1 ≤ d-b by omega)
    obtain ⟨z,hz,ho⟩ := prescribed hn P (-d-1)
    have htest : 0 ≤ (ord P z : ℝ) + ((p:ℝ) • D - ((p:ℝ)-1) • K) P := by
      have hl := one_le_mul_of_one_le_of_one_le hp' hs
      rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
        ho,Int.cast_sub,Int.cast_one,Int.cast_neg]
      rw [hd] at hl ⊢
      linarith
    obtain ⟨a,ha,hoa,hzA⟩ := after_clearing (Nat.zero_lt_of_lt hp) hn hu P hP hz htest
    have ht := (hU _).mpr (sends h hp hi hzA)
    have hh := (ht.resolve_left (mul_ne_zero (pow_ne_zero _ ha) hz)) P hP
    rw [ord,Scheme.ord_mul (pow_ne_zero _ ha) hz,Scheme.ord_pow,show Scheme.ord a P.val = 0 from hoa,
      mul_zero,zero_add,show Scheme.ord z P.val = -d-1 from ho,hd,Int.cast_sub,
      Int.cast_one,Int.cast_neg] at hh
    linarith

end BCHM.Graphs.Canonical
end
