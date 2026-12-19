module
public import BCHM.Session3.GMainDetect
public import BCHM.Session2.FoundationsDuality
public import BCHM.Session3.GStepsTopClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trace lattice in a finite projection is stable under a Cartier
operator when the two pairings commute. Its divisor agrees with the
canonical divisor after translation by the normalizing rational function. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open BCHM.Foundations BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}
    {K M : Divisor X} {p s : ℕ} {W : Rational.Atlas X (s+2)}
    {t : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (t i) (W.U i))
    (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = (s+1 : ℕ))
    {φ : X.F →ₗ[LaurentField k t] LaurentField k t} (hφ : φ 1 ≠ 0)

private theorem regular_mul {U : X.S.Opens} {x y : X.F}
    (hx : IsSection 0 U 1 x) (hy : IsSection 0 U 1 y) : IsSection 0 U 1 (x*y) := by
  simpa only [add_zero] using Rational.section_mul _ _ hx hy

private theorem regular_pow {U : X.S.Opens} {x : X.F}
    (hx : IsSection 0 U 1 x) (n : ℕ) : IsSection 0 U 1 (x^n) := by
  induction n with
  | zero => right;simp [ord]
  | succ n ih => rw [pow_succ];exact regular_mul ih hx

def Bounds (W : Rational.Atlas X (s+2)) (t : Fin (s+2) → X.F)
    (φ : X.F →ₗ[LaurentField k t] LaurentField k t) (D : Divisor X) : Prop :=
  ∀ i (P : Prime X), P.val ∈ W.U i →
    ∃ m : ℤ, D P = -(m : ℝ) ∧ Minimum (Admissible W t φ i) P m

include ht hn hp hd hφ in
theorem chart_iff (h : Bounds W t φ K) (i : Fin (s+2)) (z : X.F) :
    Checks K (W.U i) z ↔ Admissible W t φ i z := by
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (Or.inl rfl) (fun x _ => by simp)
  rw [Checks,or_iff_right hz]
  constructor
  · intro hc
    refine (admissible_chart ht hn hp hd hφ i).detect _ hz fun P hP => ?_
    obtain ⟨m,he,⟨w,hw,hw',hm⟩,_⟩ := h i P hP
    refine ⟨w,hw,hw',?_⟩
    have := hc P hP
    rw [he] at this
    rw [hm]
    exact_mod_cast (show (m:ℝ) ≤ ord P z by linarith)
  · intro hc P hP
    obtain ⟨m,he,_,hm⟩ := h i P hP
    rw [he]
    have hle : (m:ℝ) ≤ ord P z := by exact_mod_cast hm _ hc hz
    linarith

def Detects (k : Type u) [Field k] {E : Type u} [Field E] [Algebra k E]
    {s : ℕ} (t : Fin (s+2) → E) (A : LaurentField k t →+ LaurentField k t)
    (d : LaurentField k t) : Prop :=
  ∀ i (z : LaurentField k t), z.val / Laurent t (twist i) ∈ polynomial k t i ↔
    ∀ u : LaurentField k t, u.val ∈ polynomial k t i →
      (A (d*u*z)).val / (d.val * Laurent t (twist i)) ∈ polynomial k t i

include ht hn hp hd hφ in
theorem stable_of_pairing (h : Bounds W t φ K) {T : X.F →+ X.F}
    {A : LaurentField k t →+ LaurentField k t} {d : LaurentField k t}
    (hA : Detects k t A d)
    (he : ∀ w z : X.F, φ (w*T z) = d⁻¹ * A (d * φ (w^p*z)))
    (i : Fin (s+2)) : Stable K (W.U i) T := by
  have := W.live i
  have change_div (v : LaurentField k t) :
      (d⁻¹*v).val / Laurent t (twist i) = v.val / (d.val * Laurent t (twist i)) := by
    change d.val⁻¹*v.val / _ = _
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  intro z
  constructor
  · intro hz y hy
    have h' := (chart_iff ht hn hp hd hφ h i z).mp hz
    refine (chart_iff ht hn hp hd hφ h i _).mpr fun x hx => ?_
    rw [mul_comm,he,change_div]
    have hm := (hA i _).mp
      (h' _ (regular_mul (regular_pow hx p) ((checks_iff_section _ _ _).mp hy))) 1
      (show (1 : LaurentField k t).val ∈ polynomial k t i from one_mem _)
    rwa [mul_one,mul_comm z (x^p*y),mul_assoc (x^p)] at hm
  · intro hS
    refine (chart_iff ht hn hp hd hφ h i _).mpr fun x hx => (hA i _).mpr fun u hu => ?_
    obtain ⟨e,_,hreg⟩ := chart_finite W ht hn hp i
    have hu' : IsSection 0 (W.U i) 1 u.val :=
      (regular_iff_integer hn _).mpr ⟨e ⟨_,hu⟩,hreg _⟩
    have hm := (chart_iff ht hn hp hd hφ h i _).mp
      (hS _ ((checks_iff_section _ _ _).mpr (regular_mul hu' hx))) 1
        (Or.inr fun P _ => by simp [ord])
    rw [mul_comm,he,one_pow,one_mul,change_div,mul_assoc u.val,mul_comm x,
      show u.val * (z*x) = u • (z*x) from rfl,map_smul,smul_eq_mul,← mul_assoc] at hm
    exact hm

include ht hn hp hd in
theorem duality_of_pairing (hchar : p.Prime) (hi : IntegralDiv K)
    {T : X.F →+ X.F} (hf : ExactTrace p K T)
    {A : LaurentField k t →+ LaurentField k t} {d : LaurentField k t}
    (hA : Detects k t A d) (hd' : d ≠ 0)
    (ψ : X.F →ₗ[LaurentField k t] LaurentField k t) (hψ : ψ ≠ 0)
    (he : ∀ z : X.F, ψ (T z) = A (ψ z)) :
    DualityTest (s+1) K := by
  obtain ⟨r,hr⟩ : ∃ r, ψ r ≠ 0 := by
    by_contra! h
    exact hψ (LinearMap.ext h)
  have hr' : r ≠ 0 := by rintro rfl;exact hr (map_zero _)
  let S : X.F →+ X.F :=
    { toFun := fun z => r⁻¹ * T (r*z)
      map_zero' := by simp
      map_add' := fun z w => by simp only [mul_add,map_add] }
  have hS (z : X.F) : r * S z = T (r*z) := mul_inv_cancel_left₀ hr' _
  let φ : X.F →ₗ[LaurentField k t] LaurentField k t := d⁻¹ •
    (ψ.comp (LinearMap.mul (LaurentField k t) X.F r))
  have hφ (x) : φ x = d⁻¹ * ψ (r*x) := rfl
  have hφ' : φ 1 ≠ 0 := by rw [hφ,mul_one];exact mul_ne_zero (inv_ne_zero hd') hr
  have hpair (w z : X.F) : φ (w*S z) = d⁻¹ * A (d * φ (w^p*z)) := by
    rw [hφ,hφ,mul_inv_cancel_left₀ hd',mul_left_comm r w,hS,mul_left_comm r (w^p),
      ← hf.power,he]
  obtain ⟨D,hiD,hD⟩ := simultaneous_minima ht hn hp hd hφ'
  obtain ⟨L,hL,_⟩ := principalExists r hr'
  have hshift := hf.shift r hr' (L := K+L)
    (fun P => by rw [Finsupp.add_apply,hL.2]) hS
  have hsum : IntegralDiv (K+L) := by
    intro P
    obtain ⟨m,hm⟩ := hi P
    exact ⟨m+ord P r,by rw [Finsupp.add_apply,hL.2,hm,Int.cast_add]⟩
  have heq : K+L = D := by
    ext P
    obtain ⟨i,hi⟩ := W.cover P.val
    exact hshift.coeff hchar.one_lt hn hiD hsum (W.aff i)
      (stable_of_pairing ht hn hp hd hφ' hD hA hpair i) P hi
  have htest := test hn hp s hd D hiD fun _ hc =>
    canonical_dimension ht hn hp hd hφ' hD hc
  refine ⟨hi,fun B hb V hv heV => ?_⟩
  rw [htest.2 B hb V hv heV]
  have hiff (z : X.F) (hz : z ≠ 0) :
      IsSection (D-B) ⊤ 1 z ↔ IsSection (K-B) ⊤ 1 (r*z) := by
    rw [unroundedSectionTest _ _ _ _ hz,unroundedSectionTest _ _ _ _ (mul_ne_zero hr' hz)]
    refine forall_congr' fun P => forall_congr' fun _ => ?_
    rw [← heq,Finsupp.sub_apply,Finsupp.add_apply,hL.2,Finsupp.sub_apply]
    unfold ord
    rw [Scheme.ord_mul hr' hz,Int.cast_add,Nat.cast_one,one_mul,one_mul]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨z,hz,hsect⟩
    exact ⟨_,mul_ne_zero hr' hz,(hiff _ hz).mp hsect⟩
  · rintro ⟨z,hz,hsect⟩
    refine ⟨_,mul_ne_zero (inv_ne_zero hr') hz,(hiff _ (mul_ne_zero (inv_ne_zero hr') hz)).mpr ?_⟩
    rwa [mul_inv_cancel_left₀ hr']

end BCHM.Graphs.Canonical
end
