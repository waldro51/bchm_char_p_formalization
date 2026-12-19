module

public import BCHM.Session2.ResolutionFanComp
public import BCHM.Session2.ResolutionFanBase
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Ring

/-! One normalized blowup simultaneously principalizes the
binomial ideals at all the rays. Their ratios pick out adjacent
rays, and the determinant-one condition gives the two coordinates. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] {m : ℕ}

def binomial (x y : R) (n : ℕ) (r : Ray) : Ideal R :=
  Ideal.span {(x^r.2)^n,(y^r.1)^n}

def total (F : Fan m) (x y : R) (n : ℕ) : Ideal R :=
  ∏ i, binomial x y n (F.v i)

theorem interpolate (r s : Ray) (h : det r s = 1) {x y u v : S}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : x^s.2 = y^s.1*u) (hv : y^r.1 = x^r.2*v) :
    x = u^r.1*v^s.1 ∧ y = u^r.2*v^s.2 := by
  have he : s.2*r.1 = r.2*s.1 + 1 := by
    rw [Nat.mul_comm s.2]
    exact_mod_cast (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hm (i j : ℕ) :
      x^(s.2*i)*y^(r.1*j) = (x^(r.2*j)*y^(s.1*i))*(u^i*v^j) := by
    rw [pow_mul,pow_mul,hu,hv,mul_pow,mul_pow,pow_mul,pow_mul]
    ring
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (r.2*s.1) hx) (pow_ne_zero (s.1*r.1) hy))
    rw [← hm,he,pow_succ,Nat.mul_comm r.1 s.1,mul_right_comm]
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (r.2*s.2) hx) (pow_ne_zero (s.1*r.2) hy))
    rw [← hm,Nat.mul_comm r.1 s.2,he,pow_succ,Nat.mul_comm r.2 s.1,Nat.mul_comm s.2 r.2,mul_assoc]

theorem nonneg (F : Fan m) (i j : Fin (m+1)) (h : i ≤ j) :
    (F.v i).2*(F.v j).1 ≤ (F.v i).1*(F.v j).2 := by
  rcases h.eq_or_lt with rfl|h
  · rw [Nat.mul_comm]
  exact_mod_cast sub_nonneg.mp (FanBase.positive F i j h).le

omit [IsDomain S] in
theorem divisible {u v : S} {r s t : Ray}
    (h : t.2*r.1 ≤ t.1*r.2) (h' : t.2*s.1 ≤ t.1*s.2) :
    (u^r.1*v^s.1)^t.2 ∣ (u^r.2*v^s.2)^t.1 := by
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  exact mul_dvd_mul (pow_dvd_pow _ (by rwa [Nat.mul_comm r.1, Nat.mul_comm r.2]))
    (pow_dvd_pow _ (by rwa [Nat.mul_comm s.1,Nat.mul_comm s.2]))

omit [IsDomain S] in
theorem div_rev {u v : S} {r s t : Ray}
    (h : r.2*t.1 ≤ r.1*t.2) (h' : s.2*t.1 ≤ s.1*t.2) :
    (u^r.2*v^s.2)^t.1 ∣ (u^r.1*v^s.1)^t.2 := by
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  exact mul_dvd_mul (pow_dvd_pow _ h) (pow_dvd_pow _ h')

theorem chart_simple {F : Fan m} (i : Fin m) {x y : R} {n : ℕ}
    (f : R →+* S) (hx : f x ≠ 0) (hy : f y ≠ 0)
    (u v : S) (he : f x = u^(F.v i.castSucc).1*v^(F.v i.succ).1)
    (he' : f y = u^(F.v i.castSucc).2*v^(F.v i.succ).2) :
    Simple ((total F x y n).map f) := by
  apply Simple.prod
  intro j
  rw [binomial,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    map_pow,map_pow,map_pow,map_pow]
  rcases le_or_gt j i.castSucc with h|h
  · apply Simple.pair (pow_ne_zero _ (pow_ne_zero _ hx))
    apply pow_dvd_pow_of_dvd
    rw [he,he']
    exact divisible (nonneg F _ _ h) (nonneg F _ _ (h.trans i.castSucc_le_succ))
  · rw [Ideal.span_pair_comm]
    apply Simple.pair (pow_ne_zero _ (pow_ne_zero _ hy))
    apply pow_dvd_pow_of_dvd
    rw [he,he']
    exact div_rev (nonneg F _ _ h.le) (nonneg F _ _ h)

theorem adjacent (hm : 0 < m) {p q : Fin (m+1) → Prop} (hp : p 0)
    (hq : q (Fin.last m)) (h : ∀ i, p i ∨ q i) :
    ∃ i : Fin m, p i.castSucc ∧ q i.succ := by
  by_contra! hn
  have hq' (j : Fin (m+1)) (hj : q j) : j = 0 ∧ q 0 := by
    induction j using Fin.induction with
    | zero => exact ⟨rfl,hj⟩
    | succ i ih =>
      have hh := (h i.castSucc).resolve_left (fun hp' => hn _ hp' hj)
      obtain ⟨e,h0⟩ := ih hh
      exact (hn _ (e.symm ▸ hp) hj).elim
  exact hm.ne' (congrArg Fin.val (hq' _ hq).1)

variable [IsLocalRing S] [IsIntegrallyClosed S] {f : R →+* S} {F : Fan m}
    {x y : R} {n : ℕ}

theorem Initial.choose (h : Initial f (total F x y n)) (hn : n ≠ 0) :
    ∃ i : Fin m,
      f x^(F.v i.castSucc).2 ∣ f y^(F.v i.castSucc).1 ∧
      f y^(F.v i.succ).1 ∣ f x^(F.v i.succ).2 := by
  apply adjacent (p := fun j => f x^(F.v j).2 ∣ f y^(F.v j).1)
    (q := fun j => f y^(F.v j).1 ∣ f x^(F.v j).2) (Nat.lt_of_lt_of_le (by decide) F.size)
  · simp [F.first]
  · simp [F.last]
  intro j
  have he := Simple.of_prod (I := fun j => binomial x y n (F.v j)) h.1 j
  rw [binomial,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_pow,map_pow,map_pow,map_pow] at he
  simpa only [IsIntegrallyClosed.pow_dvd_pow_iff hn] using he.divide

theorem Initial.chart (h : Initial f (total F x y n)) (hn : n ≠ 0)
    (hx : f x ≠ 0) (hy : f y ≠ 0) :
    ∃ (i : Fin m) (u v : S), Coordinates f u v ∧
      f x = u^(F.v i.castSucc).1*v^(F.v i.succ).1 ∧
      f y = u^(F.v i.castSucc).2*v^(F.v i.succ).2 := by
  obtain ⟨i,⟨v,hv⟩,u,hu⟩ := h.choose hn
  obtain ⟨he,he'⟩ := interpolate _ _ (F.regular i) hx hy hu hv
  refine ⟨i,u,v,h.coordinates u v ?_,he,he'⟩
  intro A _ _ g hg hu hv
  have h' (z : R) : A.subtype (g z) = f z := DFunLike.congr_fun hg z
  refine chart_simple i g (fun h => hx ?_) (fun h => hy ?_)
    ⟨u,hu⟩ ⟨v,hv⟩ ?_ ?_
  · rw [← h',h,map_zero]
  · rw [← h',h,map_zero]
  · apply Subtype.val_injective
    change A.subtype (g x) = u^(F.v i.castSucc).1*v^(F.v i.succ).1
    rw [h']
    exact he
  · apply Subtype.val_injective
    change A.subtype (g y) = u^(F.v i.castSucc).2*v^(F.v i.succ).2
    rw [h']
    exact he'

end BCHM.Comparison.FanBlowup
end
end

