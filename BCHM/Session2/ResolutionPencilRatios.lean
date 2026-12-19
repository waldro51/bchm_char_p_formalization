module

public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Ring

/-! An elementary graded extension criterion. Let B n consist of the
degree n coefficients divided by the nth power of the intended section.
If the ratios occurring in two consecutive degrees have no common centre,
the intended section occurs in every sufficiently large degree. -/

@[expose] public section
noncomputable section
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn.Ratios
variable {K : Type u} [Field K]

inductive Span (A : K → Prop) : K → Prop where
  | zero : Span A 0
  | single {x} : A x → Span A x
  | sub {x y} : Span A x → Span A y → Span A (x-y)

variable {A C D : K → Prop} {x y : K}

theorem Span.mono (h : Span A x) (f : ∀ z, A z → C z) : Span C x := by
  induction h with
  | zero => exact .zero
  | single h => exact .single (f _ h)
  | sub _ _ h h' => exact .sub h h'

theorem Span.mul (h : Span A x) (h' : Span C y)
    (f : ∀ u v, A u → C v → D (u*v)) : Span D (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | sub _ _ h h' => rw [sub_mul];exact .sub h h'
  | @single z hz =>
    induction h' with
    | zero => rw [mul_zero];exact .zero
    | single h => exact .single (f _ _ hz h)
    | sub _ _ h h' => rw [mul_sub];exact .sub h h'

structure System (K : Type u) [Field K] where
  B : ℕ → K → Prop
  one : B 0 1
  zero : ∀ n, B n 0
  sub : ∀ {n x y}, B n x → B n y → B n (x-y)
  mul : ∀ {n m x y}, B n x → B m y → B (n+m) (x*y)

namespace System
variable (S : System K)

def terms (x : K) := ∃ n, S.B n x

def good (x : K) := ∃ n, 0 < n ∧ S.B n x ∧ S.B (n+1) x

def ring : Subring K where
  carrier := {x | Span S.terms x}
  one_mem' := Span.single ⟨0,S.one⟩
  zero_mem' := Span.zero
  neg_mem' := by
    intro x hx
    rw [← zero_sub]
    exact Span.sub Span.zero hx
  add_mem' := by
    intro x y hx hy
    rw [← sub_neg_eq_add,← zero_sub]
    exact Span.sub hx (Span.sub Span.zero hy)
  mul_mem' := by
    intro x y hx hy
    apply Span.mul hx hy
    rintro u v ⟨m,hu⟩ ⟨n,hv⟩
    exact ⟨m+n,S.mul hu hv⟩

def ideal : Ideal S.ring where
  carrier := {x | Span S.good (x : K)}
  zero_mem' := Span.zero
  add_mem' := by
    intro x y hx hy
    change Span S.good ((x : K)+(y : K))
    rw [← sub_neg_eq_add,← zero_sub]
    exact Span.sub hx (Span.sub Span.zero hy)
  smul_mem' := by
    intro x y hy
    change Span S.good ((x : K)*(y : K))
    apply Span.mul x.property hy
    rintro u v ⟨m,hu⟩ ⟨n,hn,hv,hv'⟩
    exact ⟨m+n,by omega,S.mul hu hv,by rw [add_assoc];exact S.mul hu hv'⟩

theorem spans
    (h : ∀ V : ValuationSubring K, (∀ x, S.B 0 x → x ∈ V) →
      ∃ x : K, S.good x ∧ x ≠ 0 ∧ x⁻¹ ∈ V) :
    Span S.good 1 := by
  have htop : S.ideal = ⊤ := by
    by_contra hn
    obtain ⟨V,hV,hI⟩ := Ideal.image_subset_nonunits_valuationSubring S.ideal hn
    obtain ⟨x,hx,hx0,hi⟩ := h V (fun x hx => hV (Span.single ⟨0,hx⟩))
    have hh : x ∈ S.ring := Span.single ⟨hx.choose,hx.choose_spec.2.1⟩
    have hnu : x ∈ V.nonunits := hI ⟨⟨x,hh⟩,Span.single hx,rfl⟩
    exact (V.inv_mem_nonunits_iff.mp (by rw [inv_inv];exact hnu : (x⁻¹)⁻¹ ∈ V.nonunits)).elim
      (inv_ne_zero hx0) (fun he => he hi)
  exact (Ideal.eq_top_iff_one _).mp htop

def bounded (r : ℕ) (x : K) := ∃ n, 0 < n ∧ n ≤ r ∧ S.B n x

theorem bound (hx : Span S.good x) : ∃ r, Span (S.bounded r) x := by
  induction hx with
  | zero => exact ⟨0,.zero⟩
  | single h =>
    obtain ⟨n,hn,h,_⟩ := h
    exact ⟨n,.single ⟨n,hn,le_rfl,h⟩⟩
  | sub _ _ h h' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    refine ⟨max a b,.sub (ha.mono ?_) (hb.mono ?_)⟩
    · rintro _ ⟨n,hn,hn',h⟩
      exact ⟨n,hn,hn'.trans (le_max_left _ _),h⟩
    · rintro _ ⟨n,hn,hn',h⟩
      exact ⟨n,hn,hn'.trans (le_max_right _ _),h⟩

def interval (r : ℕ) (x : K) := ∃ n, ∀ m, n ≤ m → m ≤ n+r → S.B m x

theorem intervals (h : Span S.good 1) (r : ℕ) : Span (S.interval r) 1 := by
  induction r with
  | zero =>
    refine .single ⟨0,fun m _ hm => ?_⟩
    rw [show m = 0 by omega]
    exact S.one
  | succ r ih =>
    rw [← one_mul (1 : K)]
    apply ih.mul h
    rintro u v ⟨m,hu⟩ ⟨n,hn,hv,hv'⟩
    refine ⟨m+n,fun l h₁ h₂ => ?_⟩
    by_cases hl : l ≤ m+n+r
    · have h' := S.mul (hu (l-n) (by omega) (by omega)) hv
      rwa [Nat.sub_add_cancel (by omega : n ≤ l)] at h'
    rw [show l = (m+r)+(n+1) by omega]
    exact S.mul (hu _ (by omega) le_rfl) hv'

theorem shift {r m : ℕ} (h : Span (S.bounded r) y) (hm : r ≤ m)
    (hx : ∀ n, m-r ≤ n → n < m → S.B n x) : S.B m (x*y) := by
  induction h with
  | zero => rw [mul_zero];exact S.zero _
  | sub _ _ h h' => rw [mul_sub];exact S.sub h h'
  | single h =>
    obtain ⟨n,hn,hr,h⟩ := h
    have h' := S.mul (hx (m-n) (by omega) (by omega)) h
    rwa [Nat.sub_add_cancel (hr.trans hm)] at h'

theorem tail {r : ℕ} (h : Span (S.bounded r) 1) (hx : S.interval r x) :
    ∃ n, ∀ m ≥ n, S.B m x := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h' : m ≤ n+r
    · exact hn m hm h'
    have hs := S.shift (x := x) (m := m) h (by omega) (fun l h₁ h₂ => ih l h₂ (by omega))
    rwa [mul_one] at hs

theorem eventually {r : ℕ} (h : Span (S.bounded r) 1) (hx : Span (S.interval r) x) :
    ∃ n, ∀ m ≥ n, S.B m x := by
  induction hx with
  | zero => exact ⟨0,fun m _ => S.zero m⟩
  | single h' => exact S.tail h h'
  | sub _ _ h h' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    exact ⟨max a b,fun m hm => S.sub (ha m ((le_max_left _ _).trans hm))
      (hb m ((le_max_right _ _).trans hm))⟩

theorem extension
    (h : ∀ V : ValuationSubring K, (∀ x, S.B 0 x → x ∈ V) →
      ∃ x : K, S.good x ∧ x ≠ 0 ∧ x⁻¹ ∈ V) :
    ∃ n, ∀ m ≥ n, S.B m 1 := by
  have he := S.spans h
  obtain ⟨r,hr⟩ := S.bound he
  exact S.eventually hr (S.intervals he r)

end System
end BCHM.Comparison.PencilReturn.Ratios
end
end
