module
import BCHM.Session3.GStepsSupport
public import BCHM.Session2.PencilSeries
import BCHM.Session2.TraceModel
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.Lattice
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The only possible old pole of a pencil section on the regular
chart is along the first floor. On the inverse chart it is along
the second floor. Clear it by a power of the corresponding parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
open Primitive
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}
  {T : PencilModel B G} {m : ℕ} {x : T.R.T.S}

def signed {K : Type*} [Inv K] (σ : Bool) (w : K) := if σ then w else w⁻¹

def base (B : Pencil J) := B.s.pull (D.f.pull.symm J.μ)

theorem pullBase (B : Pencil J) : B.f.pull (base B) = B.r.pull J.μ := by
  rw [base,Modification.pull_comp B.s B.f (Resolution.compose D.f B.r) B.comm,
    ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]

theorem chartPrime (hb : B.Properties) (σ : Bool) (Q : Prime B.Y)
    (hs : σ = true → B.r.f Q.val ≠ D.S.val)
    (ha : σ = false → B.r.f Q.val ≠ D.A.val) :
    Reg (B.f.f Q.val) (signed σ (base B)) := by
  let E : Prime B.V := ⟨_,hb.2.1 Q⟩
  have h := B.f.ord_pull B.gw.1 B.gx.1 Q E rfl (base B)
  rw [pullBase] at h
  obtain ⟨_,_,_,_,_,_,_,S,A,hS,hA,_,_,hp,_⟩ := hb
  have hx := hp.2 Q
  rw [h] at hx
  have := primeDVR B.gw.1 E
  change Reg E.val _
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  cases σ with
  | true =>
    have hne : S ≠ Q := fun he => hs rfl (by rw [← he,hS])
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,
      Finsupp.single_apply,if_neg hne,mul_zero,sub_zero] at hx
    change 0 ≤ ord E (base B)
    have hn : (0:ℝ) ≤ (ord E (base B):ℝ) := by rw [← hx];split <;> positivity
    exact_mod_cast hn
  | false =>
    have hne : A ≠ Q := fun he => ha rfl (by rw [← he,hA])
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,
      Finsupp.single_apply,if_neg hne,mul_zero,zero_sub] at hx
    change 0 ≤ Scheme.ord (base B)⁻¹ E.val
    rw [Scheme.ord_inv,neg_nonneg]
    have hn : (ord E (base B):ℝ) ≤ 0 := by rw [← hx,neg_nonpos];split <;> positivity
    exact_mod_cast hn

theorem clearedSection {v : X.F} (hv : v ≠ 0) (l r : ℕ)
    (h : ∀ P : Prime X, 0 ≤ (ord P v:ℝ) + m*C.P P + l*D.S.divisor P + r*D.A.divisor P) :
    v*(C.t^l*C.u^r) ∈ Sections (Weight C ((m:ℤ)+l) r) := by
  intro y
  refine .inr fun P _ => ?_
  rw [ord,Scheme.ord_mul hv (mul_ne_zero (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1)),
    Scheme.ord_mul (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1),
    Scheme.ord_pow,Scheme.ord_pow]
  have ht := C.divt.2 P
  have hu := C.divu.2 P
  have hh := h P
  simp only [Weight,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,zsmul_eq_mul,
    ord,Int.cast_add,Int.cast_natCast,Int.cast_mul] at ht hu hh ⊢
  rw [← ht,← hu]
  linarith only [hh]

theorem clear (hb : B.Properties) (σ : Bool) {f : B.Y.F} (hf : f ≠ 0)
    (h : ∀ P : Prime B.Y, Reg (B.f.f P.val) (signed σ (base B)) →
      0 ≤ (ord P f:ℝ) + (m • B.P) P) :
    ∃ (l r : ℕ) (v : X.F), (σ = true → r = 0) ∧ (σ = false → l = 0) ∧
      v ∈ Sections (Weight C ((m:ℤ)+l) r) ∧ B.r.pull v = f * term B l r := by
  let u := B.r.pull.symm f
  have hu : u ≠ 0 := (map_ne_zero _).mpr hf
  have hgood (P : Prime X) (hs : σ = true → P ≠ D.S) (ha : σ = false → P ≠ D.A) :
      0 ≤ (ord P u:ℝ) + m*C.P P := by
    obtain ⟨Q,hQ,_⟩ := B.r.primeOver D.dlt.1.2.1.1 P
    have hq := chartPrime hb σ Q (fun e h => hs e (Subtype.ext (hQ.symm.trans h)))
      (fun e h => ha e (Subtype.ext (hQ.symm.trans h)))
    have ho := B.r.ord_pull D.dlt.1.2.1.1 B.gx.1 Q P hQ u
    rw [show B.r.pull u = f from RingEquiv.apply_symm_apply _ _] at ho
    have h' := h Q hq
    rw [ho,Finsupp.smul_apply,nsmul_eq_mul,B.pull.pushesTo D.dlt.1.2.1.1 B.gx.1 P Q hQ] at h'
    exact h'
  let p := if σ then D.S else D.A
  obtain ⟨n,hn⟩ := exists_nat_gt (-((ord p u:ℝ) + m*C.P p))
  let l := if σ then n else 0
  let r := if σ then 0 else n
  refine ⟨l,r,u*(C.t^l*C.u^r),by simp [r];aesop,by simp [l];aesop,
    clearedSection hu _ _ ?_,by simp [term,u]⟩
  intro P
  by_cases he : P = p
  · subst P
    cases σ <;> simp [p,l,r,Prime.divisor] at hn ⊢ <;> linarith
  have h₁ : 0 ≤ D.S.divisor P := primeEffective D.S P
  have h₂ : 0 ≤ D.A.divisor P := primeEffective D.A P
  exact add_nonneg (add_nonneg (hgood P (fun e => by simpa [p,e] using he)
    (fun e => by simpa [p,e] using he)) (mul_nonneg (Nat.cast_nonneg _) h₁))
    (mul_nonneg (Nat.cast_nonneg _) h₂)

theorem exceptionalZero (B : Pencil J) : B.P B.E = 0 := by
  have h : PullbackCoeff B.r C.P B.E 0 := by
    refine ⟨⟨(support C.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,0,0,0,?_,
      fun i => Fin.elim0 i,fun P hP => ?_,by simp⟩
    · rw [B.exceptional];exact C.avoids.1
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact Classical.byContradiction fun hn => hP (Graphs.support_of_coeff hn)
  exact (B.pull B.E).unique h D.dlt.1.2.1.1

end BCHM.Comparison.PencilExpansion
end
