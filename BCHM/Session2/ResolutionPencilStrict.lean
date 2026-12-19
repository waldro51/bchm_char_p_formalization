module

public import BCHM.Session2.ResolutionPencilMorphism
import BCHM.Session2.ResolutionFanPrime
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The weighted transforms, the divisor of the pencil coordinate,
and rational factoriality of the normalized source. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


open Session1
variable {B : Pencil J} {S A : Prime B.Y}

theorem exception (B : Pencil J) : Order.coheight (B.r.f B.E.val) ≠ 1 := by
  rw [B.exceptional,C.codim]
  norm_num

theorem different {P : Prime X} (h : B.r.f S.val = P.val) : S ≠ B.E := by
  intro he
  rw [he] at h
  exact exception B (by rw [h,P.property])

theorem transform (h : Blown J B.r) {P : Prime X} (hs : B.r.f S.val = P.val)
    {n : ℕ} (hw : PullbackCoeff B.r P.divisor B.E n) :
    PullsTo B.r P.divisor (S.divisor + n • B.E.divisor) := by
  intro T
  have hx := D.dlt.1.2.1.1
  by_cases ht : Order.coheight (B.r.f T.val) = 1
  · let Q : Prime X := ⟨_,ht⟩
    have hs' : S = T ↔ P = Q := by
      refine ⟨fun e => Subtype.ext (by rw [← hs,e]),?_⟩
      rintro rfl
      exact (B.r.primeOver hx _).unique hs rfl
    have het : B.E ≠ T := fun e => exception B (e.symm ▸ ht)
    obtain ⟨G,hG,_,hp⟩ := pullbackExists hx B.gx.1 B.r P.divisor (realCartierOfFactorial D.factorial _)
    have hT := hG T
    rw [hp Q T rfl] at hT
    simpa [Prime.divisor,Finsupp.single_apply,hs',het] using hT
  obtain rfl := h.unique B.exceptional ht
  simpa [Prime.divisor,different hs] using hw

theorem transformed_mu (B : Pencil J) (S A : Prime B.Y)
    (hs : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (ha : PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor)) :
    Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ) := by
  have hμ := divisor_mu J
  refine ⟨(map_ne_zero _).mpr hμ.1,fun P => ?_⟩
  have h0 : EquationOn (J.l • D.A.divisor - J.m • D.S.divisor) ⊤ J.μ :=
    ⟨hμ.1,fun Q _ => hμ.2 Q⟩
  have h1 := (multiple (ha P) J.l).add_smul (multiple (hs P) J.m) (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at h1
  rw [← h1.unique (h0.pullCoeff B.r P trivial) D.dlt.1.2.1.1]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply]
  rw [← first J,← second J,Nat.cast_mul,Nat.cast_mul]
  ring

theorem pole (S A : Prime B.Y) (h : S ≠ A)
    (hp : Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ)) :
    Cartier (J.m • S.divisor) := by
  let z := B.r.pull J.μ
  have he (P) : (J.m • S.divisor) P = max (-(ord P z : ℝ)) 0 := by
    rw [show z = _ from rfl,← hp.2 P,Finsupp.sub_apply]
    by_cases e : S = P
    · subst P
      simp [Prime.divisor,h.symm]
    simp [Prime.divisor,e]
    rw [Finsupp.single_apply]
    split <;> positivity
  intro y
  obtain ⟨U,hU,hz⟩ := twoSigns hp.1 (B.gx.2.1 y)
  rcases hz with hz|hz
  · refine ⟨U,1,hU,one_ne_zero,fun P hP => ?_⟩
    rw [he,max_eq_right (neg_nonpos.mpr (by exact_mod_cast hz P hP))]
    simp [ord]
  refine ⟨U,z⁻¹,hU,inv_ne_zero hp.1,fun P hP => ?_⟩
  rw [he,max_eq_left (neg_nonneg.mpr (by exact_mod_cast hz P hP)),ord,ord,Scheme.ord_inv,Int.cast_neg]

theorem cancel_nat {G : Divisor Y} {n : ℕ} (hn : 0 < n)
    (h : RCartier (n • G)) : RCartier G := by
  have hr := realSmul h (n:ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at hr

theorem factorial (h : Blown J B.r) (hsa : S ≠ A)
    (hs : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (hp : Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ)) :
    QFactorial B.Y := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨G,hG,hR,_⟩ := pullbackExists hx B.gx.1 B.r D.S.divisor (realCartierOfFactorial D.factorial _)
  have he : G = S.divisor + J.a • B.E.divisor := Finsupp.ext fun T => (hG T).unique (hs T) hx
  rw [he] at hR
  have hS := cancel_nat J.pos.1 (realCartier (pole S A hsa hp))
  have hr := realSub hR hS
  rw [add_sub_cancel_left] at hr
  exact FanBase.factorial (q := B.r) (m := 0) hx B.gx.1 D.factorial (fun _ => B.E)
    (fun i j _ => by omega) (fun _ => cancel_nat (aPos J) hr)
    (fun Q he => ⟨0,(h.unique B.exceptional he).symm⟩)

theorem axes (B : Pencil J) (h : Blown J B.r) :
    ∃ S A : Prime B.Y, B.r.f S.val = D.S.val ∧ B.r.f A.val = D.A.val ∧
    PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor) ∧
    PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor) ∧
    Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ) ∧ QFactorial B.Y := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨S,hs⟩ := (B.r.primeOver hx D.S).exists
  obtain ⟨A,ha⟩ := (B.r.primeOver hx D.A).exists
  have hsa : S ≠ A := by
    rintro rfl
    exact D.distinct (Subtype.ext (hs.symm.trans ha))
  have hw := h.weight B.exceptional
  have hs' := transform h hs (n := J.a) hw.1
  have ha' := transform h ha (n := J.b) hw.2
  have hp := transformed_mu B S A hs' ha'
  exact ⟨S,A,hs,ha,hs',ha',hp,factorial h hsa hs' hp⟩

end BCHM.Comparison.PencilBlowup
end
end

