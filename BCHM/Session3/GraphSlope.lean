module
public import BCHM.Session3.GraphPrepare
public import BCHM.Session3.GraphPerturbation
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExPullback
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Recovering a positive bare slope. On the single exceptional prime the
coefficient is its discrepancy plus the order of the prescribed auxiliary
equation divided by its multiplicity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Open Session3.Zero Session5 Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y M W : Variety k}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}

theorem rational_of_qprincipal {A : Divisor X} (h : QPrincipal A) :
    RationalDiv A := by
  obtain ⟨m,f,hm,_,h⟩ := h
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  intro P
  refine ⟨(ord P f : ℚ)/m,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,eq_div_iff hm',mul_comm]
  simpa only [Finsupp.nsmul_apply,nsmul_eq_mul] using h P

theorem qprincipal_open (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    {A : Divisor X} (h : QPrincipal A) : QPrincipal (divisor i A) := by
  have := dominant i
  obtain ⟨m,f,hm,hf,h⟩ := h
  refine ⟨m,dominantFunctionFieldMap i f,hm,(map_ne_zero _).mpr hf,fun P => ?_⟩
  rw [Finsupp.nsmul_apply,coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  simpa only [Finsupp.nsmul_apply] using! h (prime i P)

theorem qprincipal_sub {A B : Divisor X} (h : QPrincipal A) (h' : QPrincipal B) :
    QPrincipal (A-B) := by
  simpa [sub_eq_add_neg] using qprincipal_sum h (qprincipal_scale h' (-1))

theorem slope_of_equation {K H : Divisor X} (hk : IsCanonical K)
    (P : Prime X) (hh : QPrincipal H) (hpos : H P < 1 + K P)
    (h : ∀ Q : Prime X, Q ≠ P → K Q = H Q) : ∃ q : ℚ, Slope K P 0 q := by
  obtain ⟨q,hq⟩ := rat_sub (ratAdd (ratOfCanonical hk) (rat_prime P))
    (rational_of_qprincipal hh) P
  have hp : 0 < (q : ℝ) := by
    rw [← hq]
    simp only [Finsupp.sub_apply,Finsupp.add_apply,Prime.divisor,Finsupp.single_eq_same]
    linarith
  have he : K + P.divisor + 0 - (q:ℝ) • P.divisor = H := by
    ext Q
    by_cases he : Q = P
    · subst Q
      simp only [add_zero,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,← hq,
        Finsupp.add_apply,Prime.divisor,Finsupp.single_eq_same,mul_one]
      ring
    simp [Prime.divisor,Ne.symm he,h Q he]
  obtain ⟨m,t,hm,ht⟩ := hh
  exact ⟨q,Rat.cast_pos.mp hp,m,hm,t,he.symm ▸ ht⟩

theorem SlopeEquations.bare (E : SlopeEquations a D F)
    (d : Modification M W) (hm : IsNormal M.S)
    (i : Y.S ⟶ M.S) [IsOpenImmersion i] (hi : i ≫ M.toSpec = Y.toSpec)
    (hy : IsNormal Y.S) {K : Divisor Y} (hk : IsCanonical K) (P : Prime Y)
    (ho : ∀ Q : Prime Y, Q ≠ P → Order.coheight (d.f (i Q.val)) = 1)
    (hD : ∀ Q : Prime Y, d.f (i Q.val) ≠ D.val)
    {V : W.S.Opens} (hv : ∀ Q : Prime Y, d.f (i Q.val) ∈ V)
    (t : X.F) (ht : t ≠ 0) (n : ℕ) (hn : 0 < n)
    (he : ∀ Q : Prime W, Q ≠ D → Q.val ∈ V → (ord Q (a.pull.symm t) : ℝ) = (n:ℝ)*E.Θ Q)
    (hreg : 0 ≤ ord (prime i P) (d.pull (a.pull.symm t))) :
    ∃ q : ℚ, Slope K P 0 q := by
  have hw := E.pair.1.2.1.1
  obtain ⟨N,⟨hN,hpush⟩,_⟩ := canonicalLift d hw hm E.L E.pair.1.2.1.2.1
  obtain ⟨A,hA,_,hA'⟩ := pullbackExists hw hm d (E.L+E.Θ) E.pair.1.2.1.2.2
  have ha := qprincipal_pull d hw E.principal hA
  obtain ⟨U,hu,_⟩ := principalExists (d.pull (a.pull.symm t))
    ((map_ne_zero _).mpr ((map_ne_zero _).mpr ht))
  let R := ((n:ℝ)⁻¹) • U
  have hr : QPrincipal R := by
    have h : QPrincipal U := ⟨1,d.pull (a.pull.symm t),one_pos,by simpa using hu⟩
    simpa only [Rat.cast_inv,Rat.cast_natCast] using qprincipal_scale h (n:ℚ)⁻¹
  let H := divisor i (A-R) + (K-divisor i N)
  have hH : QPrincipal H := by
    obtain ⟨u,hu⟩ := canonicalFrames hy K _ hk (canonical i hi hN)
    exact qprincipal_sum (qprincipal_open i (qprincipal_sub ha hr))
      ⟨1,u,one_pos,by simpa using hu⟩
  have old (Q : Prime Y) (h : Order.coheight (d.f (i Q.val)) = 1) : K Q = H Q := by
    let T : Prime W := ⟨_,h⟩
    have hT : T ≠ D := fun e => hD Q (congrArg Subtype.val e)
    have hr' : R (prime i Q) = E.Θ T := by
      unfold R
      rw [Finsupp.smul_apply,smul_eq_mul,hu.2,
        d.ord_pull hw hm _ T rfl,he T hT (hv Q),
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
    simp only [H,Finsupp.add_apply,Finsupp.sub_apply,coeff,hr',hA' T (prime i Q) rfl,
      hpush T (prime i Q) rfl]
    ring
  refine slope_of_equation hk P hH ?_ (fun Q h => old Q (ho Q h))
  by_cases h : Order.coheight (d.f (i P.val)) = 1
  · rw [← old P h]
    linarith
  have hd : 0 < 1 + N (prime i P) - A (prime i P) := by
    apply E.pair.2 M hm d (prime i P) h
    refine ⟨N,hN,hpush,?_⟩
    rw [sub_sub_cancel]
    exact hA _
  have hn' : 0 ≤ R (prime i P) := by
    change 0 ≤ ((n:ℝ)⁻¹ • U) _
    rw [Finsupp.smul_apply,smul_eq_mul,hu.2]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Int.cast_nonneg hreg)
  simp only [H,Finsupp.add_apply,Finsupp.sub_apply,coeff]
  linarith only [hd,hn']

end BCHM.Graphs
end
