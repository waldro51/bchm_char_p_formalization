module

public import BCHM.Session3.GStepsComparedMark
import BCHM.Session2.Joint
import BCHM.Session2.Shifts
import BCHM.Session2.Sections
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! Joint fractional bounds and the constant marks on the comparison.
A zero coefficient is represented by the zero divisor on both sides. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {A : Setup k n} {U : Target A}
    {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}

private theorem marked.joint {D : Divisor U.T} (h : marked U D) :
    ∃ F, Joint U F D := by
  obtain ⟨J,hJ⟩ := h
  have h' := corresponding hJ
  obtain ⟨_,F,_,_,hF,_⟩ := hJ
  exact ⟨F,J,hF,h'⟩

private theorem marked.zero (hc : FullComparison p U) : marked U 0 := by
  obtain ⟨J,_,he⟩ := Joint.zero U
  obtain ⟨D,hD,_⟩ := hc.2.1 J
  have e : 0 = D := sub_left_inj.mp (he.unique (corresponding hD))
  exact ⟨J,e.symm ▸ hD⟩

private theorem marked.fractions (hc : FullComparison p U)
    {Λ : Divisor U.T} {q : ℚ} (hΛ : ComparedBoundary U 0 q Λ)
    {m : ℕ} {R : Fin m → Divisor U.T} (hr : ∀ i, marked U (R i)) :
    Fractions Λ (U.K.K+Λ) R := by
  have h0 : marked U (U.K.K+Λ) := by
    let J : Shift A := ⟨A.K.K+A.L.divisor+0,q,fun P => ?_,?_,hΛ.1.2.2.2⟩
    · exact ⟨J,hΛ.2⟩
    · obtain ⟨z,hz,-⟩ := A.K.coeff P
      obtain ⟨w,hw⟩ := primeIntegral A.L P
      exact ⟨z+w,by simp [hz,hw]⟩
    · simp [A.adj.1.1,Prime.divisor]
  obtain ⟨F,hF⟩ := h0.joint
  choose G hG using fun i => (hr i).joint
  intro b z P
  have h := (hF.int b).add (Joint.sum (fun i => z i • G i) (fun i => z i • R i)
    (fun i => (hG i).int _) Finset.univ)
  obtain ⟨J,_,he⟩ := h
  obtain ⟨D,hD,_,bound,_⟩ := hc.2.1 J
  have eq := sub_left_inj.mp (he.unique (corresponding hD))
  rw [eq]
  simpa only [zero_smul,zero_add,Int.fract] using bound _ _ _ hΛ 0 P

theorem compared_bare (hc : FullComparison p V) :
    ∃ Λ, RationalPair V.K.K Λ ∧ Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q ∧
      ∀ m (R : Fin m → Divisor V.T), (∀ i, marked V (R i)) →
        Fractions Λ (V.K.K+Λ) R := by
  have h0 : TestBoundary C.setup 0 Y.q :=
    ⟨le_rfl,le_rfl,Y.data.2.2.1,C.relation⟩
  obtain ⟨Λ,hΛ,hk⟩ := hc.1 0 Y.q h0
  have hrat : RationalDiv Λ := by
    intro P
    obtain ⟨q,hq⟩ := Session5.ratOfQC hΛ.2.1 P
    obtain ⟨z,hz,-⟩ := V.K.coeff P
    rw [Finsupp.add_apply,hz] at hq
    exact ⟨q-z,by rw [Rat.cast_sub,Rat.cast_intCast,← hq]; abel⟩
  exact ⟨Λ,⟨hk,hrat,hΛ.2.1⟩,Related.shift hΛ.2 (proper_of_restriction C.adj.2.2.2),
    fun _ _ hr => marked.fractions hc hΛ hr⟩

attribute [local instance] Variety.scalars

theorem compared_background (hc : FullComparison p V)
    {D : Fin B.count → Divisor Y.Y} (hD : ∀ i, Residual Y (B.f i) (D i)) :
    ∃ (M : Fin B.count → Mark V.T) (F : Divisor C.N.T),
      (∀ i, (M i).V = Submodule.span k {1}) ∧
      (∀ i, marked V (M i).G ∧ 0 ≤ (M i).G) ∧
      ProperRestriction C.N.ν (∑ i, (B.e i:ℝ) • D i) F ∧
      Related V F (∑ i, (weights B i:ℝ) • (M i).G) (-B.val Y.v) := by
  choose G _ _ hG using fun i => restrict_effective Y.data.2.1.1.2.1.1 C.N
    (Y.data.1 _ (residual_integral (hD i)).2) (hD i).1 (residual_integral (hD i)).1
  choose E hE hq hm hrel using fun i => shifted_residual hc (hD i) (hG i)
  let R i := if B.e i = 0 then 0 else E i
  have hp (i) : 0 ≤ R i ∧ QCartier (R i) ∧ marked V (R i) := by
    unfold R
    split
    · exact ⟨le_rfl,⟨1,one_pos,by rw [one_smul]; exact cartierZero⟩,marked.zero hc⟩
    · exact ⟨hE i,hq i,hm i⟩
  refine ⟨fun i => divisorMark ⟨(hp i).1,(hp i).2.1⟩,
    ∑ i, (B.e i:ℝ) • G i,fun _ => rfl,fun i => ⟨(hp i).2.2,(hp i).1⟩,
    proper_sum (fun i => proper_smul (hG i) (B.e i:ℝ)) _,?_⟩
  change Related V _ (∑ i, (weights B i:ℝ) • R i) _
  rw [Marks.val,← Finset.sum_neg_distrib]
  refine Related.sum _ fun i => ?_
  have e : (weights B i:ℝ) • R i = (B.e i:ℝ) • E i := by
    by_cases h : B.e i = 0 <;> simp [weights,R,h]
  rw [e,← mul_neg]
  exact (hrel i).smul _

end BCHM.Graphs.SystemGap
end
