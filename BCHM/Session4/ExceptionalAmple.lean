module

public import BCHM.Numerical
public import BCHM.Session4.ExPullback
public import BCHM.Session3.AmpleModels
public import BCHM.Session5.Ample
public import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.Sections

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session4.ExceptionalAmple

variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

/-- Push down a relatively ample Cartier divisor and subtract it from
the pullback of a Cartier multiple of its pushforward. -/
theorem exceptionalPolarization (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) :
    ∃ J : Divisor W, Cartier J ∧ 0 ≤ J ∧ Ample a.f (-J) ∧
      ∀ P : Prime W, J P ≠ 0 → Exceptional a P := by
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hw a.projective
  obtain ⟨T,hT,_⟩ := pushforwardUnique a hx hw H
  have hTi : IntegralDiv T := by
    intro P
    obtain ⟨Q,hQ⟩ := (a.primeOver hx P).exists
    rw [← hT P Q hQ]
    exact Comparison.integralOfCartier hH.1 Q
  obtain ⟨m,hm,hTc⟩ := hf T hTi
  have hHm := Session3.Models.natAmpleCartier hH hm
  have hTm : PushesTo a (m • H) (m • T) := fun P Q hQ => by
    simp only [Finsupp.smul_apply,hT P Q hQ]
  have hTr := Session1.realCartier hTc
  obtain ⟨F,hF,hFr,hFp⟩ := pullbackExists hx hw a (m • T) hTr
  have hFc := cartierPull a hx hw hTc hF
  let J := F-m • H
  have hJc : Cartier J := by
    simpa [J,sub_eq_add_neg] using Comparison.cartierAdd hFc (Comparison.cartierInt hHm.1 (-1))
  have hOld := Session1.ampleOfCartier hHm
  have hHreal := Session1.realCartier hHm.1
  have hDreal := Session1.realSub hHreal hFr
  have hJa : Ample a.f (-J) := by
    rw [show -J = m • H-F by simp [J,neg_sub]]
    apply (ampleConeCriterion a.f a.projective hw _ hDreal).mpr
    intro α hα hn
    have hNum (C : Curve W) (hC : C.Vertical a.f) : degree C (m • H-F) = degree C (m • H) := by
      rw [degreeSub hw C hHreal hFr,degreePullConstant a hx hw C hC hTr hF,sub_zero]
    rw [Session1.cone_eq hDreal hHreal hNum hα]
    exact (ampleConeCriterion a.f a.projective hw _ hHreal).mp hOld α hα hn
  have hJp : PushesTo a J 0 := by
    intro P Q hQ
    change F Q - (m • H) Q = 0
    rw [hFp P Q hQ,hTm P Q hQ,sub_self]
  refine ⟨J,hJc,negativity a hx hw J 0 (Session5.nefOfAmple hJa) hJp le_rfl,hJa,?_⟩
  intro P hne hc
  have hco : Order.coheight (a.f P.val) = 1 := by simpa [Exceptional] using hc
  exact hne (hJp ⟨_,hco⟩ P rfl)

/-- Every nonzero relative cone class has negative degree against
an exceptional prime when both varieties are rationally factorial. -/
theorem negativeExceptionalPrime (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) (hW : QFactorial W)
    (α : CurveClass W) (hα : α ∈ Cone a.f) (hn : α ≠ 0) :
    ∃ P : Prime W, Exceptional a P ∧ α P.divisor < 0 := by
  obtain ⟨J,hJ,hJe,hJa,hExc⟩ := exceptionalPolarization a hx hw hf
  have hReal := realCartierOfFactorial hW
  have hPositive := (ampleConeCriterion a.f a.projective hw _ (hReal (-J))).mp hJa α hα hn
  have hz : α 0 = 0 := by
    have he := Session1.cone_linear hw (hReal 0) (hReal 0) 1 hα
    simp only [one_smul,add_zero,one_mul] at he
    linarith
  have hNegative : α J < 0 := by
    rw [← neg_one_smul ℝ J,← zero_add ((-1 : ℝ) • J),
      Session1.cone_linear hw (hReal 0) (hReal J) (-1) hα,hz,zero_add,neg_one_mul] at hPositive
    exact neg_pos.mp hPositive
  by_contra! hNone
  have hSum : ∀ S : Finset (Prime W), S ⊆ J.support →
      0 ≤ α (∑ P ∈ S, J P • P.divisor) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,hz] using (le_rfl : (0 : ℝ) ≤ 0)
    | @insert P S hp ih =>
      rw [Finset.sum_insert hp,add_comm (J P • P.divisor),
        Session1.cone_linear hw (hReal _) (hReal _) (J P) hα]
      exact add_nonneg (ih (fun Q hQ => hS (Finset.mem_insert_of_mem hQ)))
        (mul_nonneg (hJe P) (hNone P (hExc P
          (Finsupp.mem_support_iff.mp (hS (Finset.mem_insert_self P S))))))
  have hDec : ∑ P ∈ J.support, J P • P.divisor = J := by
    simpa only [Finsupp.sum,Prime.divisor,Finsupp.smul_single_one] using Finsupp.sum_single J
  exact hNegative.not_ge (hDec ▸ hSum J.support (fun _ hP => hP))

theorem extremalNegativeExceptionalPrime (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hf : QFactorial X) (hW : QFactorial W)
    (α : CurveClass W) (hα : Extremal a.f α) :
    ∃ P : Prime W, Exceptional a P ∧ α P.divisor < 0 :=
  negativeExceptionalPrime a hx hw hf hW α hα.1 hα.2.1

end BCHM.Session4.ExceptionalAmple
end
