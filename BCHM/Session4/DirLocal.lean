module

public import BCHM.DirectedSteps
import BCHM.Session4.Mobile
import BCHM.Session4.Lengths
import BCHM.Session5.DesRestriction
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Convexity and perturbation of big klt boundaries. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem klt_convex [IsAlgClosed k] (hf : QFactorial X) (K : Divisor X) :
    Convex ℝ {B | KltPair K B} := by
  intro B hB C hC s t hs ht he
  change KltPair K B at hB
  change KltPair K C at hC
  refine ⟨⟨hB.1.1,hB.1.2.1,realCartierOfFactorial hf _⟩,
    add_nonneg (smul_nonneg hs hB.2.1) (smul_nonneg ht hC.2.1),?_⟩
  intro W hw a
  obtain ⟨L,hl,hp,h₁⟩ := hB.2.2 W hw a
  obtain ⟨M,hm,hq,h₂⟩ := hC.2.2 W hw a
  have hm' := (canonicalLift a hB.1.1 hw K hB.1.2.1).unique ⟨hm,hq⟩ ⟨hl,hp⟩
  subst M
  refine ⟨L,hl,hp,fun F => ?_⟩
  obtain ⟨x,hx,hx'⟩ := h₁ F
  obtain ⟨y,hy,hy'⟩ := h₂ F
  refine ⟨s*x+t*y, ?_, ?_⟩
  · have h := ((NV.pullsZero a F).add_smul hx s).add_smul hy t
    have hke : s • K + t • K = K := by rw [← add_smul,he,one_smul]
    simpa only [Finsupp.zero_apply,zero_add,smul_add,add_add_add_comm (s • K) (s • B),
      hke] using h
  · rcases hs.eq_or_lt with h|h
    · subst s
      simpa [show t = 1 by linarith] using hy'
    · nlinarith only [mul_lt_mul_of_pos_left hx' h, mul_le_mul_of_nonneg_left hy'.le ht,
        congrArg (fun z : ℝ => z * (1 + L F)) he]

theorem big_convex [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    Convex ℝ {B | Big π B} := by
  rintro B ⟨A,ha,hA⟩ C ⟨D,hd,hD⟩ s t hs ht he
  refine ⟨s • A + t • D, ?_, add_le_add (smul_le_smul_of_nonneg_left hA hs)
    (smul_le_smul_of_nonneg_left hD ht)⟩
  rcases hs.eq_or_lt with h|h
  · subst s
    simpa [show t = 1 by linarith] using hd
  rcases ht.eq_or_lt with h'|h'
  · subst t
    simpa [show s = 1 by linarith] using ha
  have hs' := Session4.ampleScale ha h
  have ht' := Session4.ampleScale hd h'
  have h₁ := ampleReal hs'
  have h₂ := ampleReal ht'
  apply (ampleConeCriterion π hπ hx _ (realAdd h₁ h₂)).mpr
  intro α hα hne
  have hsα := (ampleConeCriterion _ hπ hx _ h₁).mp hs' α hα hne
  have htα := (ampleConeCriterion _ hπ hx _ h₂).mp ht' α hα hne
  have hlin := cone_linear hx h₁ h₂ 1 hα
  rw [one_smul, one_mul] at hlin
  rw [hlin]
  exact add_pos hsα htα

end BCHM.Directed
end
