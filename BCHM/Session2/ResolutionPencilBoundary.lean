module

public import BCHM.Session2.ResolutionPencilRegular
public import BCHM.Session2.ResolutionFanBoundary
import BCHM.Session2.Coefficients
import BCHM.Session1.Linear
import BCHM.Session3.GStepsSupport
public import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Removing a positive amount from both strict transforms
puts every remaining zero centre over the old dlt open, away from
the two strict transforms. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.PencilBlowup

open FanBlowup
variable {k : Type u} [Field k] {X Y W Z : Variety k}
    {a : Modification Y X} {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}


variable {B : Pencil J} {S A : Prime B.Y} {K G : Divisor B.Y}

structure Data (B : Pencil J) (S A : Prime B.Y) (K G : Divisor B.Y) : Prop where
  blown : Blown J B.r
  factorial : QFactorial B.Y
  hs : B.r.f S.val = D.S.val
  ha : B.r.f A.val = D.A.val
  hs' : PullsTo B.r D.S.divisor (S.divisor+J.a • B.E.divisor)
  ha' : PullsTo B.r D.A.divisor (A.divisor+J.b • B.E.divisor)
  lc : LC K G
  pushK : PushesTo B.r K D.K
  pushG : PushesTo B.r G (D.S.divisor+D.A.divisor+D.B)
  pull : PullsTo B.r (D.K+(D.S.divisor+D.A.divisor+D.B)) (K+G)
  coeff : G B.E = 1

theorem Data.distinct (h : Data B S A K G) : S ≠ A := by
  rintro rfl
  exact D.distinct (Subtype.ext (h.hs.symm.trans h.ha))

theorem Data.axes (h : Data B S A K G) {P : Prime B.Y} {Q : Prime X}
    (e : B.r.f P.val = Q.val) :
    (S.divisor+A.divisor) P = (D.S.divisor+D.A.divisor) Q := by
  have hx := D.dlt.1.2.1.1
  have iff_axis {T : Prime B.Y} {U : Prime X} (ht : B.r.f T.val = U.val) :
      T = P ↔ U = Q := by
    refine ⟨fun ee => Subtype.ext (ht.symm.trans (ee.symm ▸ e)),fun ee => ?_⟩
    exact (B.r.primeOver hx U).unique ht (e.trans (congrArg Subtype.val ee.symm))
  simp only [Finsupp.add_apply,Prime.divisor,Finsupp.single_apply,iff_axis h.hs,iff_axis h.ha]

theorem Data.delta (h : Data B S A K G) :
    ∃ Δ : Divisor B.Y, PushesTo B.r Δ D.B ∧ Δ B.E = 0 ∧
      G = S.divisor + A.divisor + B.E.divisor + Δ := by
  let H := S.divisor + A.divisor + B.E.divisor
  refine ⟨G-H,?_,?_,(add_sub_cancel ..).symm⟩
  · intro Q P e
    have he : B.E ≠ P := fun r => exception B (by rw [r,e,Q.property])
    rw [Finsupp.sub_apply,h.pushG Q P e,show H = _ from rfl,Finsupp.add_apply _ B.E.divisor,
      h.axes e,Finsupp.add_apply _ D.B,show B.E.divisor P = 0 by simp [Prime.divisor,he]]
    simp
  simp [H,h.coeff,Prime.divisor,different h.hs,different h.ha]

theorem Data.coefficients (h : Data B S A K G) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    let R := G - δ • (S.divisor+A.divisor)
    0 ≤ R ∧ R ≤ G ∧ ∀ P, P ≠ B.E → R P < 1 := by
  let H := S.divisor+A.divisor
  let R := G - δ • H
  have hc : R ≤ G := sub_le_self _ (smul_nonneg hd.le (add_nonneg (primeEffective _) (primeEffective _)))
  have hlo (P : Prime B.Y) (hp : P ≠ B.E) : 0 ≤ R P ∧ R P < 1 := by
    have hh : Order.coheight (B.r.f P.val) = 1 :=
      by_contra fun hn => hp (h.blown.unique B.exceptional hn)
    let Q : Prime X := ⟨_,hh⟩
    have he : R P = (D.S.divisor+D.A.divisor) Q + D.B Q -
        δ * ((D.S.divisor+D.A.divisor) Q) := by
      rw [show R = G-δ • (S.divisor+A.divisor) from rfl,Finsupp.sub_apply,
        Finsupp.smul_apply,h.axes (P := P) (Q := Q) rfl,h.pushG Q P rfl,Finsupp.add_apply _ D.B,
        smul_eq_mul]
    rw [he]
    by_cases hs : D.S = Q
    · rw [← hs,D.floor.2.1]
      simp [Prime.divisor,D.distinct.symm]
      constructor <;> linarith
    by_cases ha : D.A = Q
    · rw [← ha,D.floor.2.2.1]
      simp [Prime.divisor,D.distinct]
      constructor <;> linarith
    simpa [Prime.divisor,hs,ha] using And.intro (D.floor.1 Q) (D.floor.2.2.2 Q)
  refine ⟨fun P => ?_,hc,fun P hp => (hlo P hp).2⟩
  by_cases hp : P = B.E
  · simp [hp,h.coeff,Prime.divisor,different h.hs,different h.ha]
  exact (hlo P hp).1

theorem support_axes (S A : Prime Y) : support (S.divisor + A.divisor) = S.locus ∪ A.locus := by
  ext y
  simp only [support,Set.mem_iUnion,exists_prop,Finsupp.mem_support_iff,Finsupp.add_apply]
  constructor
  · rintro ⟨P,hP,h⟩
    by_cases he : S = P
    · exact Or.inl (he.symm ▸ h)
    by_cases he' : A = P
    · exact Or.inr (he'.symm ▸ h)
    exact (hP (by simp [Prime.divisor,he,he'])).elim
  rintro (h|h)
  · exact ⟨S,(add_pos_of_pos_of_nonneg (by simp [Prime.divisor]) (primeEffective A S)).ne',h⟩
  exact ⟨A,(add_pos_of_nonneg_of_pos (primeEffective S A) (by simp [Prime.divisor])).ne',h⟩

theorem Data.place [IsAlgClosed k] (h : Data B S A K G) {δ : ℝ} (hd : 0 < δ)
    (T : Variety k) (ht : IsNormal T.S) (g : Modification T B.Y) (P : Prime T) :
    ∃ d, LogDiscrepancy g K (G - δ • (S.divisor+A.divisor)) P d ∧ 0 ≤ d ∧
      (d = 0 → LogDiscrepancy (Session4.composeModification g B.r) D.K
        (D.S.divisor+D.A.divisor+D.B) P 0 ∧ g.f P.val ∉ S.locus ∪ A.locus) := by
  let H := S.divisor+A.divisor
  have hH : 0 ≤ H := add_nonneg (primeEffective _) (primeEffective _)
  have hint : IntegralDiv H := by
    intro Q
    obtain ⟨m,hm⟩ := primeIntegral S Q
    obtain ⟨n,hn⟩ := primeIntegral A Q
    exact ⟨m+n,by rw [show H = _ from rfl,Finsupp.add_apply,hm,hn,Int.cast_add]⟩
  obtain ⟨F,hF,_⟩ := pullbackExists B.gx.1 ht g H (realCartierOfFactorial h.factorial _)
  obtain ⟨d,hd',hp⟩ := h.lc.2.2 T ht g P
  have hp' := (hF P).nonneg B.gx.1 hH
  refine ⟨d+δ*F P,?_,add_nonneg hp (mul_nonneg hd.le hp'),?_⟩
  · obtain ⟨L,hL,hpk,hc⟩ := hd'
    refine ⟨L,hL,hpk,?_⟩
    have hh := hc.add_smul (hF P) (-δ)
    rw [neg_smul,← sub_eq_add_neg,add_sub_assoc,neg_mul,← sub_eq_add_neg,sub_sub] at hh
    exact hh
  intro hzero
  have hd0 : d = 0 := by linarith only [hp,hzero,mul_nonneg hd.le hp']
  subst d
  refine ⟨(crepantDiscrepancy B.r g (Session4.composeModification g B.r) rfl ht _ _ _ _ D.dlt.1.2.1 h.lc.2.1
    h.pushK h.pull P 0).mp hd',fun hbad => ?_⟩
  have he : P.val ∈ support F := by
    rw [Graphs.pull_support_eq B.gx.1 ht (h.factorial H hint) hH hF,support_axes]
    exact hbad
  obtain ⟨Q,hQ,hq⟩ := Set.mem_iUnion₂.mp he
  obtain rfl := samePrime (E := P) (P := Q) (specializes_iff_mem_closure.mpr hq)
  exact (add_pos_of_nonneg_of_pos le_rfl
    (mul_pos hd (hp'.lt_of_ne (Finsupp.mem_support_iff.mp hQ).symm))).ne' hzero

end BCHM.Comparison.PencilBlowup
end
end

