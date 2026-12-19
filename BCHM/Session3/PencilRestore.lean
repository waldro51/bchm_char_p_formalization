module
public import BCHM.Session3.PencilPrepare
public import BCHM.Session3.GraphPerturbation
import BCHM.Session3.GraphSlope
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Restoration of the full boundary at a pencil. A prime whose
coefficient was decreased for the two-floor argument has zero pullback
order at the exceptional divisor. This follows from log canonicity and
the discrepancy computation for the lowered boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Glue Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}
    {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
    {p : ℕ} {B : Divisor X}

theorem restore_order (r : Modification Y X) (hy : IsNormal Y.S) (hf : QFactorial X)
    {K L : Divisor X} (h : LC K B) (hl : L ≤ B) (E : Prime Y)
    (he : LogDiscrepancy r K L E 0) :
    LogDiscrepancy r K B E 0 ∧
    ∀ P : Prime X, L P < B P → PullbackCoeff r P.divisor E 0 := by
  have hx := h.2.1.1
  obtain ⟨M,hm,hmp,hc⟩ := he
  obtain ⟨d,⟨N,hn,hnp,ht⟩,hd⟩ := h.2.2 Y hy r E
  obtain rfl := (canonicalLift r hx hy K h.2.1.2.1).unique ⟨hm,hmp⟩ ⟨hn,hnp⟩
  have hdiff := ht.add_smul hc (-1)
  rw [neg_one_smul,← sub_eq_add_neg,add_sub_add_left_eq_sub,neg_one_mul,sub_zero,
    ← sub_eq_add_neg,sub_right_comm,sub_self,zero_sub] at hdiff
  have hz : d = 0 := le_antisymm (neg_nonneg.mp (hdiff.nonneg hx (sub_nonneg.mpr hl))) hd
  subst d
  refine ⟨⟨M,hm,hmp,ht⟩,fun P hp => ?_⟩
  obtain ⟨A,hA,_⟩ := pullbackExists hx hy r P.divisor (realCartierOfFactorial hf _)
  have hn := (hA E).nonneg hx (primeEffective P)
  have hu : 0 ≤ B-L + -(B P-L P) • P.divisor := by
    intro Q
    by_cases he : P = Q
    · subst Q
      simp [Prime.divisor]
    simpa [Prime.divisor,he] using sub_nonneg.mpr (hl Q)
  have hbound := (hdiff.add_smul (hA E) (-(B P-L P))).nonneg hx hu
  have hzero : A E = 0 := le_antisymm (le_of_not_gt fun hpos => by
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hp)) hpos
    linarith) hn
  exact hzero ▸ hA E

theorem strict_pull (r : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (E : Prime Y) (he : ∀ Q : Prime Y, Exceptional r Q → Q = E)
    (P : Prime X) (Q : Prime Y) (hq : r.f Q.val = P.val) (hne : Q ≠ E)
    (hz : PullbackCoeff r P.divisor E 0) : PullsTo r P.divisor Q.divisor := by
  obtain ⟨A,ha,_,hp⟩ := pullbackExists hx hy r _ (realCartierOfFactorial hf P.divisor)
  have ha' : A = Q.divisor := by
    ext T
    by_cases ht : Exceptional r T
    · have ht' := he T ht
      subst T
      simpa [Prime.divisor,hne] using (ha E).unique hz hx
    let R : Prime X := ⟨r.f T.val,not_not.mp ht⟩
    have heq : P = R ↔ Q = T := by
      constructor
      · intro h
        apply (r.primeOver hx R).unique _ rfl
        exact hq.trans (congrArg Subtype.val h)
      · intro h
        subst T
        exact Subtype.ext hq.symm
    rw [hp R T rfl]
    simp [Prime.divisor,Finsupp.single_apply,heq]
  exact ha' ▸ ha

/-- The polarizing divisor on the new source is rationally equivalent
to the pullback of the first floor. -/
theorem pull_slope (g : Pencil J) (R : Divisor X) (T : Divisor g.Y)
    (h : PullsTo g.r R T) (q : ℚ) (hq : QPrincipal (R-(q:ℝ) • D.S.divisor)) :
    QPrincipal (T-(q:ℝ) • g.P) := by
  have he : QPrincipal (D.S.divisor-C.P) := ⟨1,C.t,one_pos,by simpa using C.divt⟩
  have ht := qprincipal_sum hq (qprincipal_scale he q)
  rw [smul_sub,sub_add_sub_cancel] at ht
  apply qprincipal_pull g.r D.dlt.1.2.1.1 ht
  simpa only [neg_smul,← sub_eq_add_neg] using pullbackLinear g.r _ _ _ _ h g.pull (-(q:ℝ))

structure Full (g : Pencil J) (B : Divisor X) where
  K : Divisor g.Y
  G : Divisor g.Y
  canonical : IsCanonical K
  push : PushesTo g.r K D.K
  pull : PullsTo g.r (D.K+B) (K+G)
  one : G g.E = 1
  strict : ∀ Q : Prime g.Y, Q ≠ g.E → ∃ P : Prime X, g.r.f Q.val = P.val ∧ G Q = B P
  slope : ∃ q : ℚ, 0 < q ∧ QPrincipal (K+G-(q:ℝ) • g.P)
  other : ∀ Q : Prime g.Y, G Q = 1 → Q ≠ g.E →
    g.r.f Q.val ≠ D.S.val → g.r.f Q.val ≠ D.A.val →
      ∃ q : ℚ, 0 < q ∧ QPrincipal (Q.divisor-(q:ℝ) • g.P)

set_option maxHeartbeats 600000 in
theorem full (h : Prepared p D B) (g : Pencil J) (hg : g.Properties) :
    Nonempty (Full g B) := by
  obtain ⟨_,_,_,_,_,_,he,S,A,hS,hA,_,_,_,K,Δ,hk,hkp,_,hΔ,hpull,_⟩ := hg
  have hx := h.data.dlt.1.2.1.1
  have hy := g.gx.1
  have hs : S ≠ g.E := by
    intro e
    have hh := D.S.property
    rw [← hS,e,g.exceptional,C.codim] at hh
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hh
  have ha : A ≠ g.E := by
    intro e
    have hh := D.A.property
    rw [← hA,e,g.exceptional,C.codim] at hh
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hh
  have hlow : LogDiscrepancy g.r D.K (D.S.divisor+D.A.divisor+D.B) g.E 0 := by
    refine ⟨K,hk,hkp,?_⟩
    have hh := hpull g.E
    rw [← add_assoc,← add_assoc]
    simpa only [Finsupp.add_apply,show S.divisor g.E = 0 by simp [Prime.divisor,hs],
      show A.divisor g.E = 0 by simp [Prime.divisor,ha],
      show g.E.divisor g.E = 1 by simp [Prime.divisor],hΔ,add_zero,zero_add,sub_zero,add_comm] using hh
  obtain ⟨⟨L,hl,hlp,hc⟩,hz⟩ := restore_order g.r hy D.factorial h.data.dlt.1 h.below g.E hlow
  obtain rfl := (canonicalLift g.r hx hy D.K h.data.dlt.1.2.1.2.1).unique ⟨hk,hkp⟩ ⟨hl,hlp⟩
  obtain ⟨M,hM,_,hm⟩ := pullbackExists hx hy g.r _ h.data.dlt.1.2.1.2.2
  let G := M-K
  have hp : PullsTo g.r (D.K+B) (K+G) := by rwa [show K+G=M by unfold G;abel]
  have ho (Q : Prime g.Y) (hne : Q ≠ g.E) : ∃ P : Prime X, g.r.f Q.val = P.val ∧ G Q = B P := by
    let P : Prime X := ⟨_,by_contra fun e => hne (he Q e)⟩
    refine ⟨P,rfl,?_⟩
    change (M-K) Q = _
    rw [Finsupp.sub_apply,hm P Q rfl,hkp P Q rfl,Finsupp.add_apply,add_sub_cancel_left]
  refine ⟨⟨K,G,hk,hkp,hp,?_,ho,?_,?_⟩⟩
  · have H := (hM g.E).unique hc hx
    change (M-K) g.E = _
    rw [Finsupp.sub_apply,H]
    ring
  · obtain ⟨q,hq,hq'⟩ := h.adj
    exact ⟨q,hq,pull_slope g _ _ hp q hq'⟩
  · intro Q hQ hne h₁ h₂
    obtain ⟨P,hP,hB⟩ := ho Q hne
    have hp : B P = 1 := hB.symm.trans hQ
    have hsp : D.S ≠ P := fun e => h₁ (hP.trans (congrArg Subtype.val e.symm))
    have hap : D.A ≠ P := fun e => h₂ (hP.trans (congrArg Subtype.val e.symm))
    have hlt : (D.S.divisor+D.A.divisor+D.B) P < B P := by
      simpa [Prime.divisor,hsp,hap,hp] using D.floor.2.2.2 P
    obtain ⟨q,hq,hh⟩ := h.mult P hp
    exact ⟨q,hq,pull_slope g _ _ (strict_pull g.r hx hy D.factorial g.E he P Q hP hne (hz P hlt)) q hh⟩

end BCHM.Graphs.Reduction
end
