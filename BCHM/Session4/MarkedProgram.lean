module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.MarkedStart
public import BCHM.Session4.ExRunRecursion
public import BCHM.Session4.ExRayWall
public import BCHM.Session4.ExFloorFlip
public import BCHM.Session4.Strict
import BCHM.Session5.MovContractions
import BCHM.Session4.ExDimension

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Marked
open BPF Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem State.range (S : State X) (hd : InScope p X) : InScope p S.s.X :=
  ⟨hd.1,by rw [dimensionOfModification S.a]; exact hd.2⟩

/-- At a non-nef stage, the exceptional polarization makes every negative
ray a floor ray and thus permits the next birational step. -/
theorem State.step (S : State X) (hp : p.Prime) (hd : InScope p X)
    (hx : IsNormal X.S) (hf : QFactorial X) (hn : ¬ Nef S.s.π S.s.D) :
    ∃ (u : ℝ) (t : Stage X) (w : Wall S.s t u), 0 < u ∧ u ≤ S.upper ∧
      w.FloorNegative ∧ Nef t.π (t.D+u • t.C) := by
  refine nextFloorWall hp S.s (S.range hd) _ S.pos S.lc S.nef hn ?_
    (fun Z f hc hs hr ha E he hneg =>
      primeFloorFlipInput hp X S.s Z f (S.range hd) hc hs hr ha E he hneg)
  · intro α hα _
    obtain ⟨E,hE,hneg⟩ := ExceptionalAmple.extremalNegativeExceptionalPrime S.a hx
      S.s.pair.1.2.1.1 hf S.s.fac α (by rwa [S.overBase])
    exact ⟨E,S.exc E hE,hneg⟩

abbrev Bad (X : Variety k) := {S : State X // ¬ ConnectedOver S.s.π (support (mark S.err))}

theorem terminate (hp : p.Prime) (hd : InScope p X) (hx : IsNormal X.S) (hf : QFactorial X)
    (anti : ∀ (S : State X), Contraction S.s.π → QCartier (mark S.err) →
      0 ≤ mark S.err → Nef S.s.π (-(mark S.err)) →
      ConnectedOver S.s.π (support (mark S.err)))
    (fac : ∀ {s t : Stage X} {u : ℝ} (w : Wall s t u), InScope p s.X →
      ¬ Small w.f → QFactorial w.Z)
    (conn : ∀ {s t : Stage X} {u : ℝ} (w : Wall s t u), InScope p s.X →
      ∀ G : Divisor s.X, Dlt s.K G → RationalDiv G → QCartier (Floor G) →
      Ample w.f.f (-(s.K+G)) → ConnectedOver w.f.f (FloorLocus G))
    (S₀ : State X) (control : S₀.Control) :
    ConnectedOver S₀.s.π (support (mark S₀.err)) := by
  by_contra hfail
  refine noFloorSuccessors hp (fun S : Bad X => S.val.s) (fun S => S.val.upper)
    ⟨S₀,hfail⟩ (S₀.range hd) ⟨S₀.Ceff,control.1⟩ control.2 ?_
  rintro ⟨S,hbad⟩
  have hrat := rational S.rat
  have hn : ¬ Nef S.s.π S.s.D := by
    intro h
    have hc : Contraction S.s.π := S.overBase ▸ NV.contractionOfModification S.a hx
    exact hbad (anti S hc (Session5.qcOfRat S.s.fac hrat) le_sup_right (S.endpoint hx h))
  obtain ⟨u,t,w,hu,hle,hw,ht⟩ := S.step hp hd hx hf hn
  obtain ⟨T,hTs,hTu,M,hM,hcT⟩ := S.transport w hu hle ht
  have hmark (E : Prime S.s.X) (he : E ∈ (mark S.err).support) : S.s.B E = 1 :=
    S.marked E ((neg_iff _ E).mp (Finsupp.mem_support_iff.mp he))
  obtain ⟨G,hG,hr,hq,ha,heq⟩ :=
    markedBoundary w ⟨S.s.pair.1.1,S.s.pair.1.2.bound⟩ (mark S.err) hmark
  have hc : ConnectedOver w.f.f (support (mark S.err)) := by
    rw [← heq]
    exact conn w (S.range hd) G hG hr hq ha
  have hb : ¬ ConnectedOver T.s.π (support (mark T.err)) := by
    intro hy
    refine hbad (markedBackward w (fac w (S.range hd)) (S.err ⊔ 0) (mark S.err) M
      le_sup_right le_sup_right hrat ?_ hM ?_ hc (hcT.mp hy))
    · intro E hE
      rw [Finsupp.sup_apply,Finsupp.zero_apply]
      exact max_eq_right (((neg_iff _ E).mp hE).le)
    · intro C hv
      have hv' : C.Vertical S.s.π := by
        intro x y
        rw [← w.left]
        exact congrArg w.q (hv x y)
      rw [parts]
      exact degree_eq S.s.pair.1.2.1.1 (realCartierOfFactorial S.s.fac _)
        (realCartierOfFactorial S.s.fac _) S.num hv'
  refine ⟨⟨T,hb⟩,?_,?_,?_⟩
  · exact T.pos
  · exact hTu.le.trans hle
  · change ∃ w : Wall S.s T.s T.upper, w.FloorNegative
    rw [hTs,hTu]
    exact ⟨w,hw⟩

theorem prepare (hp : p.Prime) {K : Divisor X} (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (a : Modification W X) (hr : Resolves a B)
    (K' B' : Divisor W) (hK : IsCanonical K') (hpush : PushesTo a K' K)
    (h : PullsTo a (K+B) (K'+B')) :
    ∃ S : State X, S.Control ∧
      (ConnectedOver S.s.π (support (mark S.err)) ↔ ConnectedOver a.f (NonKltSet B')) := by
  obtain ⟨D,G,hrat,hd,hs,hp',ht⟩ := strictPerturbation hx hk B he a hr.1 K' B' hK hpush h
  have hr' : Resolves a D := by
    have heq : support D = support B := by simp only [support,hs]
    unfold Resolves
    rw [heq]
    exact hr
  have heq : NonKltSet B' = NonKltSet G := by
    have he (E : Prime W) : 1 ≤ B' E ↔ 1 ≤ G E :=
      (ht E).1.trans (lt_iff_le_and_ne.trans
        (and_iff_left (Ne.symm (ht E).2)))
    simp only [NonKltSet,he]
  rw [heq]
  exact initial hp hx hk D hd hrat a hr' K' G hK hpush hp' (fun E => (ht E).2)

end BCHM.Session4.Marked
end
