module

public import BCHM.Session5.MovNef
import Mathlib.Tactic.Linarith

/-! Nef comparison with the pullback of a trace on another model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

/-- A divisor nef over the target is bounded above by the pullback of any
real Cartier upper bound for its pushforward. -/
theorem boundByPullback [IsAlgClosed k] (b : Modification W Y) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) {D : Divisor Y} {L F G : Divisor W} (hd : RCartier D)
    (hp : PullsTo b D G) (hl : Nef b.f L) (hle : L ≤ F) (hf : PushesTo b F D) : L ≤ G := by
  obtain ⟨G',hp',hg,hg'⟩ := pullbackExists hy hw b D hd
  obtain rfl := equalPulls hy hw hd hp hp'
  obtain ⟨B,hB,-⟩ := pushforwardUnique b hy hw (G-L)
  apply sub_nonneg.mp
  refine negativity b hy hw (G-L) B ?_ hB ?_
  · rw [neg_sub]
    refine (nefCurveCriterion b.f b.projective hw _ (realSub hl.1 hg)).mpr fun C hv => ?_
    have hv' : ∀ x y, (C.f ≫ b.f) x = (C.f ≫ b.f) y := hv
    have h0 : degree C G = 0 := by
      simpa using (degreeRestriction C G hg hw).2 0
        (pullRestricts hy hw hp C.f (restrictsConstant hv' hd))
    have e : degree C (L-G) = degree C L - degree C G := by
      simpa [sub_eq_add_neg] using linearDegree hw C L G (-1) hl.1 hg
    rw [e,h0,sub_zero]
    exact (nefCurveCriterion b.f b.projective hw L hl.1).mp hl C hv
  · intro P
    obtain ⟨E,he⟩ := liftPrime b hy P
    rw [Finsupp.zero_apply, ← hB P E he, Finsupp.sub_apply, hg' P E he, ← hf P E he]
    exact sub_nonneg.mpr (hle E)

/-- Nonpositivity continues to hold on every higher normal model. -/
theorem nonPositiveRefinement (φ : BirationalContraction π) (hx : IsNormal X.S)
    (a : Modification W X) (b : Modification W φ.Y) (hw : IsNormal W.S)
    (v : Modification W φ.W) (hv : v.f ≫ φ.a.f = a.f ∧ v.f ≫ φ.b.f = b.f)
    {D : Divisor X} {G : Divisor φ.Y} {F L : Divisor W}
    (hd : RCartier D) (h : NonPositive φ D G)
    (hf : PullsTo a D F) (hl : PullsTo b G L) : L ≤ F := by
  obtain ⟨A,hA,ha,-⟩ := pullbackExists hx φ.normalW φ.a D hd
  obtain ⟨B,hB,hb,-⟩ := pullbackExists φ.normal φ.normalW φ.b G h.1
  have he : B ≤ A := by
    intro E
    obtain ⟨d,e,h₁,h₂,hle,-⟩ := h.2 E
    rwa [(pullbackCoeffUnique φ.normal φ.normalW φ.b E G h.1).unique (hB E) h₂,
      (pullbackCoeffUnique hx φ.normalW φ.a E D hd).unique (hA E) h₁]
  obtain ⟨P,hP,-,-⟩ := pullbackExists φ.normalW hw v A ha
  obtain ⟨Q,hQ,-,-⟩ := pullbackExists φ.normalW hw v B hb
  obtain rfl := equalPulls hx hw hd hf
    (pullbackComposite φ.a v a hv.1 hx φ.normalW hw D A P hd hA hP)
  obtain rfl := equalPulls φ.normal hw h.1 hl
    (pullbackComposite φ.b v b hv.2 φ.normal φ.normalW hw G B Q h.1 hB hQ)
  apply sub_nonneg.mp
  refine effectivePullback v φ.normalW hw _ _ (realSub ha hb) (sub_nonneg.mpr he) ?_
  simpa [sub_eq_add_neg] using pullbackLinear v A B F L hP hQ (-1)

theorem refinementOverBase (φ : BirationalContraction π)
    (a : Modification W X) (b : Modification W φ.Y) (u : Modification W φ.W)
    (hu : u.f ≫ φ.a.f = a.f ∧ u.f ≫ φ.b.f = b.f) : b.f ≫ φ.ρ = a.f ≫ π := by
  rw [← hu.2, ← hu.1, Category.assoc, Category.assoc, φ.overBase]

/-- The source polarization can only increase on passage to an ample model. -/
theorem polarizationComparison [IsAlgClosed k] (P : LimitProblem π ζ)
    {t : ℝ} (T : PositivePart P t)
    (a : Modification W X) (c : Modification W T.φ.Y) (hw : IsNormal W.S)
    (v : Modification W T.φ.W) (hv : v.f ≫ T.φ.a.f = a.f ∧ v.f ≫ T.φ.b.f = c.f)
    {H Ht : Divisor W} (hh : PullsTo a P.H H) (ht : PullsTo c T.H Ht) : H ≤ Ht := by
  have hn := nefAlong a P.normal hw c.f c.projective π P.projective T.φ.ρ
    (refinementOverBase T.φ a c v hv) P.nefH hh
  exact boundByPullback c T.φ.normal hw (realCartierOfFactorial T.model.1 _) ht hn le_rfl
    (pushTransform T.φ P.normal a c v hv.1 hv.2 T.th hh)

/-- The pullback of a nef positive part at one parameter is bounded by
the linear expression at that same parameter on every other model. -/
theorem perturbationComparison [IsAlgClosed k] (P : LimitProblem π ζ) {s t : ℝ}
    (S : PositivePart P s) (T : PositivePart P t)
    (a : Modification W X) (b : Modification W S.φ.Y) (c : Modification W T.φ.Y)
    (hw : IsNormal W.S) (u : Modification W S.φ.W) (v : Modification W T.φ.W)
    (hu : u.f ≫ S.φ.a.f = a.f ∧ u.f ≫ S.φ.b.f = b.f)
    (hv : v.f ≫ T.φ.a.f = a.f ∧ v.f ≫ T.φ.b.f = c.f)
    {H Ds Dt Hs Ht : Divisor W} (hh : PullsTo a P.H H)
    (hs : PullsTo b S.D Ds ∧ PullsTo b S.H Hs)
    (ht : PullsTo c T.D Dt ∧ PullsTo c T.H Ht) :
    Dt + t • Ht ≤ Ds + t • Hs := by
  have hd := realCartierOfFactorial P.qfact P.D
  obtain ⟨F,hF,-,-⟩ := pullbackExists P.normal hw a P.D hd
  have hp := pullbackLinear c _ _ _ _ ht.1 ht.2 t
  have hle := nonPositiveRefinement T.φ P.normal a c hw v hv
    (realCartierOfFactorial P.qfact _) T.neg.1 (pullbackLinear a _ _ _ _ hF hh t) hp
  have h := (refinementOverBase S.φ a b u hu).trans (refinementOverBase T.φ a c v hv).symm
  have hn := nefAlong c T.φ.normal hw b.f b.projective T.φ.ρ T.φ.projective S.φ.ρ h T.nef hp
  refine boundByPullback b S.φ.normal hw (realCartierOfFactorial S.model.1 _)
    (pullbackLinear b _ _ _ _ hs.1 hs.2 t) hn hle ?_
  intro Q E he
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply,
    pushTransform S.φ P.normal a b u hu.1 hu.2 S.td hF Q E he,
    pushTransform S.φ P.normal a b u hu.1 hu.2 S.th hh Q E he]

theorem secantInequalities {s t : ℝ} (hs : 0 < s) (hlt : s < t)
    {Ds Dt Hs Ht : Divisor W}
    (lo : Ds + s • Hs ≤ Dt + s • Ht) (hi : Dt + t • Ht ≤ Ds + t • Hs) :
    Ht ≤ Hs ∧ Ds + s • Hs + (t-s) • Ht ≤ Dt + t • Ht ∧
      Dt + t • Ht ≤ Ds + s • Hs + (t-s) • Hs ∧ Ds ≤ Dt := by
  have hh : Ht ≤ Hs := by
    intro E
    have h₁ := lo E
    have h₂ := hi E
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h₁ h₂
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith only [h₁,h₂]
  refine ⟨hh, ?_, ?_, ?_⟩
  · refine (add_le_add_left lo _).trans_eq ?_
    rw [add_assoc, ← add_smul, add_sub_cancel]
  · rw [add_assoc, ← add_smul, add_sub_cancel]
    exact hi
  · intro E
    have h₁ := lo E
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left (hh E) hs.le]

end BCHM.NV
