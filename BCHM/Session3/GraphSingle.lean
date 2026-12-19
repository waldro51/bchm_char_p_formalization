module
public import BCHM.Session3.GraphSlope
public import BCHM.Session3.GraphCut
public import BCHM.Session3.FailedComponent
public import BCHM.Session3.ZeroShift
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Module
import BCHM.Session3.AmpleModels

/-! The single floor at the end of a pencil sequence produces a bare
failed chart after restriction by the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3.Open Session3.Glue Session3.Zero Session5 Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y M V W : Variety k}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}

theorem Slope.negative {K : Divisor Y} {P : Prime Y} {q : ℚ} (h : Slope K P 0 q)
    (b : Modification Y V) (hf : QFactorial Y) (hp : Plt K P.divisor)
    (hs : Small b) (hc : Contraction b.f) (hr : RankOne b.f)
    (hn : Ample b.f (-P.divisor)) : NegativeFloor b K P 0 := by
  have hq : 0 < (q:ℝ) := Rat.cast_pos.mpr h.1
  obtain ⟨_,m,hm,t,ht⟩ := h
  have hpr : QPrincipal (K + P.divisor + 0 - (q:ℝ) • P.divisor) := ⟨m,t,hm,ht⟩
  refine ⟨hf,by simpa using hp,fun _ => ⟨0,by simp⟩,rfl,fun _ => zero_lt_one,hs,hc,hr,hn,?_⟩
  apply qprincipal_ample b.f b.projective hp.1.2.1.1 hf (scale hn hq)
  have he : -(K + P.divisor + 0) - (q:ℝ) • (-P.divisor) =
      ((-1 : ℚ):ℝ) • (K + P.divisor + 0 - (q:ℝ) • P.divisor) := by
    push_cast
    module
  rw [he]
  exact qprincipal_scale hpr (-1)

theorem Slope.failure {K : Divisor Y} {P : Prime Y} {q : ℚ} (h : Slope K P 0 q)
    (b : Modification Y V) (hb : NegativeFloor b K P 0)
    (hn : ∀ G : Divisor V, PushesTo b P.divisor G → ¬Model G) :
    ∃ x : V.S, FailsAt b K P.divisor x := by
  have hy := hb.2.1.1.2.1.1
  have hk := hb.2.1.1.2.1.2.1
  have hv := hb.2.2.2.2.2.2.1.2.1
  apply failure_point b K _ hy hb.1 hk (rat_prime P) hv
  intro hflip
  obtain ⟨G,_,hg⟩ := push_prime b hv hb.2.2.2.2.2.1 P
  obtain ⟨hq,m,hm,t,ht⟩ := h
  rw [add_zero] at ht
  exact hn G hg (floor_model b hy hv hb.1 hg (ratAdd (ratOfCanonical hk) (rat_prime P))
    (Rat.cast_pos.mpr hq) ⟨m,t,hm,ht⟩ hflip)

set_option maxHeartbeats 800000 in
/-- The relative field identification of a single-floor open and its
chart orders. The extension to M is used only to compute divisorial orders. -/
theorem single_chart_at (hw : IsNormal W.S) (a : Modification X W)
    (D : Prime W) (F : Finset X.F) (b : Modification Y V) (hv : IsAffine V.S)
    (K : Divisor Y) (P : Prime Y) (q : ℚ) (hs : Slope K P 0 q) (hb : NegativeFloor b K P 0)
    (x : V.S) (hx : FailsAt b K P.divisor x) (keep : W.S → Prop)
    (r : V.S ⟶ W.S) [IsDominant r] (d : Modification M W) (hm : IsNormal M.S)
    (i : Y.S ⟶ M.S) [IsOpenImmersion i] (hi : i ≫ M.toSpec = Y.toSpec)
    (he : i ≫ d.f = b.f ≫ r)
    (ho : ∀ Q : Prime Y, Q ≠ P → Order.coheight (d.f (i Q.val)) = 1)
    (hD : ∀ Q : Prime Y, d.f (i Q.val) ≠ D.val)
    [IsDominant i]
    (extra : {U : Variety k} → Divisor U → Prime U → (X.F ≃+* U.F) → Prop)
    (hextra : ∀ j : M.F ≃+* Y.F, (∀ t, j t = dominantFunctionFieldMap i t) →
      extra K P ((a.pull.symm.trans d.pull).trans j))
    (hF : ∀ t ∈ F, ∀ Q : Prime Y, 0 ≤ ord (prime i Q) (d.pull (a.pull.symm t))) :
    keep (r x) → ∃ (Z : Chart X) (x : Z.W.S) (π : Z.W.S ⟶ W.S) (_ : IsDominant π),
      FailsAt Z.a Z.K Z.S.divisor x ∧ keep (π x) ∧
      π ≫ W.toSpec = Z.W.toSpec ∧ OrdinaryOrders a D Z ∧ (F : Set X.F) ⊆ Z.A ∧
      extra Z.K Z.S Z.ι ∧ ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap π t := by
  intro hkeep
  have hy := hb.2.1.1.2.1.1
  have ht := hb.2.2.2.2.2.2.1.2.1
  let E : Prime V := ⟨_,hb.2.2.2.2.2.1 P⟩
  have := V.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace V.toSpec
  obtain ⟨w,hw',hc⟩ := nonempty_inter_closedPoints
    (show E.locus.Nonempty from ⟨E.val,subset_closure rfl⟩) isClosed_closure.isLocallyClosed
  have := dominant i
  let j := RingEquiv.ofBijective _ (open_bijective i)
  let e := (a.pull.symm.trans d.pull).trans j
  have hconst (c : k) : e (scalar X c) = scalar Y c := by
    have heq : a.pull.symm (scalar X c) = scalar W c := a.pull.symm_apply_eq.mpr
      (a.pull_constants c).symm
    change j (d.pull (a.pull.symm (scalar X c))) = _
    rw [heq]
    exact (congrArg j (d.pull_constants c)).trans (constants i hi c)
  let Z : Chart X := ⟨Y,V,b,hv,K,P,hb,q,hs,E,rfl,e,hconst,w,hc,hw'⟩
  have ord_eq (Q : Prime V) (R : Prime Y) (hR : b.f R.val = Q.val) (t : X.F) :
      ord Q (b.pull.symm (e t)) = ord (prime i R) (d.pull (a.pull.symm t)) := by
    rw [← b.ord_pull ht hy R Q hR,RingEquiv.apply_symm_apply]
    exact ord_dominantFunctionFieldMap_of_isOpenImmersion i _ _
  have hπ : r ≫ W.toSpec = V.toSpec := by
    have := Session3.Models.epi_modification b
    apply (cancel_epi b.f).mp
    rw [← Category.assoc,← he,Category.assoc,d.projective.2,hi,b.projective.2]
  refine ⟨Z,x,r,inferInstance,hx,hkeep,hπ,?_,?_,hextra j (fun _ => rfl),?_⟩
  · intro Q hQ
    obtain ⟨R,hR⟩ := (b.primeOver ht Q).exists
    have hne : R ≠ P := fun eq => hQ (Subtype.ext (hR.symm.trans
      (congrArg (fun H : Prime Y => b.f H.val) eq)))
    let T : Prime W := ⟨_,ho R hne⟩
    exact ⟨T,fun h => hD R (congrArg Subtype.val h),fun t =>
      (ord_eq Q R hR t).trans (d.ord_pull hw hm _ T rfl _)⟩
  · intro t ht'
    right
    intro Q _
    obtain ⟨R,hR⟩ := (b.primeOver ht Q).exists
    simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
    exact (hF t ht' R).trans_eq (ord_eq Q R hR t).symm
  · intro t
    change b.pull.symm (j (d.pull (a.pull.symm (a.pull t)))) = _
    rw [RingEquiv.symm_apply_apply]
    apply b.pull.symm_apply_eq.mpr
    have : IsDominant b.f := ⟨(Resolution.surjective b).denseRange⟩
    have : IsDominant d.f := ⟨(Resolution.surjective d).denseRange⟩
    change dominantFunctionFieldMap i (d.pull t) = _
    rw [← pull_eq,← pull_eq]
    change ((dominantFunctionFieldMap i).comp (dominantFunctionFieldMap d.f)) t =
      ((dominantFunctionFieldMap b.f).comp (dominantFunctionFieldMap r)) t
    rw [← dominantFunctionFieldMap_comp,← dominantFunctionFieldMap_comp]
    congr 2

theorem single_chart_with (hw : IsNormal W.S) (a : Modification X W)
    (D : Prime W) (F : Finset X.F) (b : Modification Y V) (hv : IsAffine V.S)
    (K : Divisor Y) (P : Prime Y) (q : ℚ) (hs : Slope K P 0 q) (hb : NegativeFloor b K P 0)
    (hn : ∀ G : Divisor V, PushesTo b P.divisor G → ¬Model G)
    (r : V.S ⟶ W.S) [IsDominant r] (d : Modification M W) (hm : IsNormal M.S)
    (i : Y.S ⟶ M.S) [IsOpenImmersion i] (hi : i ≫ M.toSpec = Y.toSpec)
    (he : i ≫ d.f = b.f ≫ r)
    (ho : ∀ Q : Prime Y, Q ≠ P → Order.coheight (d.f (i Q.val)) = 1)
    (hD : ∀ Q : Prime Y, d.f (i Q.val) ≠ D.val)
    [IsDominant i]
    (extra : {U : Variety k} → Divisor U → Prime U → (X.F ≃+* U.F) → Prop)
    (hextra : ∀ j : M.F ≃+* Y.F, (∀ t, j t = dominantFunctionFieldMap i t) →
      extra K P ((a.pull.symm.trans d.pull).trans j))
    (hF : ∀ t ∈ F, ∀ Q : Prime Y, 0 ≤ ord (prime i Q) (d.pull (a.pull.symm t))) :
    ∃ (Z : Chart X) (x : Z.W.S) (π : Z.W.S ⟶ W.S) (_ : IsDominant π),
      FailsAt Z.a Z.K Z.S.divisor x ∧ OrdinaryOrders a D Z ∧ (F : Set X.F) ⊆ Z.A ∧
      extra Z.K Z.S Z.ι ∧ ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap π t := by
  obtain ⟨x,hx⟩ := hs.failure b hb hn
  obtain ⟨Z,y,π,hπ,hy,_,_,hord,hreg,hmore,hfield⟩ :=
    single_chart_at hw a D F b hv K P q hs hb x hx (fun _ => True)
      r d hm i hi he ho hD extra hextra hF trivial
  exact ⟨Z,y,π,hπ,hy,hord,hreg,hmore,hfield⟩

theorem single_chart (hw : IsNormal W.S) (a : Modification X W)
    (D : Prime W) (F : Finset X.F) (b : Modification Y V) (hv : IsAffine V.S)
    (K : Divisor Y) (P : Prime Y) (q : ℚ) (hs : Slope K P 0 q) (hb : NegativeFloor b K P 0)
    (hn : ∀ G : Divisor V, PushesTo b P.divisor G → ¬Model G)
    (r : V.S ⟶ W.S) [IsDominant r] (d : Modification M W) (hm : IsNormal M.S)
    (i : Y.S ⟶ M.S) [IsOpenImmersion i] (hi : i ≫ M.toSpec = Y.toSpec)
    (he : i ≫ d.f = b.f ≫ r)
    (ho : ∀ Q : Prime Y, Q ≠ P → Order.coheight (d.f (i Q.val)) = 1)
    (hD : ∀ Q : Prime Y, d.f (i Q.val) ≠ D.val)
    (hF : ∀ t ∈ F, ∀ Q : Prime Y, 0 ≤ ord (prime i Q) (d.pull (a.pull.symm t))) :
    ∃ (Z : Chart X) (x : Z.W.S) (π : Z.W.S ⟶ W.S) (_ : IsDominant π),
      FailsAt Z.a Z.K Z.S.divisor x ∧ OrdinaryOrders a D Z ∧ (F : Set X.F) ⊆ Z.A ∧
      ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap π t := by
  have := dominant i
  obtain ⟨Z,x,π,hπ,hx,ho',hA,_,he'⟩ := single_chart_with hw a D F b hv K P q hs hb hn
    r d hm i hi he ho hD (fun {_} _ _ _ => True) (fun _ _ => trivial) hF
  exact ⟨Z,x,π,hπ,hx,ho',hA,he'⟩

end BCHM.Graphs
end
