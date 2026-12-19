module

public import BCHM.Session5.MovPartBound
import BCHM.Session5.NullResolutionCurve
import BCHM.Session5.MovGeneral
import BCHM.Session5.MovStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive limit on each curve through a very general point of
the quotient. A multisection through a flat point detects the curve
upstairs. If its moving degrees tended to zero, the quotient would
contract the original curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit.Series
open Session1 MovingJet
variable {k : Type u} [Field k] {X W U Z V : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} {D : FreeLimit S Q}

lemma generalIso (a : Modification W X) :
    VeryGeneral W fun x => IsoAt a.f (a.f x) := by
  obtain ⟨O,ho,hi⟩ := Resolution.iso_generic a
  exact ((VeryGeneral.ofOpen O ⟨_,ho⟩).pull a.f a.projective.2
    (Resolution.surjective a).denseRange).imp fun x hx => ⟨O,hx,hi⟩

lemma nonconstant (a : Modification W X) {x : W.S} (hx : IsoAt a.f (a.f x))
    (C : Curve W) (hc : Meets C x) : ∃ p q, (C.f ≫ a.f) p ≠ (C.f ≫ a.f) q := by
  obtain ⟨u,rfl⟩ := hc
  by_contra! h
  obtain ⟨p,q,hne⟩ := C.nonconstant
  exact hne ((NR.pointUnique hx (h p u)).trans (NR.pointUnique hx (h q u)).symm)

lemma uniformLower (C : Curve X) (hv : C.Vertical π) (hn : ¬ NullCurve S.total C)
    (d : ℕ → ℝ) (hd : ∀ i, GraphDegree (S.total i) C (d i) ∧ 0 ≤ d i)
    (ha : Antitone d) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ d i := by
  by_contra! h
  refine hn ⟨hv,d,fun i => (hd i).1,tendsto_order.2
    ⟨fun x hx => Eventually.of_forall fun i => hx.trans_le (hd i).2,?_⟩⟩
  intro y hy
  obtain ⟨i,hi⟩ := h y hy
  exact (eventually_ge_atTop i).mono fun j hj => (ha hj).trans_lt hi

lemma lowerEstimate {d ε z t u v : ℝ} (hd : 0 < d)
    (h : ε ≤ d * z - t * (d * u) + t * v) (ht : t * (v - d*u) < ε/2) :
    ε / 2 / d ≤ z := by
  rw [div_le_iff₀ hd]
  linarith only [h,ht]

variable [IsAlgClosed k] [Uncountable k]

theorem positive (J : D.Series) (M : ∀ j, J.Model j) (hq : NullQuotient S.total Q) :
    VeryGeneral D.V fun x => ∀ C : Curve D.V, C.Vertical D.base → Meets C x →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∃ e, GraphDegree (polar (M j)) C e ∧ δ ≤ e := by
  have hs := ((totalSequence S).inter hq.2.2.2).pull D.a.f D.a.projective.2
    (Resolution.surjective D.a).denseRange
  have hm := veryGeneralMultisection D.g D.contraction
  have hb := VeryGeneral.forallNat _ fun j => J.degreeBound j (M j)
  have hg := VeryGeneral.forallNat _ fun j => veryGeneralDegree (baseProjective D) (polar (M j))
  have hp := (((generalIso D.a).inter hs).inter (hm.inter hb)).push D.g
    D.contraction.1.2 D.contraction.2.2.1.denseRange
  refine (hp.inter ((generalIso D.b).inter hg)).imp ?_
  rintro v ⟨⟨x,-,rfl,⟨ha,hseq,hnull⟩,hm,hb⟩,hiso,hg⟩ C hv hc
  obtain ⟨A,u,hA,-,hi,hsu,hu⟩ := hm C hc
  have hn := nonconstant D.a ha A hA
  have he : D.g ≫ D.base = D.a.f ≫ π := by
    rw [base,← Category.assoc]
    exact NullResolution.overBase Q D.a _ D.resolves
  have hv' : A.Vertical (D.a.f ≫ π) := by
    rw [← he]
    intro p q
    change D.base ((A.f ≫ D.g) p) = D.base ((A.f ≫ D.g) q)
    rw [← hu]
    exact hv _ _
  have hx : Meets (postCurve D.a A hn) (D.a.f x) := by
    obtain ⟨p,hp⟩ := hA
    exact ⟨p,congrArg D.a.f hp⟩
  obtain ⟨y,hy,hy'⟩ := hseq (postCurve D.a A hn) hx hv'
  have hn' : ¬ NullCurve S.total (postCurve D.a A hn) := by
    intro h
    have hc' := hnull (postCurve D.a A hn) hx h
    obtain ⟨p,q,hne⟩ := nonconstant D.b hiso C hc
    obtain ⟨p,rfl⟩ := hsu p
    obtain ⟨q,rfl⟩ := hsu q
    apply hne
    change D.b.f ((u ≫ C.f) p) = D.b.f ((u ≫ C.f) q)
    rw [hu]
    exact NullResolution.constantLift P.projective Q D.a D.resolves
      (postCurve D.a A hn) hc' A.f rfl p q
  obtain ⟨ε,hε,hmin⟩ := uniformLower (S := S) (postCurve D.a A hn) hv' hn' y hy hy'
  obtain ⟨d,e,hd,hem,hd'⟩ := coverDegree u hsu
  have ht : Tendsto (fun j => J.t j * (degree A J.A - d * degree C J.H))
      atTop (𝓝 0) := by simpa using J.tends.mul_const (degree A J.A - d * degree C J.H)
  refine ⟨ε/2/d,by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with j hj
  obtain ⟨z,hz,-⟩ := hg j C hc hv
  exact ⟨z,hz,lowerEstimate (Nat.cast_pos.mpr hd)
    ((hmin (J.index j)).trans (hb j A hA hv' hn C u hsu hu d e hem hd' _ _
      (hy _).1 hz)) hj⟩

end BCHM.NV.FreeLimit.Series
end
