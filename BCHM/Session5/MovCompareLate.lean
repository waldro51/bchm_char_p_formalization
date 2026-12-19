module

public import BCHM.Session5.MovDiagram
import BCHM.Session5.DesNef
import BCHM.Session5.MovCompare
import BCHM.Session5.MovRay
import Mathlib.Tactic.Module

/-! Negative exceptional contributions do not affect the comparison at
the marked fibre. The amount spent on the vertical perturbation is
at most the parameter difference. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z U : Variety k}

lemma zeroOver (hx : IsNormal X.S) (a : Modification W X) {D : Divisor X} {F : Divisor W}
    (hF : PullsTo a D F) {w : W.S} (h : a.f w ∉ support D) (Q : Prime W)
    (hQ : w ∈ Q.locus) : F Q = 0 :=
  by_contra fun hn => awayPull hx a hF h
    (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hn,hQ⟩)

lemma compareAt (hx : IsNormal X.S) {D G : Divisor X} (hd : RCartier D)
    (hg : RCartier G) (h : D ≤ G) (C : Curve X) (x : C.T.S)
    (he : ∀ E : Prime X, C.f x ∈ E.locus → G E = D E) :
    degree C D ≤ degree C G := by
  have hm : C.f x ∉ support (G-D) := by
    intro hm
    obtain ⟨E,hE,he'⟩ := Set.mem_iUnion₂.mp hm
    exact Finsupp.mem_support_iff.mp hE (by rw [Finsupp.sub_apply,he E he',sub_self])
  have hn := nonnegativeAt hx C (realSub hg hd) (sub_nonneg.mpr h) hm
  rwa [sub_eq_add_neg,← neg_one_smul ℝ D,linearDegree hx C _ _ _ hg hd,neg_one_mul,
    ← sub_eq_add_neg,sub_nonneg] at hn

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s t m η : ℝ} {T : PositivePart P t} {S : PositivePart P s}
    {G G' : Polarized ζ} {z : Z.S} {y : S.C.S}
    {J : Marked S m η y} {A : Extraction J.v} {R : Tilt J A}

namespace Diagram
variable {D : Chart T G z} {N : Chart S G' z} {v : Place T.φ.Y}
    {M : Late R} (B : Diagram D N v M)

abbrev left := chainMod B.d M.φ.a

lemma onSource (w : B.r.W.S) : B.base w = z ↔ T.g (B.r.c.f w) = D.y := D.corr _
lemma onLate (w : B.r.W.S) : B.base w = z ↔ S.g (B.r.b.f w) = N.y :=
  (B.onSource w).trans (B.r.link D.corr N.corr w)

lemma startOver : B.r.c.f ≫ T.φ.ρ = B.base ≫ ζ := by
  rw [base,Category.assoc,P.comp]
  change (B.r.v.f ≫ T.φ.b.f) ≫ T.φ.ρ = (B.r.v.f ≫ T.φ.a.f) ≫ π
  rw [Category.assoc,Category.assoc,T.φ.overBase]

lemma lateLift {Q : Divisor A.Y} {H : Divisor S.φ.Y} {F : Divisor B.r.W}
    (h : PullsTo A.a H Q) (hf : PullsTo B.r.b H F) : PullsTo B.left Q F := by
  obtain ⟨D,hD,_⟩ := pullbackExists A.normal B.r.normal B.left Q
    (realCartierOfFactorial A.qfact _)
  have he : B.left.f ≫ A.a.f = B.r.b.f := (Category.assoc _ _ _).trans B.e
  have hp := pullbackComposite A.a B.left B.r.b he S.φ.normal A.normal B.r.normal _ _ _
    (realCartierOfFactorial S.model.1 _) h hD
  rw [equalPulls S.φ.normal B.r.normal (realCartierOfFactorial S.model.1 _) hf hp]
  exact hD

lemma sameL {F : Divisor B.r.W} (hf : PullsTo B.r.b (S.D+s • S.H) F) :
    PullsTo B.target M.L F := by
  obtain ⟨Q,hQ,hQ'⟩ := M.pos
  obtain ⟨F',hF,_⟩ := pullbackExists M.φ.normalW B.r.normal B.d Q
    (Session4.pullRCartier M.φ.a A.normal M.φ.normalW (realCartierOfFactorial A.qfact _) hQ)
  have hp := pullbackComposite M.φ.a B.d B.left rfl A.normal M.φ.normalW B.r.normal _ _ _
    (realCartierOfFactorial A.qfact _) hQ hF
  rw [equalPulls A.normal B.r.normal (realCartierOfFactorial A.qfact _) (B.lateLift R.pos hf) hp]
  exact pullbackComposite M.φ.b B.d B.target rfl M.φ.normal M.φ.normalW B.r.normal _ _ _
    (realCartierOfFactorial M.qfact _) hQ' hF

lemma above (h : s < t) {Ds Dt Hs Ht H' : Divisor B.r.W}
    (hs : PullsTo B.r.b S.D Ds) (ht : PullsTo B.r.c T.D Dt)
    (hS : PullsTo B.r.b S.H Hs) (hT : PullsTo B.r.c T.H Ht)
    (hH : PullsTo B.target M.H H') :
    Dt + t • Ht ≤ Ds + s • Hs + (t-s) • H' := by
  have hp := pullbackLinear B.r.c _ _ _ _ ht hT t
  have h₀ := pullbackLinear B.r.b _ _ _ _ hs hS s
  have hn := nefAlong B.r.c T.φ.normal B.r.normal B.target.f B.target.projective
    T.φ.ρ T.φ.projective _ B.comm T.nef hp
  have hle := (B.r.comparison h ht hs hT hS).2.2.1
  rw [show Ds+t • Hs = Ds+s • Hs+(t-s) • Hs by module] at hle
  refine boundByPullback B.target M.φ.normal B.r.normal (realCartierOfFactorial M.qfact _)
    (pullbackLinear B.target _ _ _ _ (B.sameL h₀) hH (t-s)) hn hle ?_
  have hph := pushTransform M.φ A.normal B.left B.target B.d rfl rfl M.th (B.lateLift R.hyp hS)
  intro Q E he
  rw [Finsupp.add_apply,(B.sameL h₀).pushesTo M.φ.normal B.r.normal Q E he,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,hph Q E he]

set_option maxHeartbeats 1600000 in
lemma compare (h : s < t) (C : Curve B.r.W) (x : C.T.S) (hx : B.base (C.f x) = z) :
    mapDeg C (C.f ≫ B.r.c.f ≫ T.g) T.L ≤ mapDeg C (C.f ≫ B.target.f) (M.L+(t-s) • M.H) := by
  obtain ⟨Dt,ht,_⟩ := pullbackExists T.φ.normal B.r.normal B.r.c T.D
    (realCartierOfFactorial T.model.1 _)
  obtain ⟨Ht,hT,_⟩ := pullbackExists T.φ.normal B.r.normal B.r.c T.H
    (realCartierOfFactorial T.model.1 _)
  obtain ⟨Ds,hs,_⟩ := pullbackExists S.φ.normal B.r.normal B.r.b S.D
    (realCartierOfFactorial S.model.1 _)
  obtain ⟨Hs,hS,_⟩ := pullbackExists S.φ.normal B.r.normal B.r.b S.H
    (realCartierOfFactorial S.model.1 _)
  obtain ⟨H',hH,_⟩ := pullbackExists M.φ.normal B.r.normal B.target M.H
    (realCartierOfFactorial M.qfact _)
  have ha := pullbackLinear B.r.c _ _ _ _ ht hT t
  have hb := pullbackLinear B.target _ _ _ _
    (B.sameL (pullbackLinear B.r.b _ _ _ _ hs hS s)) hH (t-s)
  have h₁ := mapDegRestriction B.r.normal T.φ.normal T.stein.2.1 C
    (show (C.f ≫ B.r.c.f) ≫ T.φ.Y.toSpec = C.T.toSpec by
      rw [Category.assoc,B.r.c.projective.2,C.overK]) T.stein.1.2 T.pull
  have h₂ := mapDegPull B.r.normal B.r.normal T.φ.normal C C.overK T.nef.1 ha
  have h₃ := mapDegPull B.r.normal B.r.normal M.φ.normal C C.overK
    (realCartierOfFactorial M.qfact _) hb
  rw [← Category.assoc,← h₁,← h₂,← h₃]
  refine compareAt B.r.normal (Session4.pullRCartier _ T.φ.normal B.r.normal T.nef.1 ha)
    (Session4.pullRCartier _ M.φ.normal B.r.normal (realCartierOfFactorial M.qfact _) hb)
    (B.above h hs ht hS hT hH) C x (fun Q hQ => ?_)
  have h₀ := zeroOver T.φ.normal B.r.c hT (D.misses _ ((B.onSource _).mp hx)) Q hQ
  have h₀' := zeroOver S.φ.normal B.r.b hS (N.misses _ ((B.onLate _).mp hx)) Q hQ
  have h₀'' := zeroOver M.φ.normal B.target hH (M.miss _ ((B.link _).mp hx)) Q hQ
  obtain ⟨_,_,h₄,h₅⟩ := B.r.comparison h ht hs hT hS
  have h₄' := h₄ Q
  simp only [Finsupp.add_apply,Finsupp.smul_apply,h₀,h₀',h₀'',smul_zero,add_zero] at h₄' ⊢
  exact le_antisymm (h₅ Q) h₄'

end Diagram
end BCHM.NV.MovingPlace
end
