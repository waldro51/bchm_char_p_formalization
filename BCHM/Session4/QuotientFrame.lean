module

public import BCHM.Session4.Perturb
public import BCHM.Session4.StageRestrict
public import BCHM.Session4.PointDegrees
public import BCHM.Session1.SystemsTwists
public import BCHM.Session5.Principal
public import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X Y W U : Variety k}
  {π : X.S ⟶ U.S} {A E D L : Divisor X}

theorem qRelIffTwist : QRel π A E ↔ (A-E) ∈ Bounded.rationalTwists π := by
  constructor
  · rintro ⟨m,T,hm,ht,f,hf⟩
    refine ⟨m,hm,?_⟩
    have h := Bounded.twistAdd ht (Session5.principalTwist hf π)
    rwa [smul_sub,show m • A - m • E = T + (m • A - (m • E + T)) by abel]
  · rintro ⟨m,hm,ht⟩
    refine ⟨m,m • (A-E),hm,ht,1,?_⟩
    rw [show m • A - (m • E + m • (A-E)) = 0 by rw [smul_sub]; abel]
    exact ⟨one_ne_zero,fun P => by simp [ord]⟩

theorem QRel.reverse (h : QRel π A E) : QRel π E A := by
  rw [qRelIffTwist,← neg_sub]
  exact (Bounded.rationalTwists π).neg_mem (qRelIffTwist.mp h)

theorem QRel.compose (h : QRel π A E) (h' : QRel π E D) : QRel π A D := by
  rw [qRelIffTwist,← sub_add_sub_cancel A E D]
  exact (Bounded.rationalTwists π).add_mem (qRelIffTwist.mp h) (qRelIffTwist.mp h')

theorem restrictPrincipalZero {f : X.F} (h : Principal D f) (g : W.S ⟶ X.S) :
    RestrictsCartier g D 0 := by
  have he (x : X.S) : LocalEquation D x f := ⟨⊤,trivial,h.1,fun P _ => h.2 P⟩
  refine ⟨cartierPrincipal h,(restrict_zero g).2.1,f,1,he _,one_ne_zero,fun P =>
    ⟨f,1,he _,?_,one_ne_zero,by simp [ord]⟩⟩
  rw [div_self h.1]
  exact ⟨1,map_one _,map_one _⟩

/-- Choose an effective representative of the quotient pullback. The
actual support of this representative contains the full inverse image
of the exceptional part of the big decomposition. -/
theorem quotientRepresentative (hw : IsNormal W.S) {g : W.S ⟶ Y.S} (hc : Contraction g)
    (v : Y.S ⟶ U.S) {P Z : Divisor Y} {G : Divisor W} (hz : 0 ≤ Z)
    (hl : QLin P Z) (hg : QPull g G P) :
    ∃ D : Divisor W, 0 ≤ D ∧ QRel (g ≫ v) G D ∧ support D = g ⁻¹' support Z := by
  obtain ⟨m,N,hm,hN,f,hf⟩ := hg
  obtain ⟨n,hn,r,hr⟩ := hl
  have ht := restrict_add (restrict_nat hN n)
    (restrict_neg (restrict_nat (restrictPrincipalZero hr g) m))
  have heq : n • m • P + -(m • (n • P - n • Z)) = (n*m) • Z := by
    rw [smul_comm n m P,smul_sub,mul_smul,smul_comm n m Z]
    abel
  rw [heq,smul_zero,neg_zero,add_zero] at ht
  have hη : g (genericPoint W.S) ∉ support ((n*m) • Z) := by
    obtain ⟨x,hx⟩ := hc.2.2.1 (genericPoint Y.S)
    intro h
    apply genericOutside ((n*m) • Z)
    rw [← hx]
    exact ((genericPoint_specializes x).map g.continuous).mem_closed
      (isClosedDivisorSupport _) h
  obtain ⟨M,hM,hpos,hs⟩ := restrictEffectiveCartier hw hc.2.1 ht.1 (nsmul_nonneg hz _) hη
  have hh := restrict_add ht (restrict_neg hM)
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hh
  obtain ⟨s,hs'⟩ := restrict_principal hc.2.1 hh
  let D := ((↑(n*m) : ℝ)⁻¹) • M
  have hnm := Nat.mul_pos hn hm
  have he : (n*m) • D = M := by
    unfold D
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hnm.ne')]
  refine ⟨D,smul_nonneg (by positivity) hpos,?_,?_⟩
  · rw [qRelIffTwist]
    refine ⟨n*m,hnm,?_⟩
    have h₁ : m • G - N ∈ Bounded.twists (g ≫ v) := Session5.principalTwist hf _
    have h₂ : n • N - M ∈ Bounded.twists (g ≫ v) := Session5.principalTwist hs' _
    rw [smul_sub,he,mul_smul,show n • m • G - M = n • (m • G - N) + (n • N - M) by
      rw [smul_sub]; abel]
    exact (Bounded.twists _).add_mem ((Bounded.twists _).nsmul_mem h₁ _) h₂
  · rw [← supportNsmul hnm,he,hs,supportNsmul hnm]

theorem quotientPush (hx : IsNormal X.S) (hw : IsNormal W.S)
    (μ : Modification W X) (g : W.S ⟶ Y.S) (hc : Contraction g)
    (v : Y.S ⟶ U.S) (comm : μ.f ≫ π = g ≫ v)
    {P Z : Divisor Y} (hz : 0 ≤ Z) (hlin : QLin P Z)
    (hq : QCartier L) (L' G : Divisor W) (hl : PullsTo μ L L') (hg : QPull g G P)
    (hr : QRel (g ≫ v) L' G) :
    ∃ J : Divisor X, 0 ≤ J ∧ QCartier J ∧ QRel π J L ∧
      μ.f ⁻¹' support J = g ⁻¹' support Z := by
  obtain ⟨D,hpos,hD,hs⟩ := quotientRepresentative hw hc v hz hlin hg
  have hrel : QRel (μ.f ≫ π) L' D := by rw [comm]; exact hr.compose hD
  obtain ⟨J,hj,hqj,hrj,_,hp⟩ := exactPush hx hw μ hq L' D hl hpos hrel
  exact ⟨J,hj,hqj,hrj.reverse,(Graphs.pull_support_eq hx hw hqj hj hp).symm.trans hs⟩

end BCHM.BPF
end
end
