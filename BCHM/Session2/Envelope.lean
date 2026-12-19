module

public import BCHM.ComparisonStages
import BCHM.Divisors
import BCHM.Session1.Linear
import BCHM.Session1.SystemsTwists
import BCHM.Session2.Coefficients
import BCHM.Session2.TraceModel
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExDimension
import BCHM.Session5.Cancellation
import BCHM.Session5.Principal
import Mathlib.Tactic.Linarith

/-! The upper envelope on the terminal model. The bound on a higher
model follows by transporting sections to the good model. On a prime
of the terminal model the reverse inequality follows from nonpositivity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.EnvelopeCore
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n} {X Z W : Variety k}

theorem pullMultiple {D : Divisor X} {B : Divisor W} {a : Modification W X}
    (h : PullsTo a D B) (m : ℕ) : PullsTo a (m • D) (m • B) := by
  intro E
  rw [Finsupp.smul_apply,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℝ]
  exact coeffSmul (h E) _

theorem rationalBoundary (r : Modification Z A.S) {K Δ : Divisor Z}
    (hk : KltPair K Δ) (hcr : PullsTo r (A.R.K + A.Δ) (K + Δ)) :
    RationalDiv Δ := by
  obtain ⟨m,hm,_,hc,_⟩ := A.adj.2.2.2
  obtain ⟨D,hD,hd⟩ := hc.pull A.ν.normal r
  have he : D = m • (K + Δ) :=
    Finsupp.ext fun E => (hD E).unique (pullMultiple hcr m E) A.ν.normal
  rw [he] at hd
  have hr := Bounded.rationalOfQCartier (D := K+Δ) ⟨m,hm,hd⟩
  obtain ⟨_,_,_,_,h⟩ := hk.1.2.1
  intro P
  obtain ⟨z,hz,_⟩ := h P
  obtain ⟨q,hq⟩ := hr P
  refine ⟨q - z,?_⟩
  rw [Finsupp.add_apply,hz] at hq
  rw [Rat.cast_sub,Rat.cast_intCast,← hq,add_sub_cancel_left]

theorem unscale {U : Variety k} {π : Z.S ⟶ U.S} (φ : BirationalContraction π)
    {K B D : Divisor Z} {ε : ℝ} (hz : QFactorial Z) (hk : KltPair K B)
    (he : 0 < ε) (hr : RLinEq (K+B) (ε • D)) (hl : LogTerminalModel φ K B)
    (hs : ∃ F, TransformsTo φ (K+B) F ∧ Semiample φ.ρ F) :
    ∃ M, TransformsTo φ D M ∧ NonPositive φ D M ∧ Semiample φ.ρ M := by
  obtain ⟨hf,L,Q,_,hL,hQ,_,_,hn,_⟩ := hl
  obtain ⟨M,hM,_⟩ := transformUnique hk.1.1 φ D
  have h₁ : TransformsTo φ (K+B) (L+Q) := by
    intro E P R hP hR
    rw [Finsupp.add_apply,Finsupp.add_apply,hL E P R hP hR,hQ E P R hP hR]
  have h₂ : TransformsTo φ (ε • D) (ε • M) := by
    intro E P R hP hR
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hM E P R hP hR]
  have ht : RelLinEq π (K+B) (ε • D) := by
    obtain ⟨l,c,G,hG,hg⟩ := hr
    refine ⟨l,c,G,fun i => ?_,hg⟩
    obtain ⟨f,hf'⟩ := hG i
    exact Session5.principalTwist hf' π
  obtain ⟨ht',F,ha,hb⟩ := Session5.transportRelation hk.1.1 φ ht h₁ h₂
  obtain ⟨G,hG,hsem⟩ := hs
  rw [(transformUnique hk.1.1 φ (K+B)).unique hG h₁] at hsem
  exact ⟨M,hM,(Session5.scaledNegative hk.1.1 φ he hn
    (realCartierOfFactorial hz D) (realCartierOfFactorial hf M) ha hb).1,
    Session5.scaledSemiample he hsem ht'⟩

variable {r : Modification Z A.S} {D : Divisor Z}
    {φ : BirationalContraction (r.f ≫ A.g.f)} {M : Divisor φ.Y}

def LimitOrders (A : Setup k n) (r : Modification Z A.S) (D : Divisor Z) : Prop :=
  ∀ P : Prime Z, IsGLB {x : ℝ | ∃ (m : ℕ) (a : ℤ), Allowed A m ∧
    a ∈ Orders A (fun s => ord P (r.pull s)) m ∧ x = (a : ℝ)/m} (-D P)

theorem graphSections (hz : IsNormal Z.S) (hg : LimitOrders A r D)
    (ht : TransformsTo φ D M) {F : Divisor φ.W} (hF : PullsTo φ.b M F)
    {m : ℕ} (hm : Allowed A m) {s : A.S.F} (hs : s ∈ Image A.ν (m • A.P)) (h0 : s ≠ 0) :
    φ.a.pull (r.pull s) ∈ Sections (m • F) := by
  let t := φ.b.pull.symm (φ.a.pull (r.pull s))
  have hsec : t ∈ Sections (m • M) := by
    refine fun _ => .inr fun Q _ => ?_
    obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
    let P : Prime Z := ⟨_,φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    have hi : -D P ≤ (ord P (r.pull s) : ℝ) / m :=
      (hg P).1 ⟨m,_,hm,⟨s,hs,h0,rfl⟩,rfl⟩
    have ho := (le_div_iff₀ (by exact_mod_cast hm.1 : (0:ℝ) < m)).mp hi
    rw [← φ.b.ord_pull φ.normal φ.normalW E Q hE,show φ.b.pull t = _ from
      φ.b.pull.apply_symm_apply _,φ.a.ord_pull hz φ.normalW E P rfl,
      Finsupp.smul_apply,nsmul_eq_mul,ht E P Q rfl hE]
    linarith only [ho]
  simpa only [t,RingEquiv.apply_symm_apply] using
    sectionPull φ.b φ.normal (pullMultiple hF m) hsec

theorem sharp (hz : IsNormal Z.S) (hg : LimitOrders A r D)
    (ht : TransformsTo φ D M) (hn : NonPositive φ D M) (hr : RCartier D)
    {F : Divisor φ.W} (hF : PullsTo φ.b M F) {G : Divisor Z} (hG : PushesTo φ.a F G) :
    LimitOrders A r G := by
  obtain ⟨L,hL,_⟩ := pullbackExists hz φ.normalW φ.a D hr
  intro P
  obtain ⟨E,hE,_⟩ := φ.a.primeOver hz P
  have hl : G P ≤ D P := by
    obtain ⟨d,e,hd,he,hle,_⟩ := hn.2 E
    rw [← hG P E hE,← hL.pushesTo hz φ.normalW P E hE,
      ← he.unique (hF E) φ.normal,← hd.unique (hL E) hz]
    exact hle
  have hu : ∀ m, Allowed A m → ∀ a ∈ Orders A (fun s => ord P (r.pull s)) m,
      0 ≤ (a : ℝ) + m * G P := by
    rintro m hm _ ⟨s,hs,h0,rfl⟩
    have hsec := graphSections hz hg ht hF hm hs h0
    have hi := sectionAtPrime hsec ((map_ne_zero _).mpr ((map_ne_zero _).mpr h0)) E
    rw [φ.a.ord_pull hz φ.normalW E P hE,Finsupp.smul_apply,nsmul_eq_mul,hG P E hE] at hi
    exact hi
  rw [noLoss A r D G P (hg P) hu hl]
  exact hg P

theorem fromTerminal [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (r : Modification Z A.S) (hz : QFactorial Z)
    (K Δ : Divisor Z) (hk : KltPair K Δ) (hpush : PushesTo r K A.R.K)
    (hcr : PullsTo r (A.R.K + A.Δ) (K+Δ))
    (hterm : ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y Z) (E : Prime Y),
      1 < Order.coheight (h.f E.val) → ∀ d, LogDiscrepancy h K Δ E d → 1 < d)
    (models : ∀ B : Divisor Z, KltPair K B → Big (r.f ≫ A.g.f) (K+B) →
      ∃ ψ : BirationalContraction (r.f ≫ A.g.f), LogTerminalModel ψ K B ∧
        ∃ D, TransformsTo ψ (K+B) D ∧ Semiample ψ.ρ D) : Nonempty (Envelope A) := by
  have hZ := hk.1.1
  obtain ⟨D,i,b,hi,_,hb,hs,hg⟩ := orderLimit A hZ r
  obtain ⟨B,_,_,hB,hKB⟩ := terminalComplement hp A hd r hz K Δ hk
    (rationalBoundary r hk hcr) hcr
  obtain ⟨G,ε,he,hk',hbig,hrel⟩ := realizeLimit hp A hd r hz K B D hB hKB i hi.1 b hb hs
  obtain ⟨ψ,hl,hsem⟩ := models G hk' hbig
  obtain ⟨M,ht,hn,hM⟩ := unscale ψ hz hk' he hrel hl hsem
  have := (Resolution.birational ψ.b).isDominant
  have hρ := Resolution.birational_of_section ψ.b.f ψ.ρ (by
    rw [← ψ.overBase]
    exact Resolution.birational (Resolution.compose (Resolution.compose A.g r) ψ.a))
  obtain ⟨q,hq⟩ := Resolution.modification_of_birational ψ.ρ ψ.projective hρ
  have := A.affine
  have := A.finite
  have hMq : Semiample q.f M := by rw [hq]; exact hM
  obtain ⟨T,f,τ,H,hf,hτ,ha,hpull⟩ :=
    realStein q ψ.normal A.normalU (isAffine_of_isAffineHom A.base) M hMq
  let π := Resolution.compose f ψ.b
  have hcomp {F : Divisor ψ.W} (hF : PullsTo π H F) : PullsTo ψ.b M F :=
    fun E => (pullCoeffComposite (a := f) (b := ψ.b) (c := π) rfl hf.2.1 ψ.normal
      (Session1.ampleReal ha) hpull E _).mpr (hF E)
  refine ⟨⟨T,hf.2.1,τ,H,ha,Z,hz,r,K,Δ,⟨hk.1.2.1,hpush,hcr,hk⟩,hterm,ψ.W,ψ.normalW,
    ψ.a,π,?_,?_,?_⟩⟩
  · change ψ.a.f ≫ r.f ≫ A.g.f = (ψ.b.f ≫ f.f) ≫ τ.f
    rw [Category.assoc,hτ,hq,ψ.overBase]
  · rintro Y hy h E m hm hc F d hF hd' _ ⟨s,hsec,h0,rfl⟩
    have hs' := graphSections (A := A) (r := r) (φ := ψ) hZ hg ht (hcomp hF)
      ⟨hm,hc⟩ hsec h0
    obtain ⟨L,hL,_⟩ := pullbackExists ψ.normalW hy h F (by
      obtain ⟨F',hF',hr',_⟩ := pullbackExists ψ.normal ψ.normalW ψ.b M hn.1
      rw [show F = F' from Finsupp.ext fun R => (hcomp hF R).unique (hF' R) ψ.normal]
      exact hr')
    have hs'' := sectionPull h ψ.normalW (pullMultiple hL m) hs'
    have hi' := sectionAtPrime hs''
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr h0))) E
    rw [Finsupp.smul_apply,nsmul_eq_mul,(hL E).unique hd' ψ.normalW] at hi'
    exact hi'
  · intro F L hF hL P
    have hi' := sharp (A := A) (r := r) (φ := ψ) hZ hg ht hn
      (realCartierOfFactorial hz D) (hcomp hF) hL P
    simpa only [Allowed,and_assoc] using hi'

end BCHM.Comparison.EnvelopeCore
end
