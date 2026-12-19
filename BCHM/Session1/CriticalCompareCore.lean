module

public import BCHM.Session1.ThroughChar
public import BCHM.Session2.Ceiling
public import BCHM.Session2.Envelope
public import BCHM.Session2.ComparisonEnvelope
import all BCHM.Comparison
import BCHM.Session2.ChartBase
import BCHM.Session2.FinalFan
import BCHM.Session2.Regrade
import BCHM.Session2.Complement
import BCHM.Session2.Retained
import BCHM.Session2.Subboundary
import BCHM.Session2.Rounding
import BCHM.Session2.TraceMargin
import BCHM.Session2.TraceModel
import BCHM.Session2.TraceLift
import BCHM.Session2.SharpModel
import BCHM.Session2.LocalMargin
import BCHM.Session2.LocalTraceTest
import BCHM.Session2.ResiduePeriod
import BCHM.Session2.ResidueTrace
import BCHM.Session2.KeelerVanishing
import BCHM.Session2.LatticeH1
import BCHM.Session2.LatticeGeneration
import BCHM.Session2.LatticeTests
import BCHM.Session2.PencilNumerical
import BCHM.Session2.PencilSmall
import BCHM.Session2.ResolutionPencilPlt
import BCHM.Session3.AmpleModels
import BCHM.Session4.FiniteLow
import BCHM.Session4.Places
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module
import BCHM.Induction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison in ambient dimension at most p. The terminalization
and good model used to form the upper envelope take place on a
normalized prime of dimension strictly smaller than p. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y Z W U : Variety k} {n r : ℕ} {A : Setup k n}

theorem terminalComplementCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : ThroughChar p A.X) (g : Modification Z A.S) (hz : QFactorial Z)
    (K Δ : Divisor Z) (hk : KltPair K Δ) (hq : RationalDiv Δ)
    (h : PullsTo g (A.R.K + A.Δ) (K+Δ)) :
    ∃ B : Divisor Z, Δ ≤ B ∧ RationalDiv B ∧ KltPair K B ∧ QPrincipal (K+B) := by
  obtain ⟨G,he,_,hlt,hr⟩ := Dilution.subKltPerturbation hp K Δ hk.1 hk.2.2
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => one_pos) (fun _ => -(K+Δ))
    (fun _ => Complement.negativeFree A g h)
  obtain ⟨hg,m,hm,f,hf⟩ := hr (fun _ => ⟨1,by simp⟩)
  have eq : m • G - m • (∑ _ : Fin 1, (1:ℝ) • (-(K+Δ))) = m • (K+(Δ+G)) := by
    simp only [Fin.sum_univ_one,one_smul,smul_neg,sub_neg_eq_add,smul_add]
    abel
  rw [eq] at hf
  refine ⟨Δ+G,le_add_of_nonneg_right he,fun Q => ?_,
    ⟨⟨hk.1.1,hk.1.2.1,realCartierOfFactorial hz _⟩,add_nonneg hk.2.1 he,hlt⟩,m,f,hm,hf⟩
  obtain ⟨a,ha⟩ := hq Q
  obtain ⟨b,hb⟩ := hg Q
  exact ⟨a+b, by simp [ha,hb]⟩

theorem realizeLimitCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : ThroughChar p A.X) (g : Modification Z A.S) (hz : QFactorial Z)
    (K B D : Divisor Z) (hb : KltPair K B) (hk : QPrincipal (K+B))
    (i : ℕ) (hi : 0 < i) (f : Z.F) (hf : f ≠ 0) (hs : f ∈ Sections (i • D)) :
    ∃ (Δ : Divisor Z) (ε : ℝ), 0 < ε ∧ KltPair K Δ ∧
      Big (g.f ≫ A.g.f) (K+Δ) ∧ RLinEq (K+Δ) (ε • D) := by
  obtain ⟨F, hF, _⟩ := principalExists f hf
  let M := i • D + F
  have hm : 0 ≤ M := by
    intro P
    change 0 ≤ (i • D + F) P
    rw [Finsupp.add_apply, hF.2, add_comm]
    exact sectionAtPrime hs hf P
  obtain ⟨t, ht, ht'⟩ := kltSmallAddition hp K B M hb (realCartierOfFactorial hz M) hm
  let a := Resolution.compose A.g g
  refine ⟨B + t • M, t * i, mul_pos ht (by exact_mod_cast hi), ht' t ht.le le_rfl,
    bigOverBirational a.f a.projective hb.1.1 a rfl _ (realCartierOfFactorial hz _), ?_⟩
  obtain ⟨d, b, hd', hkb⟩ := hk
  refine ⟨2, ![(d : ℝ)⁻¹, t], ![d • (K+B), F], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨b, hkb⟩
    · exact ⟨f, hF⟩
  · rw [Fin.sum_univ_two]
    change K + (B + t • (i • D + F)) - (t * i) • D =
      (d : ℝ)⁻¹ • (d • (K + B)) + t • F
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ d, smul_smul (d : ℝ)⁻¹,
      inv_mul_cancel₀ (by exact_mod_cast hd'.ne'), one_smul, smul_add, ← mul_smul]
    abel

variable {M : Envelope A}
variable {D : Divisor M.V}

open Refinement in
open Resolution in
set_option maxHeartbeats 1600000 in
theorem prepareChartsCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : ThroughChar p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧
      ∀ (r : ℕ) (m : Fin r → ℕ), (∀ i, Allowed A (m i)) →
      ∃ (V : Chart M D) (E : Divisor V.Y), QCartier E ∧ 0 ≤ E ∧ E ≤ V.B ∧
        E.support = V.B.support ∧ Ample (V.r.f ≫ A.g.f) (-E) ∧
        ∀ i, ∃ N : Divisor V.Y, FreePart A V.r (m i) N ∧ N.support ⊆ V.B.support := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  let r₀ := compose M.r M.μ
  let u := toBase M
  have hz := M.crepant.2.2.2.1.1
  obtain ⟨H₀,hh₀,hr₀,_⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  obtain ⟨O,ho,hparts⟩ := partsOpen A r₀ M.normalV
  obtain ⟨U,hu,hsys⟩ := fixedOpen A
  let V := O ⊓ clearOpen H₀
  obtain ⟨Q⟩ := baseExists hp M (V := V) ⟨ho,Session3.genericOutside H₀⟩ hu
  obtain ⟨D,hd',hpD⟩ := principalPull u Q.principal
  refine ⟨D,fun _ => ⟨⊤,_,trivial,hd'.1,fun P _ => hd'.2 P⟩,
    fun P => (hpD P).nonneg A.normalU Q.eff,fun l m hm => ?_⟩
  choose t b ht hb hoff using fun i => hsys (m i) (hm i).1
  let I (i : Fin l) := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (b i)))
  obtain ⟨Y,a,h,B,E,hy,hi,ha,hI,hB,hc,h0,hs,hbad,hE,hE0,hle,he,ham⟩ :=
    Refinement.resolve hp A.normalU Q.principal Q.eff Q.reg u Q.iv I
      (fun i x hx => hoff i x (Q.sys hx))
  let μ := compose M.μ h
  let r := compose M.r μ
  let π := compose M.π h
  have ha' : r.f ≫ A.g.f = a.f := by
    change ((h.f ≫ M.μ.f) ≫ M.r.f) ≫ A.g.f = a.f
    change h.f ≫ (M.μ.f ≫ M.r.f) ≫ A.g.f = a.f at ha
    simpa only [Category.assoc] using ha
  have hμ' : μ.f ≫ (compose A.g M.r).f = a.f := (Category.assoc _ _ _).symm.trans ha'
  have hhr : h.f ≫ r₀.f = r.f := (Category.assoc _ _ _).symm
  have hr : IsIso (r.f ∣_ A.g.f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := r.f) (g := A.g.f) (by rw [ha'];exact hi) Q.isS
  have hμ : IsIso (μ.f ∣_ (compose A.g M.r).f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := μ.f) (g := (compose A.g M.r).f) (by rw [hμ'];exact hi) Q.iz
  have hh : IsIso (h.f ∣_ u.f ⁻¹ᵁ clearOpen Q.D) :=
    isoFactor (f := h.f) (g := u.f) (by rw [ha];exact hi) Q.iv
  have hx (y : Y.S) (hy' : y ∉ support B) : a.f y ∈ clearOpen Q.D := by
    rw [hbad] at hy'; exact hy'
  have ho' (P : Prime Y) (hp' : P ∉ B.support) : a.f P.val ∈ clearOpen Q.D :=
    hx P.val (primeOutside (Finsupp.notMem_support_iff.mp hp'))
  have hne (P : Prime Y) (hp' : P ∉ B.support) : Order.coheight (μ.f P.val) = 1 :=
    (localHeight hμ _ (show (μ.f ≫ (compose A.g M.r).f) P.val ∈ clearOpen Q.D by
      rw [hμ'];exact ho' P hp')).trans P.property
  let exc (P : Prime Y) := if Exceptional μ P then (1:ℝ) else 0
  have hsub : Function.support exc ⊆ (B.support : Set (Prime Y)) := by
    intro P hP
    by_contra hn
    exact hP (if_neg (show ¬Exceptional μ P from fun he => he (hne P hn)))
  let R := Finsupp.ofSupportFinite exc (B.support.finite_toSet.subset hsub)
  have hRs : R.support ⊆ B.support := fun _ hp' => hsub (Finsupp.mem_support_iff.mp hp')
  obtain ⟨K,⟨hk,hK⟩,_⟩ := canonicalLift μ hz hy M.KZ M.crepant.1
  obtain ⟨F,hF⟩ := Refinement.frame K hk ((Session4.dimensionOfModification r).trans A.R.dim)
  subst K
  obtain ⟨J,hJ,_,hpJ⟩ := pullbackExists hz hy μ _ M.crepant.2.2.2.1.2.2
  let Γ := J-F.K
  have hΓ : Γ.support ⊆ B.support := by
    intro P hp'
    by_contra hn
    let L : Prime M.Z := ⟨_,hne P hn⟩
    have hoff' : L.val ∉ support M.ΔZ := Q.bound (show
        (μ.f ≫ (compose A.g M.r).f) P.val ∈ clearOpen Q.D by rw [hμ'];exact ho' P hn)
    have hz' : M.ΔZ L = 0 := by_contra fun h' => hoff' (Graphs.support_of_coeff h')
    apply Finsupp.mem_support_iff.mp hp'
    change (J-F.K) P = 0
    rw [Finsupp.sub_apply,hpJ L P rfl,hK L P rfl,Finsupp.add_apply,hz',add_zero,sub_self]
  obtain ⟨H,hH,_,_⟩ := pullbackExists M.normalV hy h H₀ hr₀
  have hHs : H.support ⊆ B.support := by
    intro P hP
    by_contra hn
    have h' := Q.free (show (h.f ≫ u.f) P.val ∈ clearOpen Q.D by rw [ha]; exact ho' P hn)
    exact h'.2 (Graphs.pull_support_subset M.normalV hH
      (Graphs.support_of_coeff (Finsupp.mem_support_iff.mp hP)))
  have hpH : PullsTo π M.H H :=
    PullsTo.compose rfl M.normal M.normalV hh₀ hH (Session1.ampleReal M.ample)
  have hpB : PullsTo h D B := fun P =>
    (pullCoeffComposite (a := u) (b := h) (c := a) ha A.normalU M.normalV
      (show RCartier Q.D from by
        have hdc : Cartier Q.D := fun _ => ⟨⊤,_,trivial,Q.principal.1,fun E _ => Q.principal.2 E⟩
        exact Session1.realCartier hdc) hpD P _).mpr (hB P)
  let C : Chart M D := ⟨Y,hy,h,μ,r,π,rfl,rfl,rfl,B,R,H,F,Γ,
    ⟨hK,by simpa [Γ] using hJ⟩,⟨hpB,hpH⟩,⟨hc,h0,hs⟩,fun _ => rfl,⟨hRs,hΓ,hHs⟩,
    fun y hy' => by
      have hmem : (r.f ≫ A.g.f) y ∈ clearOpen Q.D := by rw [ha'];exact hx y hy'
      exact ⟨⟨_,hmem,hr⟩,Q.good _ hmem⟩⟩
  refine ⟨C,E,hE,hE0,hle,he,show Ample (r.f ≫ A.g.f) (-E) by rw [ha'];exact ham,fun i => ?_⟩
  obtain ⟨N,hN,hsec,hgen,_⟩ := Systems.from_ideal A (hm i).1 (t i) (ht i)
    (b i) (hb i) r hy (by rw [ha'];exact hI i)
  refine ⟨N,⟨hm i,hN,hsec,hgen⟩,?_⟩
  change N.support ⊆ B.support
  intro P hP
  by_contra hn
  have hm' : (h.f ≫ u.f) P.val ∈ clearOpen Q.D := by rw [ha]; exact ho' P hn
  exact Finsupp.mem_support_iff.mp hP (hparts Y h r hy hhr P (Q.free hm').1
    ((localHeight hh _ hm').trans P.property) (m i) (hm i).1 N hsec hgen)

set_option maxHeartbeats 1600000 in
theorem ambientMarginCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (V : Chart M D) (P Θ J : Divisor V.Y)
    (hs : Approximable A V.r V.B P) (e : ℕ) (he : TraceBoundary p V e Θ)
    (m : ℕ) (hm : Allowed A m) (hj : Cartier J) (c : ℝ) (hc : 0 < c)
    (h : c • V.B ≤ m • P - J + Θ - V.Γ) : Nonempty (LiftModel V m J Θ) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm.1
  let ε := c/4/(m:ℝ)
  have hε : 0 < ε := div_pos (by linarith) hm'
  obtain ⟨l,hl,hlo⟩ := hs ε hε
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl.1
  let r := (m:ℚ)/l
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hm.1) (Nat.cast_pos.mpr hl.1)
  have hrl : (r:ℝ)*l = m := by simp [r,div_mul_cancel₀ _ hl'.ne']
  obtain ⟨U⟩ := Ambient.model hp V.ambient l
  obtain ⟨H,hH,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real (V.K.K+Θ))
  obtain ⟨J',hJ,_⟩ := pullbackExists V.normal U.ν.normal U.h J (V.real J)
  obtain ⟨Z,hZ,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real (V.K.K+V.Γ))
  have ha : PullsTo U.a (A.R.K+A.Δ) Z := PullsTo.compose U.eq.2.2.symm
    A.ν.normal V.normal V.composite hZ A.klt.1.2.2
  have hn : PullsTo U.a (-(A.R.K+A.Δ)) (-Z) := by
    intro Q
    simpa only [neg_one_smul,Finsupp.neg_apply,neg_one_mul] using coeffSmul (ha Q) (-1)
  let K := A.K.K + A.L.divisor + A.B
  have hk : QCartier (-K) := by
    obtain ⟨d,hd,hc,_⟩ := A.adj.2.2.2
    refine ⟨d,hd,?_⟩
    rw [smul_neg]
    simpa only [neg_one_zsmul] using cartierInt hc (-1)
  have hz : (-K) A.L = 0 := by
    simp [K,A.adj.1.1,A.adj.2.1,Prime.divisor]
  have heq : (r:ℝ) • l • A.P + -K = m • A.P - (A.K.K+A.L.divisor+A.B) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ l,smul_smul,hrl,Nat.cast_smul_eq_nsmul,sub_eq_add_neg]
  have hr' : ProperRestriction A.ν.ι (-K) (-(A.R.K+A.Δ)) := by
    have h' := rationalProper A.adj.2.2.2
    simpa only [sub_self,zero_sub] using Adjunction.properSub (Adjunction.properSub h' h') h'
  obtain ⟨F,G,hF,hFL,hG,hpush,hmargin⟩ := U.weight r hr (Ambient.negative A) hk hz
    (integralOfCartier hm.2) A.adj.2.2.1 A.Bsmall heq hr' hn (c/4) (by linarith)
  refine ⟨⟨U.Y,U.Z,U.normal,U.g,U.L,U.ν,U.closed,U.h,U.a,U.eq,U.K,U.R,U.residue,F,G,U.B,
    ⟨hF,hFL,hG⟩,hpush,⟨U.bad.1,U.bad.2.1,U.bad.2.2,fun z _ => U.snc z⟩,
    c/2,H,J',by linarith,hH,hJ,?_,?_⟩⟩
  · intro Q
    obtain ⟨b,hb⟩ := coeffExists U.h Q (V.real P)
    have hlb := V.lowerAt U hlo Q (coeffSub hb (coeffSmul (U.bad.1 Q) ε))
    have hlow := mul_le_mul_of_nonneg_left hlb (show 0 ≤ (r:ℝ) by exact_mod_cast hr.le)
    rw [← mul_assoc,hrl] at hlow
    have he : 0 ≤ (m:ℝ) • P - J + (V.K.K+Θ) - (V.K.K+V.Γ) - c • V.B := by
      rw [Nat.cast_smul_eq_nsmul,show m • P - J + (V.K.K+Θ) - (V.K.K+V.Γ) =
        m • P - J + Θ - V.Γ by abel]
      exact sub_nonneg.mpr h
    have hcmp := (coeffSub (coeffSub (coeffAdd (coeffSub (coeffSmul hb (m:ℝ))
      (hJ Q)) (hH Q)) (hZ Q)) (coeffSmul (U.bad.1 Q) c)).nonneg V.normal he
    have hmE : (m:ℝ)*ε = c/4 := mul_div_cancel₀ _ hm'.ne'
    rw [mul_sub,← mul_assoc,hmE] at hlow
    have haux := hmargin Q
    change ((c/2) • U.B) Q ≤ (G-(J'-H)) Q
    simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,
      smul_eq_mul] at haux ⊢
    linarith only [hlow,haux,hcmp]
  intro E hE
  by_contra hne
  have hz' := Finsupp.notMem_support_iff.mp hne
  let Q : Prime V.Y := ⟨_,U.off E hz'⟩
  have hq : V.B Q = 0 := ((U.bad.1.pushesTo V.normal U.ν.normal Q E rfl).symm.trans hz')
  have hΘ : Θ Q = 0 := Finsupp.notMem_support_iff.mp
    fun h' => Finsupp.mem_support_iff.mp (he.2.2.2.1 h') hq
  have hK : U.R.K E = V.K.K Q := U.residue.2 Q E rfl
  rw [hK,hH.pushesTo V.normal U.ν.normal Q E rfl,Finsupp.add_apply,hΘ,add_zero] at hE
  exact (lt_irrefl _ hE)

theorem advanceCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (V : Chart M D) (P Θ : Divisor V.Y)
    (m : ℕ → ℕ) (J : ℕ → Divisor V.Y) (e : ℕ) (he : TraceBoundary p V e Θ)
    (ha : Ample (V.r.f ≫ A.g.f) P) (hb : Approximable A V.r V.B P)
    (hs : TraceSequence V P Θ m J) :
    ∃ N : ℕ, ∀ i ≥ N, Sections (J i) ⊆ Leading A V.r (m i) ∧
      Below A V.r (m i) ((m i : ℝ)⁻¹ • J i) := by
  obtain ⟨N, hN⟩ := highTracePreimages hp V P Θ m J ha e he hs
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨hg, hl⟩ := hN i hi
  obtain ⟨hm, hj⟩ := hs.2.1 i
  obtain ⟨c, _, hc, _, h⟩ := hs.2.2
  obtain ⟨B⟩ := ambientMarginCritical hp hd V P Θ (J i) hb e he (m i) hm hj c hc (h i).1
  obtain ⟨j, ht⟩ := tracedInclusion hp V (m i) (J i) Θ hj e he B
  have hsub : Sections (J i) ⊆ Leading A V.r (m i) := by
    intro f hf
    obtain ⟨b, hb', ht'⟩ := hl f hf j
    exact ht j le_rfl b hb' f ht'
  exact ⟨hsub, generationBound A V.r V.normal (m i) hm (J i) hg hsub⟩

theorem improveParameterCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (V : Chart M D) (G N : Divisor V.Y) (b : ℝ)
    (hb : 0 < b) (hs : G.support = V.B.support) (hG : 0 ≤ G)
    (ha : Ample (V.r.f ≫ A.g.f) (V.H - b • G))
    (h : Approximable A V.r V.B (V.H - b • G)) (j : ℕ) (hj : FreePart A V.r j N)
    (hsN : N.support ⊆ V.B.support)
    (ht : ∀ E ∈ V.B.support, ¬ Exceptional V.μ E → (V.H - b • G) E < N E) :
    ∃ x : ℝ, 0 ≤ x ∧ x < b ∧ Approximable A V.r V.B (V.H - x • G) := by
  let P := V.H - b • G
  have hsP : P.support ⊆ V.B.support := by
    intro E hE
    by_contra hn
    have h1 : V.H E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.2.2 a) hn)
    have h2 : G E = 0 := Finsupp.notMem_support_iff.mp (by rwa [hs])
    exact Finsupp.mem_support_iff.mp hE (by simp [P, h1, h2])
  obtain ⟨τ, hτ, htrans⟩ := transverseImprovement V N P ht
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hsub : (V.R + (τ : ℝ) • (N-P)).support ⊆ V.B.support := by
    intro E hE
    by_contra hn
    have h1 : V.R E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.1 a) hn)
    have h2 : N E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hsN a) hn)
    have h3 : P E = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hsP a) hn)
    exact Finsupp.mem_support_iff.mp hE (by simp [h1, h2, h3])
  obtain ⟨c, hc, hdir⟩ := uniformMargin V.B _ V.bad.2.1 hsub htrans
  obtain ⟨d, hd', hG'⟩ := supportBound V.B G V.bad.2.1 hs.le
  obtain ⟨e, Θ, he⟩ := sncTraceBoundary hp V
  obtain ⟨m, J, hm, herr⟩ := roundingSequence V P Θ hsP e he
  obtain ⟨l, hl⟩ := advanceCritical hp hd V P Θ m J e he ha h hm
  obtain ⟨l', hl'⟩ := herr (c/2) (half_pos hc)
  let i := max l l'
  have hlow := (hl' i (le_max_right _ _)).1
  have hJ := (hl i (le_max_left _ _)).2
  have hi := (hm.2.1 i).1
  have hmi := hi.1
  let t : ℚ := m i * τ / (m i + τ)
  have ht0 : 0 < t := by unfold t; positivity
  have htm : t < m i := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℚ) < m i by positivity]
  obtain ⟨u, v, hu, hv, hw⟩ := mixingWeights (m i) j hmi hj.1.1 t ht0 htm
  let r := u*m i+v*j
  have hr : 0 < r := Nat.add_pos_left (Nat.mul_pos hu hmi) _
  have hallow : Allowed A r := by
    refine ⟨hr, ?_⟩
    unfold r
    rw [add_smul, mul_smul, mul_smul]
    exact cartierAdd (cartierNat hi.2 u) (cartierNat hj.1.2 v)
  have hmix := combineBounds A V.r _ _ u v hi hj.1 hr _ _ (V.real _) (V.real _) hJ
    (freeBelow V hj)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hmi' : (0 : ℝ) < m i := by exact_mod_cast hmi
  have hov : ((v*j : ℕ) : ℝ) / r = (τ : ℝ) / (m i + τ) := by
    have hh : ((v*j : ℕ) : ℝ) / r = (t : ℝ) / m i := by
      unfold r
      simpa using congrArg (fun q : ℚ => (q : ℝ)) hw
    rw [hh]
    unfold t
    push_cast
    field_simp
  have hou : ((u*m i : ℕ) : ℝ) / r = (m i : ℝ) / (m i + τ) := by
    have hsum : ((u*m i : ℕ) : ℝ) / r + ((v*j : ℕ) : ℝ) / r = 1 := by
      rw [← add_div, ← Nat.cast_add]
      exact div_self hr'.ne'
    rw [hov] at hsum
    have hden := div_self (by positivity : (m i : ℝ) + τ ≠ 0)
    rw [add_div] at hden
    linarith
  let δ := min b (c / 2 / (d * (m i + τ)))
  have hδ : 0 < δ := lt_min hb (by positivity)
  refine ⟨b-δ, sub_nonneg.mpr (min_le_left _ _), sub_lt_self _ hδ, fun ε hε =>
    ⟨r, hallow, belowMono V hmix (fun E => ?_)⟩⟩
  have hδ' : δ * (d * (m i + τ)) ≤ c / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hpos : 0 ≤ V.B E := V.bad.2.1 E
  have h1 := hlow E
  have h2 := hdir E
  have h3 : G E ≤ d * V.B E := hG' E
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul, P] at h1 h2 ⊢
  change _ ≤ ((u*m i : ℕ) : ℝ) / r * ((m i : ℝ)⁻¹ * J i E) + ((v*j : ℕ) : ℝ) / r * N E
  rw [hou, hov, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hmi'.ne',
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hδ' hpos,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ * (m i + (τ : ℝ))),
    mul_nonneg (mul_nonneg hε.le hpos) (by positivity : (0 : ℝ) ≤ m i + τ)]

end BCHM.Comparison

namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {L : Prime X}

theorem retainedCrossingCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (C : Crossing D) (hs : 0 ≤ D.ρ) : Retained C := by
  obtain ⟨N,hN⟩ := reducedPrime D.S
  exact Retention.retained C hs N.comparison hN (Retention.normalizedDimension N)

variable {J : PencilWeights C} {G : Cut C} {B : Pencil J}
variable {m : ℕ} {F : Fan m}
end BCHM.Comparison
end
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

theorem lowerComparisonCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (V : Chart M D) (S : ShiftTest M)
    (C Ξ : Divisor M.T) (hm : StrictMargins V S C Ξ)
    (e : ℕ) (he : 0 < e) (hc : Cartier ((p^e-1) • (S.K.K+Ξ)))
    (ha : Approximable A V.r V.B V.H) :
    ∃ I : M.T.S.IdealSheafData,
      (∀ x, SurjectiveTrace S.K Ξ (p^e) x → x ∉ I.support) ∧
      ∃ i₀, ∀ i ≥ i₀, GeneratedProduct I (S.C i+C) ∧
        IdealSections I (S.C i+C) ⊆ M.system S.J.J (S.m i) := by
  obtain ⟨hC,hΞ,hpos,P,P',R,H,hP,hP',hR,hH,hr,hs⟩ := hm
  have := A.affine
  have := A.finite
  have hu := isAffine_of_isAffineHom A.base
  have ht : Cartier ((1 - ((p^e : ℕ) : ℝ)) • (S.K.K + Ξ)) := by
    have hp' : 1 ≤ p^e := pow_pos hp.pos _
    have heq : (1 - ((p^e : ℕ) : ℝ)) • (S.K.K + Ξ) =
        (-1 : ℤ) • ((p^e-1) • (S.K.K + Ξ)) := by
      rw [neg_one_zsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub hp',Nat.cast_one,
        ← neg_smul,neg_sub]
    rw [heq]
    exact cartierInt hc _
  obtain ⟨I,hI,hg⟩ := uniformTrace hp he _ M.τ.projective hu M.normal S.K Ξ hpos hΞ ht
  obtain ⟨m,hm⟩ := hg (fun i => S.C i+C) (fun i => cartierAdd (S.cartier i) hC) (S.growth hC)
  obtain ⟨η,c,N,hη,hc',hN⟩ := S.late V (P' := P') hr fun Q hQ => hs Q
    (hQ.imp_right fun h => h.imp_right Or.inl)
  refine ⟨I,hI,max m N,fun i hi => ?_⟩
  obtain ⟨hb,E,he',h⟩ := hN i (le_of_max_le_right hi)
  obtain ⟨hgen,hsec⟩ := hm i (le_of_max_le_left hi)
  exact ⟨hgen,fun f hf => S.includeSection hp he V ha hC hP hP' hR hH hr
    (fun Q hQ => hs Q (.inr (.inr (.inr hQ)))) hη hb hc' he' h f (fun j => hsec j f hf)⟩

end BCHM.Comparison
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X Y Z U : Variety k} {n : ℕ} {A : Setup k n}
    {M : Envelope A} {D : Divisor M.V} {i : ℕ}

theorem baseApproximationCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : 2 ≤ n) (range : ThroughChar p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧ Nonempty (Chart M D) ∧ ∀ H, PullsTo M.π M.H H →
      Approximable A (Resolution.compose M.r M.μ) D H := by
  obtain ⟨D, hD, hD0, hprep⟩ := prepareChartsCritical hp A range M
  obtain ⟨i, hi, hi'⟩ := A.index
  have hi₀ : Allowed A i := ⟨hi, hi'⟩
  obtain ⟨U, _, _, _, _, _, _, hfree⟩ := hprep 1 (fun _ => i) (fun _ => hi₀)
  obtain ⟨N₀, hn₀, hs₀⟩ := hfree 0
  refine ⟨D, hD, hD0, ⟨U⟩, fun H hh => ?_⟩
  obtain ⟨H', hh', hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (ampleReal M.ample)
  have heq : H' = H := Finsupp.ext (fun E => (hh' E).unique (hh E) M.normal)
  subst H'
  obtain ⟨c, hc, hgap⟩ := U.freeGap hn₀ hs₀ hD hh hr
  intro ε hε
  let t := ε / 2 / (c+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (c+1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j, hj, hdir⟩ := U.improvingDegree hn₀ t ht
  obtain ⟨V, E, _, he, heB, heq, hamp, hfree'⟩ :=
    hprep 2 ![i,j] (by intro l; fin_cases l; exact hi₀; exact hj)
  obtain ⟨N, hn, hs⟩ := hfree' 0
  obtain ⟨L, hl, hsL⟩ := hfree' 1
  change FreePart A V.r i N at hn
  change FreePart A V.r j L at hl
  let G := V.H - N + E
  have hgn : 0 ≤ G := add_nonneg (sub_nonneg.mpr (V.freeLe hn)) he
  have hgs : G.support = V.B.support := by
    ext Q
    constructor
    · intro hQ
      by_contra h
      have h1 : V.H Q = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.2.2 a) h)
      have h2 : N Q = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hs a) h)
      have h3 : E Q = 0 := Finsupp.notMem_support_iff.mp (by rwa [heq])
      exact Finsupp.mem_support_iff.mp hQ (by simp [G, h1, h2, h3])
    · intro hQ
      have hpos : 0 < E Q := lt_of_le_of_ne (he Q)
        (Finsupp.mem_support_iff.mp (show Q ∈ E.support by rwa [heq])).symm
      exact Finsupp.mem_support_iff.mpr (add_pos_of_nonneg_of_pos
        (sub_nonneg.mpr (V.freeLe hn Q)) hpos).ne'
  obtain ⟨b, ⟨⟨hb, hb'⟩, ha⟩, hmin⟩ := leastParameter V i N E hn he hgs.le
  have hbt : b < t := by
    by_contra! h
    have hpos := ht.trans_le h
    obtain ⟨x, hx, hxb, ha'⟩ := improveParameterCritical hp range V G L b hpos hgs hgn
      (V.segmentAmple hn hamp b hpos hb') ha j hl hsL (hdir V N L E hn hl he heq b h)
    exact hxb.not_ge (hmin ⟨⟨hx, hxb.le.trans hb'⟩, ha'⟩)
  have hle : V.H - c • V.B ≤ N :=
    belowLeFree V.normal (V.real _) (belowAlong M.normalV V.normal V.h V.r V.over
      (realSub hr (realSmul (realCartier hD) c)) (V.shift hh _) hgap) hn
  obtain ⟨l, hallow, hbelow⟩ := ha (ε/2) (half_pos hε)
  refine ⟨l, hallow, belowDescend M.normalV V.normal V.h V.r V.over
    (realSub hr (realSmul (realCartier hD) ε)) (V.shift hh ε)
    (belowMono V hbelow (fun Q => ?_))⟩
  have h1 := hle Q
  have h2 := heB Q
  have h3 : 0 ≤ G Q := hgn Q
  have h4 : 0 ≤ V.B Q := V.bad.2.1 Q
  change (V.H - ε • V.B) Q ≤ (V.H - b • G - (ε/2) • V.B) Q
  simp only [G, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h3 ⊢
  have h5 := mul_le_mul_of_nonneg_left h1 ht.le
  have h6 := mul_le_mul_of_nonneg_left h2 ht.le
  linarith only [h5, h6, mul_le_mul_of_nonneg_right hbt.le h3,
    congrArg (fun x : ℝ => x * V.B Q) ht']

end BCHM.Comparison
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {A : Setup k n}

theorem someChartCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : 2 ≤ n) (range : ThroughChar p A.X) (M : Envelope A) :
    ∃ (D : Divisor M.V) (V : Chart M D), Approximable A V.r V.B V.H := by
  obtain ⟨D, hc, _, ⟨V⟩, ha⟩ := baseApproximationCritical hp hd range M
  obtain ⟨H, hh, hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  refine ⟨D, V, fun ε hε => ?_⟩
  obtain ⟨m, hm, hb⟩ := ha H hh ε hε
  exact ⟨m, hm, belowAlong M.normalV V.normal V.h V.r V.over
    (Session1.realSub hr (Session1.realSmul (Session1.realCartier hc) ε)) (V.shift hh ε) hb⟩

end BCHM.Comparison
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W S Y Z : Variety k}
variable {r : ℕ}
variable {n : ℕ}
variable {L : Prime X}
variable {A : Setup k n}

theorem uniformApproximationCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε →
      ∃ l : ℕ, 0 < l ∧ Cartier (l • A.P) ∧ ∀ m : ℕ, 0 < m → l ∣ m →
        ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y M.V) (E : Prime Y)
        (H' : Divisor M.V) (b d : ℝ), PullsTo M.π M.H H' →
          PullbackCoeff h H' E b → PullbackCoeff h D E d →
          ∃ a ∈ Orders A (fun s => ord E (h.pull (M.μ.pull (M.r.pull s)))) m,
            0 ≤ a + (m : ℝ) * b ∧ a + (m : ℝ) * b ≤ m * ε * d := by
  obtain ⟨D, hc, hz, _, ha⟩ := baseApproximationCritical hp hd range M
  obtain ⟨H, hh, hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  refine ⟨D, hc, hz, fun ε hε => ?_⟩
  obtain ⟨l, hl, hb⟩ := ha H hh ε hε
  refine ⟨l, hl.1, hl.2, fun m hm hdiv Y hy g E H' b d hh' hb' hd' => ?_⟩
  have heq : H' = H := Finsupp.ext (fun Q => (hh' Q).unique (hh Q) M.normal)
  subst H'
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hl'⟩ := belowMultiple hb m hdiv Y hy g E _
    (coeffSub hb' (coeffSmul hd' ε))
  have hs' : s ≠ 0 := (map_ne_zero _).mp hs0
  have hcart : Cartier (m • A.P) := by
    obtain ⟨u, hu⟩ := hdiv
    rw [hu, mul_comm, mul_smul]
    exact cartierNat hl.2 u
  have hmem : ord E (g.pull (M.μ.pull (M.r.pull s))) ∈
      Orders A (fun t => ord E (g.pull (M.μ.pull (M.r.pull t)))) m := ⟨s, hs, hs', rfl⟩
  refine ⟨_, hmem, M.upper Y hy g E m hm hcart H b hh hb' _ hmem, ?_⟩
  change (ord E (g.pull (M.μ.pull (M.r.pull s))) : ℝ) + m * (b - ε*d) ≤ 0 at hl'
  linarith only [hl']

theorem effectiveGraphErrorCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (M : Envelope A)
    (P : Divisor A.S) (PZ : Divisor M.Z) (PV H : Divisor M.V)
    (hr : Restriction A.ν.ι A.P P) (hz : PullsTo M.r P PZ)
    (hv : PullsTo M.μ PZ PV) (hh : PullsTo M.π M.H H) : 0 ≤ PV-H := by
  obtain ⟨i, hi, _, hi' , _⟩ := (show Restriction A.ν.ι A.P P from hr)
  have hc : QCartier P := ⟨i, hi, hi'⟩
  have hreal : RCartier P := by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀
      (by positivity : (i : ℝ) ≠ 0), one_smul] using
      Session1.realSmul (Session1.realCartier hi') (i : ℝ)⁻¹
  let a := Resolution.compose M.r M.μ
  have hPV : PullsTo a P PV := PullsTo.compose rfl A.ν.normal M.crepant.2.2.2.1.1 hz hv hreal
  obtain ⟨D, hD, hzD, h⟩ := uniformApproximationCritical hp A hn hd M
  intro E
  change 0 ≤ (PV - H) E
  rw [Finsupp.sub_apply, sub_nonneg]
  by_contra! hlt
  let ε := (H E - PV E) / (D E + 1)
  have hpos : 0 ≤ D E := hzD E
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hstrict : ε * D E < H E - PV E := by
    have he : ε * (D E + 1) = H E - PV E := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨m, hm, _, hl⟩ := h ε hε
  let g := Modification.identity M.V
  obtain ⟨b, hb⟩ := coeffExists g E (show RCartier H from by
    obtain ⟨H', hH', hcart, _⟩ := pullbackExists M.normal M.normalV M.π M.H
      (Session1.ampleReal M.ample)
    have heq : H = H' := Finsupp.ext (fun P => (hh P).unique (hH' P) M.normal)
    rwa [heq])
  obtain ⟨d, hd'⟩ := coeffExists g E (Session1.realCartier hD)
  obtain ⟨_, ⟨s, ⟨f, hf, hs⟩, hs0, rfl⟩, _, hle⟩ :=
    hl m hm (dvd_refl m) M.V M.normalV g E H b d hh hb hd'
  rw [identityCoeff H E hb, identityCoeff D E hd'] at hle
  have hloc : Local (m • P) (a.f E.val) s := .inr fun Q _ =>
    restrictionOrder A.normalX A.ν.ι Q s hs0 (hf _) hs (restrictionNat hr m)
  have hge := pulledSectionOrder A.ν.normal M.normalV a E _ hc (hPV E) m hloc hs0
  rw [← M.r.pull_comp M.μ a rfl s] at hge
  change (ord E (M.μ.pull (M.r.pull s)) : ℝ) + m * H E ≤ m * ε * D E at hle
  linarith only [hge, hle, mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < m)]

theorem subboundaryDiscrepanciesCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (M : Envelope A) (K Λ : Divisor M.T)
    (KV : Divisor M.V) (hk : IsCanonical KV) (hz : PushesTo M.μ KV M.KZ)
    (ht : PushesTo M.π KV K) (B : Divisor A.X) (c : ℚ) (hb : TestBoundary A B c)
    (h : M.transfer (A.K.K + A.L.divisor + B) c (K+Λ)) :
    SubPair K Λ ∧ Klt K Λ := by
  have hs : SubPair K Λ :=
    ⟨M.normal,canonicalPush M.π M.normalV M.normal hk ht,transferReal h⟩
  refine ⟨hs,?_⟩
  obtain ⟨P,hr,_,hr'⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  have hnZ := M.crepant.2.2.2.1.1
  obtain ⟨PZ,hz',hz'',_⟩ := pullbackExists A.ν.normal hnZ M.r P hr'
  obtain ⟨PV,hv,_,_⟩ := pullbackExists hnZ M.normalV M.μ PZ hz''
  obtain ⟨H,hh,_,_⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  have he := effectiveGraphErrorCritical hp hd hn M P PZ PV H hr hz' hv hh
  let r := Resolution.compose M.r M.μ
  have hpv : PullsTo r P PV := PullsTo.compose rfl A.ν.normal hnZ hz' hv hr'
  obtain ⟨R,hR,_,_⟩ := pullbackExists A.ν.normal M.normalV r (A.R.K+A.Δ) A.klt.1.2.2
  obtain ⟨J,hj,hc,_⟩ := pullbackExists M.normal M.normalV M.π (K+Λ) hs.2.2
  apply kltOnGraph M hk hz ht hs hj hc hR
  rcases le_or_gt 0 c with hpos | hneg
  · exact h.graphBound hpos hb.2.1 hr hpv hh hj he hR
  obtain ⟨Λ',h'⟩ := boundaryTransfer M K
  obtain ⟨J',hj',_,_⟩ := pullbackExists M.normal M.normalV M.π (K+Λ') (transferReal h')
  have hle := (h'.sub h).effective (sub_pos.mpr (hneg.trans A.positive))
    (sub_nonneg.mpr (add_le_add_right hb.2.1 _))
  refine le_trans ?_ (h'.graphBound A.positive.le le_rfl hr hpv hh hj' he hR)
  exact fun E => sub_nonneg.mp ((coeffSub (hj' E) (hj E)).nonneg M.normal hle)

theorem traceCeilingCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) (M : Envelope A)
    (J : Shift A) (G : Divisor M.T) (hg : M.transfer J.J J.θ G)
    (K Λ : Divisor M.T) (K' : Divisor M.V) (hk : IsCanonical K')
    (hz : PushesTo M.μ K' M.KZ) (ht : PushesTo M.π K' K)
    (B : Divisor A.X) (q : ℚ) (hb : TestBoundary A B q)
    (htest : M.transfer (A.K.K + A.L.divisor + B) q (K+Λ))
    (m : ℕ → ℕ) (hm : StrictMono m) (C : ℕ → Divisor M.T) (hc : ∀ i, Cartier (C i))
    (V : Divisor M.T) (hv : RCartier V) (H : Fin r → Divisor M.T) (hh : ∀ i, Cartier (H i))
    (u : ℕ → Fin r → ℝ) (hu : ∀ ε : ℝ, 0 < ε → ∃ i₀, ∀ i ≥ i₀, ∀ j, |u i j| < ε)
    (he : ∀ i, m i • M.H + G - C i = V + ∑ j, u i j • H j) (E : Prime M.T) :
    ∃ i₀, ∀ i ≥ i₀, C i E + (⌈V E - Λ E⌉ : ℝ) ≤ (m i : ℝ) * M.H E + G E := by
  obtain ⟨D, W, hW⟩ := someChartCritical hp hd range M
  have hK := (subboundaryDiscrepanciesCritical hp range hd M K Λ K' hk hz ht B q hb htest).1.2.1
  have hdim : topologicalKrullDim M.T.S = n := by
    rw [← modificationDim M.π, modificationDim M.μ, modificationDim M.r, A.R.dim]
  obtain ⟨F, hF⟩ := frameOfCanonical K hK hdim
  subst K
  let S : ShiftTest M := ⟨J, G, hg, F, Λ, B, q, hb, htest, ⟨K', hk, hz, ht⟩,
    m, hm, C, hc, V, hv, fun i => ∑ j, u i j • H j, he, r, H, u, hh, fun _ => rfl, hu⟩
  let t := (⌈V E - Λ E⌉ : ℝ) - V E + Λ E
  have hlt : t < 1 := by unfold t; linarith [Int.ceil_lt_add_one (V E - Λ E)]
  obtain ⟨e, Ξ, he', hq, hΞ, htx, _, hcart, hsurj⟩ := traceAtPrime hp M F E t hlt
  have hpos : 0 < p^e - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt he'.ne')
  obtain ⟨L, hL, hmar⟩ := marginAtPrime W S E Ξ hq hΞ ⟨_, hpos, hcart⟩ htx
  obtain ⟨I, hi, i₀, hgen⟩ := lowerComparisonCritical hp range hd W S L Ξ hmar e he' hcart hW
  obtain ⟨j, hj⟩ := exists_nat_gt (-J.θ)
  refine ⟨max i₀ j, fun i h => ?_⟩
  obtain ⟨hg', hsub⟩ := hgen i ((le_max_left _ _).trans h)
  have hj' : (j : ℚ) ≤ m i := by exact_mod_cast ((le_max_right _ _).trans h).trans (hm.id_le i)
  have hm' : 0 < (((m i : ℕ) : ℤ) : ℚ) + J.θ := by push_cast; linarith
  have hbound := generatedBound M.normal E I (hi _ hsurj) (C i+L) ((m i : ℤ) • M.H + G)
    (cartierAdd (hc i) hmar.1) hg' (hsub.trans (positiveWeights M J G hg _ hm'))
  change L E = (⌈V E - Λ E⌉ : ℝ) at hL
  simpa only [Finsupp.add_apply, hL, Finsupp.smul_apply, zsmul_eq_mul,
    Int.cast_natCast] using hbound

theorem sharpTargetExistsCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (M : Envelope A) (hq : QCartier M.H) :
    ∃ T : Target A, SharpTarget T := by
  obtain ⟨P, hr, _, hr'⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  have hnZ := M.crepant.2.2.2.1.1
  obtain ⟨PZ, hz, hz', _⟩ := pullbackExists A.ν.normal hnZ M.r P hr'
  obtain ⟨PV, hv, _, _⟩ := pullbackExists hnZ M.normalV M.μ PZ hz'
  obtain ⟨H, hh, _, _⟩ := pullbackExists M.normal M.normalV M.π M.H (Session1.ampleReal M.ample)
  have heff := effectiveGraphErrorCritical hp hd hn M P PZ PV H hr hz hv hh
  obtain ⟨KV, ⟨hk, hK⟩, _⟩ := canonicalLift M.μ hnZ M.normalV M.KZ M.crepant.1
  obtain ⟨K, ht, _⟩ := pushforwardUnique M.π M.normal M.normalV KV
  obtain ⟨Λ, hΛ⟩ := boundaryTransfer M K
  have hB : TestBoundary A A.B A.coeff := ⟨A.adj.2.2.1, le_rfl, A.Bq, A.relation⟩
  have hcan := (subboundaryDiscrepanciesCritical hp hd hn M K Λ KV hk hK ht A.B A.coeff hB hΛ).1.2.1
  have hdim : topologicalKrullDim M.T.S = n := by
    rw [← modificationDim M.π, modificationDim M.μ, modificationDim M.r, A.R.dim]
  obtain ⟨F, hF⟩ := frameOfCanonical K hcan hdim
  subst K
  let r := Resolution.compose M.r M.μ
  have hpv : PullsTo r P PV := PullsTo.compose rfl A.ν.normal hnZ hz hv hr'
  let T : Target A := ⟨M.T, M.normal, M.τ, M.H, hq, M.ample, M.V, M.normalV, r, M.π,
    (Category.assoc _ _ _).trans M.comm, PV-H, heff, ⟨P, PV, H, hr, hpv, hh, rfl⟩,
    F, ⟨KV, hk, PushesTo.compose rfl A.ν.normal hnZ M.crepant.2.1 hK, ht⟩⟩
  obtain ⟨D, hc, hD, _, happ⟩ := baseApproximationCritical hp hn hd M
  refine ⟨T, ?_⟩
  intro Y hy a E q hq' b hb
  constructor
  · rintro _ ⟨m, _, hm, _, ⟨s, hs, rfl⟩, hs0, rfl⟩
    have hs' : s ∈ Image A.ν (((m : ℚ) : ℝ) • A.P) := by
      simpa only [Rat.cast_natCast, Nat.cast_smul_eq_nsmul, natCast_zsmul, add_zero] using hs
    have hloc : Local (m • M.H) (a.f E.val) (T.transport s) := by
      refine .inr fun Q _ => ?_
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      change 0 ≤ (ord Q (M.field s) : ℝ) + m * M.H Q
      simpa only [Rat.cast_natCast] using rationalOrder M Q m
        (by exact_mod_cast hm) s hs' ((map_ne_zero _).mp hs0)
    have h := pulledSectionOrder M.normal hy a E b hq hb m hloc hs0
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro x hx
    by_contra! hlt
    obtain ⟨Z, c, d, hn', he⟩ := commonModel M.normal M.π a
    obtain ⟨Q, hQ, _⟩ := d.primeOver hy E
    obtain ⟨v, hval⟩ := coeffExists c Q (Session1.realCartier hc)
    have hv' := hval.nonneg M.normalV hD
    let ε := (x+b)/(v+1)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hstrict : ε*v < x+b := by
      have hdiv : ε*(v+1) = x+b := div_mul_cancel₀ _ (by positivity)
      linarith
    let u := Resolution.compose a d
    have hcomp : PullbackCoeff u M.H Q b := by
      obtain ⟨W, l, t, f, hw, hf, hH, heq⟩ := hb
      refine ⟨W, l, t, f, ?_, hf, hH, ?_⟩
      · change a.f (d.f Q.val) ∈ W
        rwa [hQ]
      · change b = ∑ j, t j * (ord Q (d.pull (a.pull (f j))) : ℝ)
        simpa only [d.ord_pull hy hn' Q E hQ] using heq
    have hcb := (pullCoeffComposite (c := u) he M.normal M.normalV
      (Session1.ampleReal M.ample) hh Q b).mpr hcomp
    obtain ⟨l, hl, hbelow⟩ := happ H hh ε hε
    obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hbound⟩ :=
      belowMultiple hbelow (l*q) (dvd_mul_right _ _) Z hn' c Q _
        (coeffSub hcb (coeffSmul hval ε))
    have hm : 0 < l*q := Nat.mul_pos hl.1 hq'
    have hres : T.transport s ∈ Restricted T 0 (l*q : ℕ) :=
      ⟨s, by simpa only [natCast_zsmul, add_zero] using hs, rfl⟩
    have hle : x ≤ (ord E (a.pull (T.transport s)) : ℝ) / (l*q : ℕ) :=
      hx ⟨_, _, hm, dvd_mul_left _ _, hres, (map_ne_zero _).mpr ((map_ne_zero _).mp hs0), rfl⟩
    have hfield : d.pull (a.pull (T.transport s)) = c.pull (r.pull s) := by
      change u.pull (T.transport s) = _
      rw [← M.π.pull_comp c u he]
      change c.pull (M.π.pull (M.π.pull.symm (r.pull s))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < (l*q : ℕ)),
      ← d.ord_pull hy hn' Q E hQ, hfield] at hle
    change (ord Q (c.pull (r.pull s)) : ℝ) + (l*q : ℕ) * (b - ε*v) ≤ 0 at hbound
    linarith only [hbound, hle,
      mul_lt_mul_of_pos_left hstrict (by exact_mod_cast hm : (0 : ℝ) < (l*q : ℕ))]

theorem rationalEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) (M : Envelope A) :
    QCartier M.H := by
  have hreal := Session1.ampleReal M.ample
  refine rationalSystem M.H hreal ?_
  have hB : TestBoundary A A.B A.coeff :=
    ⟨A.adj.2.2.1, le_rfl, A.Bq, A.relation⟩
  obtain ⟨KV, ⟨hk, hz⟩, _⟩ := canonicalLift M.μ M.crepant.2.2.2.1.1 M.normalV M.KZ M.crepant.1
  obtain ⟨K, ht, _⟩ := pushforwardUnique M.π M.normal M.normalV KV
  obtain ⟨Λ, hΛ⟩ := boundaryTransfer M K
  have hklt := (subboundaryDiscrepanciesCritical hp range hd M K Λ KV hk hz ht A.B A.coeff hB hΛ).2
  obtain ⟨K₀, _, hK, hc⟩ := hklt M.T M.normal (Modification.identity M.T)
  let J : Shift A := ⟨0, 0, fun _ => ⟨0, by simp⟩, rfl,
    ⟨1, 1, one_pos, one_ne_zero, fun _ => by simp [ord]⟩⟩
  have hg : M.transfer J.J J.θ 0 := by
    refine ⟨1, 1, 1, one_pos, ⟨one_ne_zero, fun _ => by simp [J, ord]⟩,
      ⟨1, map_one _, map_one (A.ν.ι.stalkMap _).hom⟩, ?_⟩
    simp [Principal, J, ord]
  obtain ⟨r, x, H, hh, he⟩ := hreal
  intro E
  obtain ⟨d, hd', hlt⟩ := hc E
  rw [identityCoeff _ _ hd', Finsupp.add_apply, hK E E rfl, add_comm 1] at hlt
  have hlt' := (add_lt_add_iff_left _).mp hlt
  choose w hw using fun j => integralOfCartier (hh j) E
  have hsum : M.H E = ∑ j, (w j : ℝ) * x j := by
    rw [he, Finset.sum_apply']
    exact Finset.sum_congr rfl fun j _ => by simp [hw, mul_comm]
  rw [hsum]
  apply coefficientRational x w (Λ E) hlt'
  intro m a hm ha
  let C (i : ℕ) := ∑ j, a i j • H j
  have hC (i : ℕ) : Cartier (C i) :=
    cartierSum _ _ (fun j => cartierInt (hh j) _)
  let u (i : ℕ) (j : Fin r) := (m i : ℝ) * x j - a i j
  have eq (i : ℕ) : m i • M.H + 0 - C i = (0 : Divisor M.T) + ∑ j, u i j • H j := by
    simp only [he, C, u, add_zero, zero_add, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Int.cast_smul_eq_zsmul ℝ, ← mul_smul, sub_smul, Finset.sum_sub_distrib]
  obtain ⟨i₀, hi₀⟩ := traceCeilingCritical hp A hd range M J 0 hg K Λ KV hk hz ht A.B A.coeff
    hB hΛ m hm C hC 0 Session1.realZero H hh u ha eq E
  refine ⟨i₀, fun i hi => ?_⟩
  have hbound := hi₀ i hi
  rw [Finsupp.zero_apply, zero_sub, add_zero, add_comm, ← le_sub_iff_add_le] at hbound
  convert hbound using 1
  simp only [hsum, C, Finset.sum_apply', Finsupp.smul_apply, zsmul_eq_mul, hw,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem shiftedBoundsOfEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T) (J : Shift A) (candidate : Envelope A) :
    ∃ G, Shifted T J.J J.θ G ∧ (0 ≤ J.J → 0 ≤ G) ∧
    ∀ B c, TestBoundary A B c → ∃ Λ, ComparedBoundary T B c Λ ∧ KltPair T.K.K Λ ∧
      ∀ m : ℤ, FractionBound (m • T.H + G) Λ := by
  let M := candidate
  obtain ⟨W, a, b, hw, he⟩ := commonModel A.ν.normal M.r T.r
  let N := sharpEnvelope T M a b ht hw he
  obtain ⟨KV,hk,hz,hπ⟩ := sharpCanonical T M a b hw he
  obtain ⟨G,hg⟩ := shiftExists T J.J J.θ J.avoids J.rel
  refine ⟨G, hg, SharpTarget.effective T ht hg, fun B c hb => ?_⟩
  have hzero : B A.L = 0 :=
    le_antisymm ((hb.2.1 A.L).trans_eq A.adj.2.1) (hb.1 A.L)
  obtain ⟨L,hl⟩ := shiftExists T (A.K.K + A.L.divisor + B) c
    (by simp [Prime.divisor,A.adj.1.1,hzero]) hb.2.2.2
  let Λ := L-T.K.K
  have hL : Shifted T (A.K.K + A.L.divisor + B) c (T.K.K+Λ) := by
    rwa [show T.K.K+Λ = L by unfold Λ; abel]
  have h₁ := sharpTransfer T M a b ht hw he hL
  obtain ⟨hpair, hklt⟩ := subboundaryDiscrepanciesCritical hp hd hn N T.K.K Λ KV hk hz hπ B c hb h₁
  obtain ⟨d, hd', hc⟩ := T.index
  have frac (m : ℤ) : FractionBound (m • T.H + G) Λ := by
    have eq {Y : Variety k} (D P : Divisor Y) :
        m • P + D - ((m + J.θ : ℚ) : ℝ) • P = D - (J.θ : ℝ) • P := by
      rw [Rat.cast_add, Rat.cast_intCast, add_smul, Int.cast_smul_eq_zsmul]
      abel
    let J' : Shift A := ⟨m • A.P + J.J, m + J.θ, fun Q => by
        obtain ⟨x,hx⟩ := A.integral Q
        obtain ⟨y,hy⟩ := J.integral Q
        exact ⟨m*x+y, by simp [hx,hy,zsmul_eq_mul]⟩,
      by simp [A.Pavoids,J.avoids], by rw [eq]; exact J.rel⟩
    let R := m • T.H + G
    have hr : N.transfer J'.J J'.θ R := by
      obtain ⟨l,f,s,hpos,hf,hs,hg'⟩ := sharpTransfer T M a b ht hw he hg
      refine ⟨l,f,s,hpos,?_,hs,?_⟩
      · change Principal (l • (m • A.P + J.J - ((m + J.θ : ℚ) : ℝ) • A.P)) f
        rw [eq]
        exact hf
      · change Principal (l • (m • T.H + G - ((m + J.θ : ℚ) : ℝ) • T.H)) _
        rw [eq]
        exact hg'
    have hR : RCartier R := by
      obtain ⟨l,hl',hl''⟩ := hg.1
      apply Session1.realAdd _ (realOfIndex _ l hl' hl'')
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Session1.realSmul (Session1.ampleReal T.ample) _
    intro E
    obtain ⟨i,hi⟩ := traceCeilingCritical hp A hn hd N J' R hr T.K.K Λ KV hk hz hπ B c hb h₁
      (fun i => i*d) (fun i j hij => Nat.mul_lt_mul_of_pos_right hij hd')
      (fun i => (i*d) • T.H) (fun i => by rw [mul_smul]; exact cartierNat hc _)
      R hR (r := 0) (fun _ => 0) (fun _ => cartierZero) (fun _ _ => 0)
      (fun _ _ => ⟨0, fun _ _ j => Fin.elim0 j⟩)
      (fun i => by
        change (i*d) • T.H + R - (i*d) • T.H = R + ∑ _ : Fin 0, (0 : ℝ) • (0 : Divisor T.T)
        simp) E
    apply (ceilingTest (R E) (Λ E) (SharpTarget.kltBound T.normal hklt E)).1.mp
    have h := hi i le_rfl
    change ((i*d) • T.H) E + (⌈R E - Λ E⌉ : ℝ) ≤ ((i*d : ℕ) : ℝ)*T.H E + R E at h
    rw [Finsupp.smul_apply, nsmul_eq_mul] at h
    exact (add_le_add_iff_left _).mp h
  refine ⟨Λ, ⟨hb,hL⟩, ⟨hpair,fun E => ?_,hklt⟩,frac⟩
  exact (sub_nonneg.mpr (Int.floor_le _)).trans (frac 0 E)

theorem localGeneratorOfEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ)
    (x : T.T.S) (hx : GoodPoint p T x) (s : T.T.F) (hs : Local (r • T.H + G) x s) (candidate : Envelope A) :
    ∃ (I : T.T.S.IdealSheafData) (C : Divisor T.T), Cartier C ∧ ProductAt I C x s ∧
      (∀ y f, ProductAt I C y f → Local (r • T.H + G) y f) ∧
      ∃ N : ℕ, ∀ m ≥ N,
        IdealSections I ((m*d) • T.H + C) ⊆ Restricted T J.J (r + ((m*d : ℕ) : ℤ)) := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨C,hC,hCs,hcle⟩ := LocalTest.capture T.normal T.ample hs
  obtain ⟨_,_,_,h⟩ := shiftedBoundsOfEnvelopeCritical hp hd hn T ht J candidate
  obtain ⟨B,c,Λ,hB,hΛ,hsp⟩ : ∃ B c Λ, ComparedBoundary T B c Λ ∧
      KltPair T.K.K Λ ∧ Splits p T.K Λ x := by
    rcases hx with hx|⟨B,c,Λ,hB,hsp⟩
    · obtain ⟨Λ,hB,hΛ,_⟩ := h A.B A.coeff ⟨A.adj.2.2.1,le_rfl,A.Bq,A.relation⟩
      exact ⟨_,_,Λ,hB,hΛ,LocalTest.splitCodimOne hp T.normal T.K Λ
        (SharpTarget.kltBound T.normal hΛ.2.2) hx⟩
    obtain ⟨Λ',hB',hΛ',_⟩ := h B c hB.1
    have he : Λ = Λ' := add_left_cancel (shiftedUnique hB.2 hB'.2)
    subst Λ'
    exact ⟨B,c,Λ,hB,hΛ',hsp⟩
  let M := candidate
  obtain ⟨W,a,b,hw,he⟩ := commonModel A.ν.normal M.r T.r
  let N := sharpEnvelope T M a b ht hw he
  have eq {Y : Variety k} (D P : Divisor Y) :
      r • P + D - ((r + J.θ : ℚ) : ℝ) • P = D - (J.θ : ℝ) • P := by
    rw [Rat.cast_add,Rat.cast_intCast,add_smul,Int.cast_smul_eq_zsmul]
    abel
  let J' : Shift A := ⟨r • A.P + J.J,r + J.θ,fun Q => by
      obtain ⟨m,hm⟩ := A.integral Q
      obtain ⟨l,hl⟩ := J.integral Q
      exact ⟨r*m+l,by simp [hm,hl,zsmul_eq_mul]⟩,
    by simp [A.Pavoids,J.avoids],by rw [eq]; exact J.rel⟩
  let G' := r • T.H + G
  have hG' : N.transfer J'.J J'.θ G' := by
    obtain ⟨l,f,t,hl,hf,ht',hg'⟩ := sharpTransfer T M a b ht hw he hg
    refine ⟨l,f,t,hl,?_,ht',?_⟩
    · change Principal (l • (r • A.P + J.J - ((r + J.θ : ℚ) : ℝ) • A.P)) f
      rw [eq]; exact hf
    · change Principal (l • (r • T.H + G - ((r + J.θ : ℚ) : ℝ) • T.H)) _
      rw [eq]; exact hg'
  let S : ShiftTest N := ⟨J',G',hG',T.K,Λ,B,c,hB.1,sharpTransfer T M a b ht hw he hB.2,
    sharpCanonical T M a b hw he,fun i => i*d,fun i j hij => Nat.mul_lt_mul_of_pos_right hij hd',
    fun i => (i*d) • T.H,fun i => by rw [mul_smul]; exact cartierNat hc _,
    G',transferReal hG',fun _ => 0,fun i => by
      change (i*d) • T.H + G' - (i*d) • T.H = G' + 0
      abel,0,fun _ => 0,fun _ _ => 0,fun _ => cartierZero,fun i => by simp,
    fun _ _ => ⟨0,fun _ _ j => Fin.elim0 j⟩⟩
  obtain ⟨D,V,hV⟩ := someChartCritical hp hn hd N
  obtain ⟨e,Ξ,he',hm,hcart,hsurj⟩ := V.localMargin hp S x hΛ.2.1 hsp C hC hcle
  obtain ⟨I,hi,i₀,hgen⟩ := lowerComparisonCritical hp hd hn V S C Ξ hm e he' hcart hV
  refine ⟨I,C,hC,LocalTest.product (hi x hsurj) hCs,fun y f hf =>
    localMono hcle (localOfProduct T.normal hf),i₀,fun m hm f hf => ?_⟩
  obtain ⟨t,ht',he'⟩ := (hgen m hm).2 hf
  refine ⟨t,?_,?_⟩
  · change t ∈ Image A.ν ((r + ((m*d : ℕ) : ℤ)) • A.P + J.J)
    rw [add_smul,add_assoc,add_left_comm]
    exact ht'
  · change (Resolution.compose T.π b).pull.symm (a.pull (M.r.pull t)) = f at he'
    rw [← graphField T M a b he t,RingEquiv.symm_apply_apply] at he'
    exact he'

open Lattice in
theorem conductorResidueOfEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ) (candidate : Envelope A) :
    ∃ (I : T.T.S.IdealSheafData) (N : ℕ), ConductorAway p T I ∧ ∀ m ≥ N,
      let l := r + ((m*d : ℕ) : ℤ)
      IdealSections I (l • T.H + G) ⊆ Restricted T J.J l := by
  have := A.finite
  have := A.affine
  let D := r • T.H + G
  let H := d • T.H
  let P (M : Lattice T.T 1) := ∃ a : ℕ, ∀ m ≥ a, ∀ s : T.T.F,
    (∀ y, Twist M (m • H) y (fun _ => s)) → s ∈ Restricted T J.J (r + ((m*d : ℕ) : ℤ))
  have hv (x : T.T.S) (hx : GoodPoint p T x) (v : Fin 1 → T.T.F)
      (h : v ∈ (divisorial T.normal D).stalk x) :
      ∃ M, P M ∧ v ∈ M.stalk x := by
    obtain ⟨I,C,hC,hs,_,a,ha⟩ := localGeneratorOfEnvelopeCritical hp hd hn T ht J G hg d hd' hc r x hx (v 0) h candidate
    refine ⟨(ideal I).twist T.normal C hC,⟨a,fun m hm s h => ha m hm ?_⟩,
      (ideal_twist T.normal hC _).mpr hs⟩
    rw [mul_smul,add_comm]
    intro y
    exact (ideal_twist T.normal (cartierAdd hC (cartierNat hc m)) _).mp
      (((ideal I).twist_add T.normal hC (cartierNat hc m)).mpr (h y))
  obtain ⟨l,M,hM,hcov⟩ := finiteTests (divisorial T.normal D) {x | GoodPoint p T x} P hv
  obtain ⟨N,hN⟩ := mapFamily (family M) (totalMap T.T l)
  choose a ha using hM
  obtain ⟨b,hb⟩ := keelerVanishing hp _ T.τ.projective (isAffine_of_isAffineHom A.base) T.normal
    ((family M).cut (LinearMap.ker (totalMap T.T l))) H (amplePeriod T.ample hd' hc)
  refine ⟨(divisorial T.normal D).conductor N,max b (Finset.univ.sup a),
    fun x hx => conductorAway _ N (by rw [hN]; exact hcov x hx),fun m hm s hs => ?_⟩
  have hzero : Nef T.τ.f 0 := (nefCurveCriterion _ T.τ.projective T.normal _
    (Session1.realCartier cartierZero)).mpr (fun C _ => (Session1.degree_zero T.normal C).ge)
  have hz := hb m ((le_max_left _ _).trans hm) _ cartierZero hzero
  rw [add_zero] at hz
  have he : (r + ((m*d : ℕ) : ℤ)) • T.H + G = D + m • H := by
    dsimp only [D,H]; rw [add_smul,natCast_zsmul,mul_smul]; abel
  rw [he] at hs
  obtain ⟨z,hz',rfl⟩ := liftSum T.normal (cartierNat hc m) M N hN hz hs
  exact restrictedSum T z (fun i => ha i m
    ((Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans hm)) _ (hz' i))

theorem simultaneousComparisonOfEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) (candidate : Envelope A) :
    ∃ T : Target A, FullComparison p T := by
  let M := candidate
  obtain ⟨T, ht⟩ := sharpTargetExistsCritical hp range hd M (rationalEnvelopeCritical hp A hd range M)
  have hu (E : Prime T.T) : IsGLB {x : ℝ | ∃ (m : ℕ) (f : T.T.F), 0 < m ∧ 1 ∣ m ∧
      f ∈ Restricted T 0 m ∧ f ≠ 0 ∧ x = (ord E f : ℝ) / m} (-T.H E) := by
    obtain ⟨x, hx⟩ := coeffExists (Modification.identity T.T) E (Session1.ampleReal T.ample)
    obtain rfl := identityCoeff _ _ hx
    exact ht _ T.normal (Modification.identity T.T) E 1 one_pos _ hx
  let J₀ : Shift A := ⟨A.P, 1, A.integral, A.Pavoids,
    ⟨1, 1, one_pos, by simpa using (principalUnit (X := A.X))⟩⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro B c hb
    obtain ⟨_, _, _, h⟩ := shiftedBoundsOfEnvelopeCritical hp range hd T ht J₀ candidate
    obtain ⟨Λ, hΛ, hk, _⟩ := h B c hb
    exact ⟨Λ, hΛ, hk⟩
  · intro J
    obtain ⟨G, hg, he, h⟩ := shiftedBoundsOfEnvelopeCritical hp range hd T ht J candidate
    refine ⟨G, hg, he, ?_, shiftedUpper T J.J J.θ G hg hu⟩
    intro B c Λ hΛ
    obtain ⟨Λ', hΛ', _, hfrac⟩ := h B c hΛ.1
    have hEq : Λ = Λ' := add_left_cancel (shiftedUnique hΛ.2 hΛ'.2)
    rw [hEq]
    exact hfrac
  · intro r D
    obtain ⟨d, hd', hc⟩ := T.index
    have hcnd (J : Shift A) :
        ∃ (G : Divisor T.T) (I : T.T.S.IdealSheafData) (N : ℕ),
          Shifted T J.J J.θ G ∧ ConductorAway p T I ∧
          ∀ m : ℕ, N ≤ m → IdealSections I ((m*d) • T.H + G) ⊆ Restricted T J.J (m*d : ℕ) := by
      obtain ⟨G, hg, _⟩ := shiftedBoundsOfEnvelopeCritical hp range hd T ht J candidate
      obtain ⟨I, N, hI, hN⟩ := conductorResidueOfEnvelopeCritical hp range hd T ht J G hg d hd' hc 0 candidate
      exact ⟨G, I, N, hg, hI, fun m hm => by simpa only [zero_add, natCast_zsmul] using hN m hm⟩
    let F : Fin (r+1) → Shift A := Fin.cons (α := fun _ => Shift A) J₀ D
    obtain ⟨I, N, hI, hN⟩ := LatticeShifts.lower (T := T) (P := GoodPoint p T) d hd' hcnd F
    refine ⟨I, N, fun x hx => ?_, fun B c Λ hΛ x hsp => hI x (.inr ⟨B, c, Λ, hΛ, hsp⟩), ?_⟩
    · by_contra! hn
      exact hI x (.inl (by simpa using hn)) hx
    intro a m J θ G hg
    refine ⟨?_, shiftedUpper T J θ G hg hu m⟩
    intro hbound
    let b : Fin (r+1) → ℤ := Fin.cons (α := fun _ => ℤ) m a
    have hw : LatticeShifts.weight F b = m + θ := by
      simp [LatticeShifts.weight, F, b, Fin.sum_univ_succ, J₀, θ]
    have htot : LatticeShifts.total F b = m • A.P + J := by
      simp [LatticeShifts.total, F, b, Fin.sum_univ_succ, J₀, J]
    have hcorr : Corresponds T (LatticeShifts.delta F b)
        (m • T.H + G - (LatticeShifts.weight F b : ℝ) • T.H) := by
      simp only [LatticeShifts.delta, hw, htot, Rat.cast_add, Rat.cast_intCast, add_smul,
        Int.cast_smul_eq_zsmul, add_sub_add_left_eq_sub]
      exact corresponding hg
    simpa only [htot, Restricted] using hN b _ hcorr (by rwa [hw])

variable {D : TwoFloors X W}
variable {C : Crossing D}
variable {J : PencilWeights C}

theorem pencilGraphCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (neg : D.ρ < 0) (hc : Retained C) (J : PencilWeights C) :
    ∃ B : Pencil J, B.Properties := by
  obtain ⟨B,h⟩ := PencilBlowup.pencils J
  have he (E : Prime B.Y) (hE : Order.coheight (B.r.f E.val) ≠ 1) : E = B.E :=
    h.unique B.exceptional hE
  have hf := PencilNumerical.small hc B he (h.transcendental B.exceptional)
  obtain ⟨S,A,hs,ha,hs',ha',hμ,hy⟩ := PencilBlowup.axes B h
  obtain ⟨hr,ham,hneg⟩ := PencilNumerical.result rank B hy hf he S A hs ha hs' hμ
  obtain ⟨K,Δ,hK,hK',hΔ,h0,hp',hplt⟩ := PencilBlowup.boundary B h hy S A hs ha hs' ha'
  exact ⟨B,hy,hf,hr,Session3.Models.contractionOfModification B.f B.gw.1,
    PencilBlowup.integral B h,ham,he,S,A,hs,ha,hs',ha',hμ,K,Δ,hK,hK',hΔ,h0,hp',
    fun δ hd hd' => ⟨hplt δ hd hd',hneg K Δ hp' δ hd hd'⟩⟩

theorem pencilComparisonCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (G : Cut C) (hg : G.Valid) : ∃ T : PencilModel B G, T.Compares := by
  obtain ⟨T,ht⟩ := pencilCandidateCompatible hc B hb G hg
  have hq' : QCartier T.H := by
    obtain ⟨d, hd, _, ht, _⟩ := T.pol
    exact ⟨d, hd, ht⟩
  refine ⟨T, fun Y hy a E V hv d hd q hq => ⟨?_, ?_⟩⟩
  · rintro _ ⟨m, f, s, hm, _, hf, hs, hs0, rfl⟩
    have hl := sectionOn.mp (pencilUpper hc hb hg T ht V m f s hf hs) (a.f E.val) hv
    have hu := pulledSectionOrder T.R.normal hy a E d hq' hd m hl ((map_ne_zero _).mpr hs0)
    rw [le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)]
    linarith
  · intro x hx
    by_contra! hlt
    obtain ⟨c, hcost⟩ := pencilFixedFactor hc hb hg T hy a E V hv d hd q hq
    have hpos : 0 < x + d := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (c / (x+d))
    obtain ⟨m, f, s, hm, hm', hf, hs, hs0, hle⟩ := hcost N
    have hmp := Nat.zero_lt_of_lt hm
    have hl : x ≤ (ord E (a.pull (T.field s)) : ℝ) / m :=
      hx ⟨m, f, s, hmp, hm', hf, hs, hs0, rfl⟩
    rw [le_div_iff₀ (by exact_mod_cast hmp : (0 : ℝ) < m)] at hl
    have hh := (div_lt_iff₀ hpos).mp (hN.trans (Nat.cast_lt.mpr hm))
    linarith

variable {m : ℕ}
end BCHM.Comparison
end
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.EnvelopeCore
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n} {X Z W : Variety k}
variable {r : Modification Z A.S} {D : Divisor Z}
    {φ : BirationalContraction (r.f ≫ A.g.f)} {M : Divisor φ.Y}

theorem fromTerminalCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p A.X) (r : Modification Z A.S) (hz : QFactorial Z)
    (K Δ : Divisor Z) (hk : KltPair K Δ) (hpush : PushesTo r K A.R.K)
    (hcr : PullsTo r (A.R.K + A.Δ) (K+Δ))
    (hterm : ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y Z) (E : Prime Y),
      1 < Order.coheight (h.f E.val) → ∀ d, LogDiscrepancy h K Δ E d → 1 < d)
    (models : ∀ B : Divisor Z, KltPair K B → Big (r.f ≫ A.g.f) (K+B) →
      ∃ ψ : BirationalContraction (r.f ≫ A.g.f), LogTerminalModel ψ K B ∧
        ∃ D, TransformsTo ψ (K+B) D ∧ Semiample ψ.ρ D) : Nonempty (Envelope A) := by
  have hZ := hk.1.1
  obtain ⟨D,i,b,hi,_,hb,hs,hg⟩ := orderLimit A hZ r
  obtain ⟨B,_,_,hB,hKB⟩ := terminalComplementCritical hp A hd r hz K Δ hk
    (rationalBoundary r hk hcr) hcr
  obtain ⟨G,ε,he,hk',hbig,hrel⟩ := realizeLimitCritical hp A hd r hz K B D hB hKB i hi.1 b hb hs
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

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}

/-- Extraction and existence of models on the normalized prime suffice
even when the ambient dimension equals the characteristic. -/
theorem upperOfProgramCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (range : ThroughChar p A.X)
    (ih : Program k n) : Nonempty (Envelope A) := by
  obtain ⟨F,hF,hall⟩ := Session4.finiteRepresentatives (Session4.finiteLow hp A.klt)
  obtain ⟨Z,r,K,Δ,hz,hk,hpush,hcr,hex⟩ := ih.extract A.R.dim A.R.K A.Δ A.klt F hF
  have hterm (w : Place Z) (hw : LowPlace K Δ w) : False := by
    obtain ⟨v,hv,he⟩ := hall _ (Session4.lowOverBase r A.klt.1 hk.1 hpush hcr w hw)
    obtain ⟨E,hE⟩ := hex.1 v hv
    apply Session4.exceptionalOrder hk.1.1 w hw.1 E
    intro t
    obtain ⟨s,rfl⟩ := r.pull.surjective t
    exact (congrFun he s).symm.trans (hE s).symm
  apply EnvelopeCore.fromTerminalCritical hp range r hz K Δ hk hpush hcr
  · intro Y hy a E he d hd
    exact lt_of_not_ge fun hle => hterm ⟨Y,hy,a,E⟩ ⟨he.ne',d,hd,hle⟩
  · intro B hB hb
    have hdim := (Session4.dimensionOfModification r).trans A.R.dim
    exact (ih.models _ (Resolution.compose A.g r).projective hdim K B hB (.inr hb)).1

/-- For a setup in dimension n+1 ≤ p, both steps of the program run in dimension n. -/
theorem upperEnvelopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) : Nonempty (Envelope A) := by
  have h := range.2
  rw [A.K.dim] at h
  have hn : n + 1 < p + 1 := by exact_mod_cast h
  have hr : max 5 n < p := max_lt range.1 (by omega)
  exact upperOfProgramCritical hp A range (byDimension p n hp hr k n le_rfl)

/-- Simultaneous comparison for an ambient variety of dimension at most p. -/
theorem simultaneousComparisonCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : ThroughChar p A.X) :
    ∃ T : Target A, FullComparison p T := by
  obtain ⟨M⟩ := upperEnvelopeCritical hp A hd range
  exact simultaneousComparisonOfEnvelopeCritical hp A hd range M

end BCHM.Comparison
end
