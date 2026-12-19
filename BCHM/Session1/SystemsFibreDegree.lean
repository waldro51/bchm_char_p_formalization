module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsAlpha
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsCoefficient
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsTerminal
import BCHM.Session1.Restriction
import BCHM.Session1.Linear
import BCHM.Session5.Ample
import BCHM.Session4.StageDescend
import BCHM.Session4.StagePoint
import BCHM.Cone
import BCHM.Numerical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical interpolation on a relative rank-one contraction. Any
vertical curve detecting a nontrivial class gives a rational functional
on rational divisors, nonnegative on every effective prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Alpha
open Marked Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B G C D M : Divisor X}
    {p : ℕ} [CharP k p] {I : Set ℚ} {t : ℚ}

structure FibreDegree (π : X.S ⟶ U.S) where
  w : Divisor X →ₗ[ℝ] ℝ
  rational : ∀ A, RationalDiv A → ∃ q : ℚ, w A = (q : ℝ)
  detected : ∀ A, w A = 0 ↔ NumEq π A 0
  ample : ∀ A, 0 < w A ↔ Ample π A

variable (d : FibreDegree π)

theorem FibreDegree.trivial (hx : IsNormal X.S) (hf : Contraction π)
    (h : QRel π D 0) : d.w D = 0 := by
  obtain ⟨m,hm,hb⟩ := h
  apply (d.detected D).mpr
  apply numericalOfLinear π hf.1 hx
  refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (D-0),fun _ => hb,?_⟩
  rw [Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]

theorem chooseDegree (hx : IsNormal X.S) (hf : Contraction π)
    (hq : QFactorial X) (hr : RankOne π) {A : Divisor X} (ha : Ample π A) :
    Nonempty (FibreDegree π) := by
  have h := realCartierOfFactorial hq
  have hrank := hr
  obtain ⟨H,hH,hne,_⟩ := hr
  obtain ⟨T,hT,ht⟩ : ∃ T : Curve X, T.Vertical π ∧ degree T H ≠ 0 := by
    by_contra! hn
    exact hne ⟨h _,fun E he => by rw [sub_zero];exact hn E he⟩
  have hne : T.cls ≠ 0 := fun e => ht (by simpa [Curve.cls,hH] using congrFun e H)
  let w : Divisor X →ₗ[ℝ] ℝ :=
    { toFun := degree T
      map_add' := fun D E => by simpa using linearDegree hx T D E 1 (h _) (h _)
      map_smul' := fun a D => degree_smul hx T (h _) _ }
  have hpos (D) (hD : Ample π D) : 0 < w D := by
    have hh := (ampleConeCriterion π hf.1 hx D (h D)).mp hD _ (curve_mem hT) hne
    simpa [w,Curve.cls,h D] using hh
  have detect (D) : w D = 0 ↔ NumEq π D 0 := by
    obtain ⟨r,hr'⟩ := proportional hx hf hq hrank ha D
    constructor
    · intro hd
      change degree T D = 0 at hd
      rw [hr' _ hT] at hd
      have hz := (mul_eq_zero.mp hd).resolve_right (hpos A ha).ne'
      exact ⟨h _,fun E he => by rw [sub_zero,hr' _ he,hz,zero_mul]⟩
    intro hd
    change degree T D = 0
    simpa using hd.2 T hT
  refine ⟨w,fun D hD => ?_,detect,fun D => ⟨?_,hpos D⟩⟩
  · obtain ⟨m,hm,hc⟩ := Gap.qWeil hq hD
    obtain ⟨z,hz⟩ := integralDegree hx T _ hc
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx T (h _)] at hz
    exact ⟨z/m,by rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      eq_div_iff (by positivity : (m:ℝ) ≠ 0),mul_comm];exact hz⟩
  intro hd
  refine lowerAmple hx hf.1 (scale ha (div_pos hd (hpos A ha))) (h _) ?_
  have he := (detect ((w D/w A) • A-D)).mp (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (hpos A ha).ne',sub_self])
  simpa [NumEq] using he

private theorem effectiveNonnegative (hx : IsNormal X.S) (hf : Contraction π)
    (hq : QFactorial X)
    {F : Divisor X} (hr : RationalDiv F) (hn : 0 ≤ F)
    {P : Prime X} (hp : Horizontal π P) (hpos : 0 < F P)
    (hd : RationalDiv D) (he : 0 ≤ D) : 0 ≤ d.w D := by
  by_contra! hneg
  obtain ⟨n,hN⟩ := exists_nat_gt (d.w F / (-d.w D))
  have ht := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hN
  let E := n • D + F
  have hE : 0 ≤ E := add_nonneg (nsmul_nonneg he _) hn
  have hrat : RationalDiv E := by
    intro R
    obtain ⟨x,hx⟩ := hd R
    obtain ⟨y,hy⟩ := hr R
    exact ⟨n*x+y,by simp [E,Finsupp.nsmul_apply,nsmul_eq_mul,hx,hy]⟩
  have ha : Ample π (-E) := (d.ample _).mp (by
    rw [map_neg,show E = n • D + F from rfl,map_add,map_nsmul,nsmul_eq_mul];linarith)
  have ht : QRel π (-(-E)) E := by
    change _ ∈ rationalTwists π
    rw [neg_neg,sub_self]
    exact (rationalTwists _).zero_mem
  exact antiHorizontal hx hf hrat hE ht hp (lt_of_lt_of_le hpos
    ((le_add_of_nonneg_left (nsmul_nonneg he n) : F ≤ E) P))
    ⟨realCartierOfFactorial hq _,fun A hA x hx =>
      ⟨_,(Session5.nefOfAmple ha).2 _ hA x hx,le_rfl⟩⟩


/-- Cartier pullback changes the chosen rational frame only by a
principal divisor on each inverse-image open. -/
private theorem twistOfQPull (hx : IsNormal X.S) (hf : Contraction π) {R : Divisor U}
    (h : BPF.QPull π D R) : QRel π D 0 := by
  obtain ⟨m,G,hm,⟨hR,_,t,s,ht,hs,hframes⟩,f,hf'⟩ := h
  refine ⟨m,hm,?_⟩
  rw [sub_zero]
  apply Meeting.twistOfLocal hf hx
  intro z
  obtain ⟨V,b,hV,hb⟩ := hR z
  have hη : π (genericPoint X.S) ∈ V := by
    have : Surjective π := ⟨hf.2.2.1⟩
    rw [map_genericPoint_of_isDominant π]
    exact (genericPoint_specializes z).mem_open V.isOpen hV
  obtain ⟨r,hr,hr0⟩ := restrict_ratio hf.2.1 (a := b) ⟨V,hη,hb⟩ ht
  refine ⟨V,f*(s*r),hV,mul_ne_zero hf'.1 (mul_ne_zero hs hr0),fun P hP => ?_⟩
  obtain ⟨a,c,ha,hc,hc0,he⟩ := hframes P
  have ho := order_agreement hf.2.1 P ha (b := b) ⟨V,hP,hb⟩ hb.1 hc hr hr0
  have hh := hf'.2 P
  rw [Finsupp.sub_apply,he] at hh
  unfold ord at ho
  simp only [ord,Scheme.ord_mul hs hc0,ho,Int.cast_add] at hh
  simp only [ord,Scheme.ord_mul hf'.1 (mul_ne_zero hs hr0),Scheme.ord_mul hs hr0,Int.cast_add]
  linarith

private theorem descend (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hf : Contraction π) (hq : QFactorial X)
    (hk : KltPair K G) (ha : Ample π (-(K+G)))
    (hrat : RationalDiv D) (h0 : d.w D = 0) : QRel π D 0 := by
  have hx := hk.1.1
  have hn := (d.detected D).mp h0
  have hnef : Nef π D := by
    refine (nefCurveCriterion _ hf.1 hx D (realCartierOfFactorial hq _)).mpr fun T hT => ?_
    exact (show degree T D = 0 by simpa using hn.2 T hT).ge
  have hamp := ampleAddNef π hf.1 hx _ _ ha hnef
  rw [add_comm,← sub_eq_add_neg] at hamp
  have hm : BPF.Margin π K G D := ⟨hk,Gap.qWeil hq hrat,hnef,1,one_pos,
    by rw [one_smul];exact Session5.nefOfAmple hamp,
    by rw [one_smul];exact ⟨_,hamp,le_rfl⟩⟩
  obtain ⟨n,hdim,_⟩ := hk.1.2.1
  have hle : n ≤ n₀ := Nat.cast_le.mp (hdim.symm.trans_le hd₀)
  obtain ⟨R,_,hR⟩ := ((pr k n hle).bpf π hf.1 hdim K G D hm).2 hf hn
  exact twistOfQPull hx hf hR


private theorem nonnegativeOnPrimes (hq : QFactorial X) (hk : KltPair K G)
    (ha : Ample π (-(K+G))) (hlt : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (h : Traces I t π K G C M) (P : Prime X) : 0 ≤ d.w P.divisor := by
  obtain ⟨Q,hQ,hpos⟩ := horizontalOfAmple hk.1.1 h.1 hlt h.floor ha one_pos
    (by rw [one_smul];exact classLowered h.2.1)
  have hp : 0 ≤ P.divisor := by
    intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  exact effectiveNonnegative d hk.1.1 h.1 hq h.rational.1 h.floor hQ hpos
    (rationalOfQCartier (hq _ (integralPrime P))) hp

private theorem strictDegree {F A : Divisor X}
    (hn : ∀ P : Prime X, 0 ≤ d.w P.divisor)
    (hpos : 0 < d.w F)
    (hm : ∀ P, (F P = 1 ∧ A P = 0 ∧ M P < 1) ∨ (F P = 0 ∧ A P = M P)) :
    0 < d.w (F+A-M) := by
  have hD (P : Prime X) : 0 ≤ (F+A-M) P := by
    rw [Finsupp.sub_apply,Finsupp.add_apply]
    rcases hm P with ⟨hP,hA,hM⟩|⟨hP,hA⟩ <;> linarith
  have hex : ∃ P ∈ F.support, 0 < d.w P.divisor := by
    by_contra! h
    rw [sumPrime] at hpos
    have hle : ∀ P ∈ F.support, F P * d.w P.divisor ≤ 0 := fun P hP =>
      by rw [le_antisymm (h P hP) (hn P),mul_zero]
    exact hpos.not_ge (Finset.sum_nonpos hle)
  obtain ⟨P,hP,hpos⟩ := hex
  obtain ⟨hF,hA,hM⟩ := (hm P).resolve_right
    (fun e => Finsupp.mem_support_iff.mp hP e.1)
  have hD' : 0 < (F+A-M) P := by rw [Finsupp.sub_apply,Finsupp.add_apply];linarith
  rw [sumPrime]
  exact Finset.sum_pos' (fun Q _ => mul_nonneg (hD Q) (hn Q))
    ⟨P,Finsupp.mem_support_iff.mpr hD'.ne',mul_pos hD' hpos⟩

private theorem interpolate {F A : Divisor X}
    (hA : RationalDiv A) (hF : RationalDiv F) (hM : RationalDiv M)
    (ht : 0 < t) (ht1 : t < 1)
    (hm : d.w (K+M) = 0) (hc : d.w (K+C) = 0)
    (hpos : 0 < d.w (F+A-M)) (hle : 0 ≤ d.w (C-(F+(1-(t:ℝ)) • A))) :
    ∃ s : ℚ, 1-t ≤ s ∧ s < 1 ∧ 0 < d.w A ∧ d.w (K+(F+(s:ℝ) • A)) = 0 := by
  have hd : RationalDiv (F+A-M) := by
    intro P
    obtain ⟨a,ha⟩ := hA P
    obtain ⟨f,hf⟩ := hF P
    obtain ⟨m,hm⟩ := hM P
    exact ⟨f+a-m,by simp [ha,hf,hm]⟩
  obtain ⟨q,hq⟩ := d.rational _ hd
  obtain ⟨r,hr⟩ := d.rational _ hA
  rw [hq] at hpos
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at hm hc hq hle
  have htr : (q:ℝ) ≤ (t:ℝ)*r := by rw [← hr];linarith
  have hq0 : 0 < q := by exact_mod_cast hpos
  have hr0 : 0 < r := pos_of_mul_pos_right (show 0 < t*r by
    exact_mod_cast hpos.trans_le htr) ht.le
  have htr' : q/r ≤ t := (div_le_iff₀ hr0).mpr (by exact_mod_cast htr)
  refine ⟨1-q/r,sub_le_sub_left htr' _,sub_lt_self _ (div_pos hq0 hr0),
    by rw [hr];exact_mod_cast hr0,?_⟩
  rw [map_add,map_add,map_smul,smul_eq_mul,hr,Rat.cast_sub,Rat.cast_one,Rat.cast_div,
    sub_mul,div_mul_cancel₀ _ (Rat.cast_pos.mpr hr0).ne']
  linarith

def LowerSection (I : Set ℚ) (t s : ℚ) (π : X.S ⟶ U.S) (K F A C : Divisor X) : Prop :=
  1-t ≤ s ∧ s < 1 ∧ Ample π A ∧ 0 ≤ A ∧ RationalDiv A ∧
  QRel π (K+(F+(s:ℝ) • A)) 0 ∧ 0 ≤ F ∧ RationalDiv F ∧
  (∃ P, F P = 1) ∧
  (∀ P, (F P = 1 ∧ A P = 0) ∨ (F P = 0 ∧ (A P ≠ 0 → ∃ b ∈ I, A P = (b:ℝ)))) ∧
  F+(1-(t:ℝ)) • A ≤ C


set_option maxHeartbeats 1300000 in
theorem interpolateTraces (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (ht : 0 < t) (ht1 : t < 1) (hq : QFactorial X) (hR : RankOne π)
    (hk : KltPair K G) (ha : Ample π (-(K+G)))
    (hlt : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (h : Traces I t π K G C M) :
    ∃ (s : ℚ) (F A : Divisor X), LowerSection I t s π K F A C := by
  let F := C-G
  let A := M.filter (fun R => C R ≠ 1)
  have hh (P) : (F P = 1 ∧ A P = 0 ∧ M P < 1) ∨
      (F P = 0 ∧ A P = M P ∧ 0 ≤ M P ∧ (M P ≠ 0 → ∃ b ∈ I, M P = (b:ℝ)) ∧
        (1-(t:ℝ))*M P ≤ C P) := by
    rcases h.2.2.2 P with ⟨e,hg,hm⟩|⟨e,hg,hm⟩
    · exact Or.inl ⟨by simp [F,e,hg],by simp [A,e],hm⟩
    exact Or.inr ⟨by simp [F,hg],by simp [A,e.ne],hm⟩
  have hA : RationalDiv A := by
    intro P
    rcases hh P with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact ⟨0,by simp [e]⟩
    rw [e];exact h.rational.2.2 P
  have hn : 0 ≤ A := by
    intro P
    rcases hh P with ⟨_,e,_⟩|⟨_,e,hn,_⟩
    · rw [e,Finsupp.zero_apply]
    rw [e];exact hn
  have hle : F+(1-(t:ℝ)) • A ≤ C := by
    intro P
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rcases h.2.2.2 P with ⟨e,hg,hm⟩|⟨e,hg,_,_,hl⟩
    · simp [F,A,e,hg]
    simpa [F,A,hg,e.ne] using hl
  obtain ⟨D⟩ := chooseDegree hk.1.1 h.1 hq hR ha
  have hc := D.trivial hk.1.1 h.1 h.2.1.2.2
  have hm := D.trivial hk.1.1 h.1 h.2.2.1
  have hpos : 0 < D.w F := by
    have hp := (D.ample _).mpr ha
    rw [map_neg,map_add] at hp
    rw [map_add] at hc
    rw [show F = C-G from rfl,map_sub]
    linarith
  have hn' := nonnegativeOnPrimes D hq hk ha hlt h
  have hs := strictDegree D hn' hpos (M := M) (A := A)
    (fun P => (hh P).imp_right fun e => ⟨e.1,e.2.1⟩)
  obtain ⟨s,hs0,hs1,hA',hzero⟩ :=
    interpolate D hA h.rational.1 h.rational.2.2 ht ht1 hm hc hs (by
      rw [sumPrime]
      exact Finset.sum_nonneg fun P _ => mul_nonneg ((sub_nonneg.mpr hle) P) (hn' P))
  refine ⟨s,F,A,hs0,hs1,(D.ample _).mp hA',hn,hA,
    descend D hp hr pr hd₀ h.1 hq hk ha ?_ hzero,h.floor,h.rational.1,?_,fun P => ?_,hle⟩
  · intro P
    obtain ⟨z,hz⟩ := integralCanonical hk.1.2.1 P
    obtain ⟨f,hf⟩ := h.rational.1 P
    obtain ⟨a,ha'⟩ := hA P
    exact ⟨z+(f+s*a),by simp [Finsupp.smul_apply,hz,show F P = _ from hf,ha']⟩
  · by_contra hh'
    have he : F = 0 := by
      ext P
      exact ((hh P).resolve_left (fun e => hh' ⟨P,e.1⟩)).1
    rw [he,map_zero] at hpos
    exact lt_irrefl _ hpos
  rcases hh P with ⟨e,e',_⟩|⟨e,e',_,hh',_⟩
  · exact Or.inl ⟨e,e'⟩
  exact Or.inr ⟨e,by rw [e'];exact hh'⟩

end BCHM.Bounded.Alpha
end
