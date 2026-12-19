module

public import BCHM.Session1.ThroughChar
public import BCHM.Session1.SystemsMarkAdjunction
import all BCHM.Adjunction
import BCHM.Session2.AdjunctionIndex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Dlt adjunction for ordinary thresholds. On the ambient variety the
period computation on a branch determines when another unit prime
forces a unit coefficient in the different. The double locus test uses
the normalized prime, whose dimension is strictly smaller. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Meeting
variable {k : Type u} [Field k] {X : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] {P : Prime X}
attribute [local instance] Variety.scalars
include alg ch

private theorem floorOnBranchCritical (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K (P.divisor+B)) (hb : B P = 0)
    (hf : QFactorial X) (N : PrimeNormalization P) {L Θ : Divisor N.T}
    (hΘ : IsDifferent N K B L Θ) (Q : Prime N.T) (R : Prime X)
    (hr : B R = 1) (hm : N.ν Q.val ∈ R.locus) : Θ Q = 1 := by
  have he : 0 ≤ B := by
    intro T
    by_cases hT : T = P
    · subst T; exact hb.ge
    simpa [Prime.divisor,hT,Ne.symm hT] using h.1.1 T
  rcases differentCoefficientCritical hp K B h.1 N L Θ hΘ Q with hq | ⟨m,l,_,hq,hpos⟩
  · exact hq
  have hr' := Finsupp.mem_support_iff.mpr (hr.trans_ne one_ne_zero)
  have hlr : 1 ≤ (l R : ℝ) := by exact_mod_cast hpos hf R hr' hm
  have hlo : 1 ≤ ∑ T ∈ B.support,(l T : ℝ)*B T :=
    le_trans (by rw [hr,mul_one]; exact hlr)
      (Finset.single_le_sum (f := fun T => (l T : ℝ)*B T)
        (fun T _ => mul_nonneg (Nat.cast_nonneg _) (he T)) hr')
  refine le_antisymm ((subLcCritical hp K B h.1 N L Θ hΘ).bound Q) ?_
  rw [hq]
  linarith only [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- On a Q-factorial dlt pair the normalized different is dlt, klt in the plt
case, and its strata are precisely the proper strata inside the unit prime. -/
theorem dltAdjunctionCritical (hp : p.Prime) (hd : ThroughChar p X) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0) (hf : QFactorial X)
    (N : PrimeNormalization P) (L Θ : Divisor N.T) (hΘ : IsDifferent N K B L Θ) :
    Dlt L Θ ∧ (Plt K (P.divisor + B) → KltPair L Θ) ∧
    (∀ Z : Set N.T.S, Stratum Θ Z ↔ Stratum (P.divisor + B) (N.ν '' Z) ∧
      N.ν '' Z ⊂ P.locus) ∧
    FloorLocus Θ = N.ν ⁻¹' FloorLocus B := by
  have hx := h.1.2.1.1
  obtain ⟨hun,hsurj⟩ := normalizeCritical hp hf K B h hB N
  have hi := N.closed
  have hf' : AlgebraicGeometry.IsFinite N.ν := N.comparison.finite
  have hin' : Function.Injective N.n.f ∧ ∀ x, (N.n.f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective N.n.f).out 1 3).mp hun
  have hin : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp hin'.1
  have him : Set.range N.ν = P.locus := by
    rw [PrimeNormalization.ν,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr hsurj,Set.image_univ]
    exact N.image
  have hd' : InRange p N.T := by
    obtain ⟨_,_,_,⟨d,_,_,_,_,_,_,_,_,_,hX,hY⟩,_⟩ := hΘ
    apply hd.lower hX.1
    rw [hX.1,hY.1]
    exact_mod_cast Nat.lt_succ_self d
  obtain ⟨V,hV,hzero⟩ := h.2
  have hv := (genericPoint_specializes P.val).mem_open V.isOpen
    (Adjunction.unitInOpen h.1.2.1 P (by simp [Prime.divisor,hB]) hzero)
  obtain ⟨hc,hc'⟩ := branchCentres hp K B h.1 N L Θ hΘ V hv hzero
  have hlc : LC L Θ := ⟨differentNonnegativeCritical hp K B h.1 N L Θ hΘ,hc⟩
  have hcalc (Q : Prime N.T) (hq : N.ν Q.val ∈ V) :=
    show (Θ Q ≠ 0 → N.ν Q.val ∈ support B) ∧
        ∀ R : Prime X, B R ≠ 0 → N.ν Q.val ∈ R.locus → Θ Q = B R by
      obtain ⟨_,F,G,hres,_,_,hr⟩ := branchFrame N hx hΘ Q
      exact Adjunction.crossingValues N.n N.finite N.i N.closed N.image N.comparison rfl hx
        F G hres Q hB (hV _ hq) hr
  have hdlt : Dlt L Θ := by
    refine ⟨hlc,N.ν ⁻¹ᵁ V,fun y hy => ?_,hc'⟩
    exact Adjunction.crossingSnc N.n N.finite N.i N.closed N.image N.comparison rfl y hB
      (hV _ hy) (fun Q hQ hq => (hcalc Q (hq.mem_open (N.ν ⁻¹ᵁ V).isOpen hy)).1 hQ)
  have hk (hp' : Plt K (P.divisor+B)) : KltPair L Θ := by
    exact kltCritical hp hf K B h hB hp' N L Θ hΘ hlc
  have hsep (R : Prime X) (hr : B R = 1) (Q T : Prime N.T)
      (hQ : N.ν Q.val ∈ R.locus) (hT : N.ν T.val ∈ R.locus) (y : N.T.S)
      (hq : y ∈ Q.locus) (ht : y ∈ T.locus) : Q = T := by
    have hne : R ≠ P := fun h => one_ne_zero (hr.symm.trans (h.symm ▸ hB))
    obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison
      (hf _ (Comparison.primeIntegral R)) (by simp [Prime.divisor,hne])
    have hdR (S : Prime N.T) : 0 ≤ D S ∧ (D S ≠ 0 ↔ N.ν S.val ∈ R.locus) := by
      obtain ⟨he,he'⟩ := Adjunction.meetsRestriction N.comparison hx hD
        (Comparison.primeEffective R) S
      refine ⟨he,(ne_iff_lt_or_gt.trans (or_iff_right (not_lt_of_ge he))).trans (he'.trans ?_)⟩
      simp [support,Prime.divisor,PrimeNormalization.comparison]
    have hq' : QCartier D := by
      obtain ⟨m,hm,_,hm',_⟩ := hD
      exact ⟨m,hm,hm'⟩
    refine Adjunction.disjointOfNoDouble hp N.normal (fun S => (hdR S).1) hq' ?_ y Q T
      ((hdR Q).2.mpr hQ) ((hdR T).2.mpr hT) hq ht
    intro z hz Q' T' hq' ht' hzq hzt
    have h₁ := (hdR Q').2.mp hq'
    have h₂ := (hdR T').2.mp ht'
    by_cases he : Q' = T'
    · exact he
    have hv' : N.ν z ∈ V := doubleInOpen hp hd' hlc hc' z hz Q' T'
      (floorOnBranchCritical hp h hB hf N hΘ Q' R hr h₁)
      (floorOnBranchCritical hp h hB hf N hΘ T' R hr h₂) hzq hzt he
    exact Adjunction.crossingUnique N.n N.finite N.i N.closed N.image N.comparison rfl z
      hB (hV _ hv') R (hr.trans_ne one_ne_zero) Q' T' h₁ h₂ hzq hzt
  have hinc : Adjunction.BranchIncidence N.ν P B Θ := by
    refine ⟨hin,N.ν.isClosedMap,him,hB,fun Q hQ => ?_,fun R hR y hy => ?_,hsep⟩
    · have hv' : N.ν Q.val ∈ V := Adjunction.unitInOpen hc.1 Q hQ hc'
      obtain ⟨R,hR,hR'⟩ := Set.mem_iUnion₂.mp ((hcalc Q hv').1 (hQ.trans_ne one_ne_zero))
      exact ⟨R,((hcalc Q hv').2 R (Finsupp.mem_support_iff.mp hR) hR').symm.trans hQ,hR'⟩
    · have hne : P ≠ R := fun h => one_ne_zero (hR.symm.trans (h ▸ hB))
      obtain ⟨Q,hQ,hq⟩ := Adjunction.branchThrough hx N.normal P R hne
        (hf _ (Comparison.primeIntegral R)) N.ν him.ge y
        (him ▸ Set.mem_range_self y) hy
      exact ⟨Q,floorOnBranchCritical hp h hB hf N hΘ Q R hR hQ,hQ,hq⟩
  exact ⟨hdlt,hk,hinc.strata,hinc.floor⟩

/-- Klt adjunction to a plt prime forces the coefficient of each marked
component meeting it to be strictly below one. -/
theorem meetingCoefficientCritical (hp : p.Prime) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (h1 : IsDifferent N K B L Θ) (hk : KltPair L Θ)
    (R : Prime X) (hm : (P.locus ∩ R.locus).Nonempty) : B R < 1 := by
  by_cases hz : B R = 0
  · rw [hz]; exact zero_lt_one
  have hn : P ≠ R := fun he => hz (he ▸ hP)
  have hR : QCartier R.divisor := by
    apply hf
    intro S
    by_cases he : R = S
    · exact ⟨1, by simp [Prime.divisor, he]⟩
    · exact ⟨0, by simp [Prime.divisor, he]⟩
  have hsurj : P.locus ⊆ Set.range N.ν := by
    rw [← N.image]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Resolution.surjective N.n x
    exact ⟨y, rfl⟩
  obtain ⟨Q, hQR⟩ := Adjunction.branchMeetsPrime h.1.2.1.1 N.normal P R hn hR N.ν hsurj hm
  have : Fact p.Prime := ⟨hp⟩
  have hx := h.1.2.1.1
  obtain ⟨_,F,G,hr,_,_,hrest⟩ := branchFrame N hx h1 Q
  have hlt := kltBelowOne L Θ hk Q
  obtain ⟨m,l,hm',hsum,hpos⟩ := Adjunction.Duality.markedFormula p hx N.comparison F G hr Q
    (Adjunction.codimensionOfPrime N.comparison F G Q).1 B hb hP Θ hrest hlt
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm'
  rw [hsum] at hlt
  have hs : (∑ S ∈ B.support, (l S : ℝ) * B S) < 1 := by
    rw [sub_div] at hlt
    apply (div_lt_div_iff_of_pos_right hmpos).mp
    linarith
  have hrB := Finsupp.mem_support_iff.mpr hz
  have hpw : (1 : ℝ) ≤ l R := by exact_mod_cast hpos R hrB hQR
  calc
    B R ≤ (l R : ℝ) * B R := le_mul_of_one_le_left (hb R) hpw
    _ ≤ ∑ S ∈ B.support, (l S : ℝ) * B S :=
      Finset.single_le_sum (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hb S)) hrB
    _ < 1 := hs

/-- The bare period also measures all markings, even if the marked
different has coefficients above one. -/
theorem branchIndexCritical (hp : p.Prime) (K : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (he : IsDifferent N K 0 L Θ) (Q : Prime N.T) :
    ∃ m : ℕ, 0 < m ∧ Θ Q = 1 - 1 / (m : ℝ) ∧
      ∀ R : Prime X, R ≠ P → ∃ (D : Divisor N.T) (l : ℕ),
        ProperRestriction N.ν R.divisor D ∧ D Q = (l : ℝ) / m ∧
        (0 < l ↔ N.ν Q.val ∈ R.locus) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx := h.1.2.1.1
  obtain ⟨_,F,G,hr,hG,hg,hrest⟩ := branchFrame N hx he Q
  have hc := (Adjunction.codimensionOfPrime N.comparison F G Q).1
  obtain ⟨z,hz,_⟩ := G.coeff Q
  rw [hG] at hz
  rw [add_zero] at hg
  have hfrac (A : Divisor X) (D : Divisor N.T) (hA : IntegralDiv A) (hAP : A P = 0)
      (hD : ProperRestriction N.ν A D) (a : ℤ) :
      D Q + a*(z+Θ Q) - (⌊D Q + a*(z+Θ Q)⌋ : ℝ) ≤ Θ Q := by
    let J := A + (a:ℝ) • (F.K + P.divisor)
    have hj : IntegralDiv J := Adjunction.divisorIntegral F P hA a
    have hj' : J P = 0 := by simp [J,hr.1,Prime.divisor,hAP]
    obtain ⟨V,hv,_⟩ := Comparison.restrictionExists hx N.comparison (hf J hj) hj'
    have hs : V = D + (a:ℝ) • (L + Θ) :=
      Adjunction.properUnique hx (rationalProper hv) (Adjunction.properLinear hD hg a)
    have hfr : Comparison.FractionBound J 0 := by
      intro T
      obtain ⟨u,hu⟩ := hj T
      simp [hu]
    have hb := Adjunction.fractionBound p N.comparison hx F G hr Q hc 0 J Θ V hrest hfr hj' hv
    rw [hs,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hz] at hb
    exact hb
  have hzero : ProperRestriction N.ν 0 0 := by
    simpa using Adjunction.properSub hg hg
  obtain ⟨m,hm,heq⟩ := Adjunction.reciprocal _ (bareStrict hp K h hf N L Θ he Q) z
    (fun a => by simpa using hfrac 0 0 (fun _ => ⟨0,by simp⟩) rfl hzero a)
  refine ⟨m,hm,heq,fun R hR => ?_⟩
  have hRI := Comparison.primeIntegral R
  have hRP : R.divisor P = 0 := by simp [Prime.divisor,hR]
  obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison (hf _ hRI) hRP
  have hsign := Adjunction.meetsRestriction N.comparison hx hD (Comparison.primeEffective R) Q
  obtain ⟨l,hl⟩ := Adjunction.multiple _ _ m hm heq z hsign.1
    (hfrac _ D hRI hRP (rationalProper hD))
  refine ⟨D,l,rationalProper hD,hl,?_⟩
  have hs : support R.divisor = R.locus := by simp [support,Prime.divisor]
  have hsign' := hsign.2
  change (0 < D Q ↔ N.ν Q.val ∈ support R.divisor) at hsign'
  rw [hl,hs,div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm),Nat.cast_pos] at hsign'
  exact hsign'

private theorem markedVariationCritical (hp : p.Prime) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ Θ' : Divisor N.T)
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K B L Θ')
    (G : Prime X → Divisor N.T)
    (hg : ∀ R ∈ B.support, ProperRestriction N.ν R.divisor (G R)) :
    Θ' = Θ + ∑ R ∈ B.support, B R • G R := by
  obtain ⟨K₀,_,hr₀,h₀⟩ := h0.2
  obtain ⟨K₁,_,hr₁,h₁⟩ := h1.2
  have hx := h.1.2.1.1
  have hdiff := Adjunction.properSub (Adjunction.properSub h₁ h₀)
    (Adjunction.residueProper N hx hr₀ hr₁)
  rw [show K₁ + P.divisor + B - (K₀ + P.divisor + 0) - (K₁-K₀) = B by abel,
      show L + Θ' - (L + Θ) - (L-L) = Θ'-Θ by abel] at hdiff
  exact (sub_eq_iff_eq_add'.mp
    (Adjunction.properUnique hx hdiff (Adjunction.sumRestriction B G hg)))

theorem markedDifferentCritical (hp : p.Prime) (K B : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (hb : 0 ≤ B) (hP : B P = 0)
    (N : PrimeNormalization P) (L Θ Θ' : Divisor N.T)
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K B L Θ') (Q : Prime N.T) :
    ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧ Θ Q = 1 - 1 / (m : ℝ) ∧
      Θ' Q = Θ Q + (∑ R ∈ B.support, (l R : ℝ) * B R) / m ∧
      ∀ R ∈ B.support, (0 < l R ↔ N.ν Q.val ∈ R.locus) := by
  obtain ⟨m, hm, hΘ, hrestr⟩ := branchIndexCritical hp K h hf N L Θ h0 Q
  have haux : ∀ R : Prime X, ∃ (D : Divisor N.T) (l : ℕ), R ∈ B.support →
      ProperRestriction N.ν R.divisor D ∧ D Q = (l : ℝ) / m ∧
        (0 < l ↔ N.ν Q.val ∈ R.locus) := by
    intro R
    by_cases hR : R ∈ B.support
    · have hne : R ≠ P := fun he => (Finsupp.mem_support_iff.mp hR) (he ▸ hP)
      obtain ⟨D, l, hl⟩ := hrestr R hne
      exact ⟨D, l, fun _ => hl⟩
    · exact ⟨0, 0, fun h' => (hR h').elim⟩
  choose G l hg using haux
  refine ⟨m, l, hm, hΘ, ?_, fun R hR => (hg R hR).2.2⟩
  rw [markedVariationCritical hp K B h hf hb hP N L Θ Θ' h0 h1 G
    (fun R hR => (hg R hR).1), Finsupp.add_apply, Finset.sum_apply',
    Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  rw [Finsupp.smul_apply, smul_eq_mul, (hg R hR).2.1, ← mul_div_assoc, mul_comm]

end BCHM.Bounded.Meeting
end
