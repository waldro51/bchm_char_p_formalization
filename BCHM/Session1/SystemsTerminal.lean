module

public import BCHM.Session1.SystemsProgram
public import BCHM.SystemsSteps
public import BCHM.Session1.SystemsMarked
public import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsCurve
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsShift
import BCHM.Session4.FibreDimensions
import BCHM.Numerical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Absolute rank-one reduction for marked divisibility. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {X Z : Variety k} {π : X.S ⟶ Z.S}
  {p d h m : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
  {K B L : Divisor X} {R : Fin m → Divisor X}

set_option maxHeartbeats 1200000 in
/-- A non-klt average of ordinary rows descends with exactly the same
weights and multipliers. No incidence construction is needed for these marks. -/
theorem lowerRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1)) (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i)
    (hn : ¬∃ z : ℤ, ls h = z) (hm : h < m)
    (pair : RationalPair K B)
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ LC K (B+row e i R))
    (hf : Fractions B (-(K+B)) R) {W : Variety k} (a : Modification W X)
    (hw : IsNormal W.S) (E : Prime W)
    (he : LogDiscrepancy a K (B + (m : ℝ)⁻¹ • ∑ i, row e i R) E 0) :
    DivisorRows.{u} p d m ls e := by
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,
    hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  have hm' := Nat.zero_lt_of_lt hm
  obtain ⟨δ,hδ,hdisc,hv⟩ := averageOrders K B pair.1 R (fun i => (hR i).2.1)
    ls e ht hm' (fun i => (hR i).2.2) a hw E he
  let M := fun i => divisorMark (D := R i) ⟨(hR i).1,(hR i).2.1⟩
  have hfrac : Fractions B (K+B) (fun i => (M i).G) := by
    change Fractions B (K+B) R
    intro c z P
    simpa only [smul_neg,neg_smul,neg_neg] using hf (-c) z P
  have hex : Exceptional a E := by
    intro hsrc
    obtain ⟨t,ht⟩ := sourcePrime K B pair M hfrac a hw E hsrc δ hdisc _
      (fun i => divisorOrder pair.1.1.1 hw _ (hv i)) ⟨h,hm⟩
    exact hn ⟨t,by exact_mod_cast mul_right_cancel₀ hδ.ne' ht⟩
  obtain ⟨q,hq⟩ := rationalDisc pair hw hdisc
  have hq' : 0 < q := Rat.cast_pos.mp (hq ▸ hδ : (0 : ℝ) < q)
  let v := fun i : Fin m => ls i.val * q
  let D := fun (i : Fin m) (_ : Fin 1) => R i
  have hmem i j : LinEq (D i j) (M i).G :=
    ⟨1,one_ne_zero,fun P => by change (R i-R i) P = _;simp [ord]⟩
  have hv' i j : PullbackCoeff a (D i j) E (v i) := by
    unfold v
    rw [Rat.cast_mul,← hq]
    exact hv i
  have heq (j : Fin m) : ((∑ i, coeffs e j i * v i : ℚ) : ℝ) = δ := by
    simp only [v,Rat.cast_sum,Rat.cast_mul,← mul_assoc,← Finset.sum_mul,sumNormalized ht,one_mul,hq]
  have hlc (i : Fin m) : LC K (B+Computing.average (coeffs e i) D) := by
    simpa [Computing.average,row_eq,D] using (hR i).2.2
  obtain ⟨U,Y,g,f,Q,L,G,H,hu,_,hY,hex,hh,ha,hl,hQ,hc,hpull,hH,hrow⟩ :=
    Computing.extractRows hp hX pr hd hm' one_pos pair hw hex hdisc
      (fun i j => (hR i).1) (fun i j => qCartierReal (hR i).2.1)
      hv' (coeff_nonneg ht) heq hlc
  rw [hq] at hpull
  obtain ⟨T,Z,π,A,Θ,M',hT,hZ,hπ,hA,hΘ,hqA,ham,hfr,hrel,_,hnn,hrow'⟩ :=
    Computing.restricted hp hX one_pos pair hfrac hq' hu hY hex hh ha hl hQ hc hpull
      hmem hH (coeff_nonneg ht) hrow
  have hdim : topologicalKrullDim T.S ≤ d := by
    obtain ⟨t,ht'⟩ := Session4.dimensionNatural T
    rw [ht'] at hT ⊢
    have hle : t + 1 ≤ d + 1 := by exact_mod_cast hT.le.trans hd
    exact_mod_cast Nat.le_of_succ_le_succ hle
  have hrel' (i : Fin m) : QRel π (M' i).G ((ls i.val : ℝ) • (-(A+Θ))) := by
    simpa only [v,mul_div_cancel_right₀ _ hq'.ne'] using hrel i
  refine ⟨k,inferInstance,inferInstance,inferInstance,T,Z,π,A,Θ,-(A+Θ),fun i => (M' i).G,
    hdim,hZ,hπ,hA,hΘ,rfl,?_,fun i => ⟨hnn i,(M' i).rational,hrel' i,?_⟩,?_⟩
  · let i : Fin m := ⟨h,hm⟩
    obtain ⟨P,hP,hpos'⟩ := horizontalOfAmple hA.2.1.1 hπ hZ (hnn i) ham
      (Rat.cast_pos.mpr (hpos _)) (hrel' i)
    have hs := rationalCartierScale (M' i).rational (ls i.val)⁻¹
    refine ⟨_,rationalOfQCartier hs,smul_nonneg ?_ (hnn i),
      QRel.reciprocal (hpos _) (hrel' i),P,hP,?_⟩
    · exact Rat.cast_nonneg.mpr (inv_pos.mpr (hpos _)).le
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact mul_pos (Rat.cast_pos.mpr (inv_pos.mpr (hpos _))) hpos'
  · rw [row_eq]
    exact hrow' rfl i
  · intro c z P
    simpa only [smul_neg,neg_smul] using hfr (-c) z P


private def avgWeights (e : ℕ → ℕ → ℚ) (j : Fin m) : ℚ :=
  (m : ℚ)⁻¹ * ∑ i, coeffs e i j

private theorem avgPositive (ht : Triangular ls e) (j : Fin m) : 0 < avgWeights e j :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)))
    (Finset.sum_pos' (fun i _ => coeff_nonneg ht i j)
      ⟨j,Finset.mem_univ _,by simpa [coeffs] using ht.2.1 j.val⟩)

private theorem avgRow : (m : ℝ)⁻¹ • ∑ i, row e i R =
    ∑ j, (avgWeights e j : ℝ) • R j := by
  simp only [row_eq,avgWeights,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,
    mul_smul,Finset.sum_smul,← Finset.smul_sum]
  rw [Finset.sum_comm]


private theorem meanCompletion [IsAlgClosed k] (hm : 0 < m) (ht : Triangular ls e)
    (h : RationalPair K B)
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel π (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B+row e i R)) :
    Completion π K (B + (m : ℝ)⁻¹ • ∑ i, row e i R) := by
  let D := fun i => K + (B + row e i R)
  let C := B + (m : ℝ)⁻¹ • ∑ i, row e i R
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hadj : (m : ℝ)⁻¹ • ∑ i, D i = K + C := by
    simp only [D,C,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_add,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']
  have htw : K+C ∈ rationalTwists π := by
    rw [← hadj,← Rat.cast_natCast (α := ℝ),← Rat.cast_inv]
    refine rationalScale ((rationalTwists π).sum_mem fun i _ => ?_)
    have hc := (completion ht h.2.1 (fun i => ⟨(hR i).2.1,(hR i).2.2.1⟩)
      i (hR i).2.2.2).2.2
    change K + (B + row e i R) - 0 ∈ rationalTwists π at hc
    rw [sub_zero] at hc
    exact hc
  have hq : QCartier (K+C) := by
    obtain ⟨n,hn,hc,_⟩ := htw
    exact ⟨n,hn,hc⟩
  have hr : RationalDiv C := by
    intro P
    obtain ⟨a,ha⟩ := integralCanonical h.1.1.2.1 P
    obtain ⟨b,hb⟩ := rationalOfQCartier hq P
    rw [Finsupp.add_apply,ha] at hb
    exact ⟨b-a,by rw [Rat.cast_sub,Rat.cast_intCast,← hb,add_sub_cancel_left]⟩
  have hpos : 0 ≤ C := add_nonneg h.1.2.1 (smul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    (Finset.sum_nonneg fun i _ => rowNonneg ht (fun j => (hR j).1) i))
  refine ⟨hr,⟨hpos,⟨h.1.1.1,h.1.1.2.1,qCartierReal hq⟩,?_⟩,?_⟩
  · intro W hw a E
    obtain ⟨L,⟨hL,hp⟩,hu⟩ := canonicalLift a h.1.1.1 hw K h.1.1.2.1
    have hdis (i) : ∃ d : ℝ, 0 ≤ d ∧ PullbackCoeff a (D i) E (1+L E-d) := by
      obtain ⟨d,⟨J,hJ,hJ',he⟩,hd⟩ := (hR i).2.2.2.2.2 W hw a E
      obtain rfl := hu J ⟨hJ,hJ'⟩
      exact ⟨d,hd,he⟩
    choose d hd hd' using hdis
    refine ⟨(m : ℝ)⁻¹ * ∑ i, d i,⟨L,hL,hp,?_⟩,mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hd i)⟩
    have hb := coeffSmul (coeffSum Finset.univ hd') (m : ℝ)⁻¹
    rw [hadj,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_sub,inv_mul_cancel_left₀ hm'] at hb
    exact hb
  change K+C-0 ∈ rationalTwists π
  rwa [sub_zero]

theorem zeroPlace [IsAlgClosed k] (h : LC K B) (hn : ¬ KltPair K B) :
    ∃ (W : Variety k) (_ : IsNormal W.S) (a : Modification W X) (E : Prime W),
      LogDiscrepancy a K B E 0 := by
  by_contra hz
  refine hn ⟨h.2.1,h.1,fun W hw a => ?_⟩
  obtain ⟨L,⟨hL,hp⟩,hu⟩ := canonicalLift a h.2.1.1 hw K h.2.1.2.1
  refine ⟨L,hL,hp,fun E => ?_⟩
  obtain ⟨d,⟨J,hJ,hJ',he⟩,hd⟩ := h.2.2 W hw a E
  obtain rfl := hu J ⟨hJ,hJ'⟩
  have hp' : 0 < d := lt_of_le_of_ne hd fun h0 =>
    hz ⟨W,hw,a,E,⟨_,hL,hp,by rwa [h0]⟩⟩
  exact ⟨_,he,sub_lt_self _ hp'⟩


private theorem prefixFraction (hm : h < m) (hf : Fractions B (-(K+B)) R) :
    Fractions B (-(K+B)) (R ∘ Fin.castLE hm) := by
  intro c z P
  let y : Fin m → ℤ := Function.extend (Fin.castLE hm) z (fun _ => 0)
  have hs : ∑ i, z i • R (Fin.castLE hm i) = ∑ i, y i • R i := by
    refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective _) _ _ ?_ ?_
    · intro i hi
      simp [y,Function.extend_apply' _ _ _ hi]
    intro i
    rw [show y (Fin.castLE hm i) = z i from (Fin.castLE_injective hm).extend_apply _ _ i]
  simpa only [Function.comp_apply,hs] using hf c y P

private def avgSet (e : ℕ → ℕ → ℚ) (m : ℕ) : Set ℚ :=
  codes (n := m) (fun _ => avgWeights e)

private theorem avgDCC (ht : Triangular ls e) : DCC (avgSet e h) :=
  codesDCC (fun _ i => (avgPositive ht i).le) monotone_const

private theorem avgCoeffs [IsAlgClosed k] (ht : Triangular ls e) (hp : RationalPair K B)
    {S : Fin (h+1) → Divisor X}
    (hS : ∀ i, 0 ≤ S i ∧ QCartier (S i))
    (hf : Fractions B (-(K+B)) S)
    (hc : Completion π K (B + ((h+1 : ℕ) : ℝ)⁻¹ • ∑ i, row e i S)) :
    Coefficients (B + ((h+1 : ℕ) : ℝ)⁻¹ • ∑ i, row e i S) (avgSet e h) := by
  have hf' : Fractions B (K+B) S := by
    intro c z P
    simpa only [smul_neg,neg_smul,neg_neg] using hf (-c) z P
  rw [avgRow] at hc ⊢
  exact (completionCodes (w := fun _ => avgWeights e) 0 (avgPositive ht) (kltSubLC hp.1)
    hp.2.1 (fun i => ⟨(hS i).2,(hS i).1⟩) hf' hc).1


private theorem meanChoice [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1)) (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i)
    {a : ℕ} (hn : ¬∃ z : ℤ, ls a = z) (ha : a ≤ h) (hm : h < m)
    (hz : IsIso Z.toSpec) (hπ : Contraction π) (hrank : RankOne π) (hq : QFactorial X)
    (hA : Ample π (-K)) (pair : RationalPair K B)
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel π (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B+row e i R)) (hf : Fractions B (-(K+B)) R) :
    DivisorRows.{u} p d (h+1) ls e ∨ ∃ C, RankOneCompletion π K C (avgSet e h) := by
  let S := R ∘ Fin.castLE hm
  have hs i : 0 ≤ S i ∧ QCartier (S i) ∧ QRel π (S i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B+row e i S) := by
    unfold S
    rw [← shortRow hm]
    exact hR (Fin.castLE hm i)
  let C := B + ((h+1 : ℕ) : ℝ)⁻¹ • ∑ i, row e i S
  have hc : Completion π K C := meanCompletion (Nat.succ_pos _) ht pair hs
  have hf' := prefixFraction hm hf
  by_cases hk : KltPair K C
  · exact Or.inr ⟨C,hz,hπ,hrank,hq,hA,hk,
      avgCoeffs ht pair (fun i => ⟨(hs i).1,(hs i).2.1⟩) hf' hc,hc.2.2⟩
  obtain ⟨W,hw,b,E,he⟩ := zeroPlace hc.2.1 hk
  exact Or.inl (lowerRows hp hr pr hd ht hpos hn (Nat.lt_succ_of_le ha) pair
    (fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.2⟩) hf' b hw E he)


theorem sumPrime (w : Divisor X →ₗ[ℝ] ℝ) (D : Divisor X) :
    w D = ∑ P ∈ D.support, D P * w P.divisor := by
  have he : D = ∑ P ∈ D.support, D P • P.divisor := by
    ext R
    rw [Finset.sum_apply',Finset.sum_eq_single R]
    · simp [Prime.divisor]
    · intro Q _ hne
      simp [Prime.divisor,hne]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  calc
    _ = w (∑ P ∈ D.support, D P • P.divisor) := congrArg w he
    _ = _ := by simp [map_smul,smul_eq_mul]

private theorem primitiveQ [IsAlgClosed k] (hx : IsNormal X.S) (hπ : Contraction π)
    {w : Divisor X →ₗ[ℝ] ℝ} (hw : PrimitiveDegree π w)
    {D F : Divisor X} (he : QRel π D F) : w D = w F := by
  obtain ⟨m,hm,hb⟩ := he
  have hlin : RelLinEq π (D-F) 0 := by
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (D-F),fun _ => hb,?_⟩
    rw [sub_zero,Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]
  rw [← sub_eq_zero,← map_sub,hw.2.2.1]
  exact numericalOfLinear π hπ.1 hx _ _ hlin

private def BoundedDegree (π : X.S ⟶ Z.S) (K B : Divisor X) (N : ℕ) : Prop :=
  ∃ w : Divisor X →ₗ[ℝ] ℝ, 0 < w (-(K+B)) ∧ w (-(K+B)) ≤ N ∧
    (∀ D F, QRel π D F → w D = w F) ∧
    ∀ D : Divisor X, (∀ P, Horizontal π P → ∃ z : ℤ, D P = z) → ∃ z : ℤ, w D = z

private theorem rankDegree [IsAlgClosed k] (hz : IsIso Z.toSpec) (hπ : Contraction π)
    (h : RationalPair K B)
    (he : ∃ A : Divisor X, RationalDiv A ∧ 0 ≤ A ∧ QRel π (-(K+B)) A ∧
        ∃ P, Horizontal π P ∧ 0 < A P)
    {w : Divisor X →ₗ[ℝ] ℝ} (hw : PrimitiveDegree π w) (hw' : ∀ P : Prime X, 0 < w P.divisor)
    {N : ℕ} (hN : w (-K) ≤ N) : BoundedDegree π K B N := by
  refine ⟨w,?_,?_,fun _ _ => primitiveQ h.1.1.1 hπ hw,
    fun D hD => hw.1 D (fun P => hD P (Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)))⟩
  · obtain ⟨A,_,ha,hrel,P,_,hP⟩ := he
    rw [primitiveQ h.1.1.1 hπ hw hrel,sumPrime]
    exact Finset.sum_pos' (fun Q _ => mul_nonneg (ha Q) (hw' Q).le)
      ⟨P,Finsupp.mem_support_iff.mpr hP.ne',mul_pos hP (hw' P)⟩
  · have hn : 0 ≤ w B := by
      rw [sumPrime]
      exact Finset.sum_nonneg fun P _ => mul_nonneg (h.1.2.1 P) (hw' P).le
    rw [map_neg,map_add]
    rw [map_neg] at hN
    linarith


private theorem clearDegree {M N : ℕ} (hM : 0 < M)
    (hw : BoundedDegree π K B N) (hk : IsCanonical K)
    (hhor : ∀ P : Prime X, Horizontal π P →
      (∃ z : ℤ, (M : ℝ) * B P = z) ∧ ∀ j, ∃ z : ℤ, (M : ℝ) * R j P = z)
    (j : Fin m) (hrel : QRel π (R j) ((ls j.val : ℝ) • (-(K+B)))) :
    ∃ z : ℤ, ((N*M).factorial : ℚ) * ls j.val = z := by
  obtain ⟨w,hwpos,hwle,hq,hint⟩ := hw
  obtain ⟨q,hq'⟩ := hint (M • (-(K+B))) (fun P hP => by
    obtain ⟨z,hz⟩ := integralCanonical hk P
    obtain ⟨b,hb⟩ := (hhor P hP).1
    refine ⟨-((M:ℤ)*z+b),?_⟩
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,Finsupp.neg_apply,Finsupp.add_apply,hz,
      Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,← hb]
    ring)
  rw [map_nsmul,nsmul_eq_mul] at hq'
  have hqpos : 0 < q := by
    exact_mod_cast (show 0 < (q : ℝ) by rw [← hq']; exact mul_pos (Nat.cast_pos.mpr hM) hwpos)
  have hqle : q.toNat ≤ N*M := by
    have hv : (q : ℝ) ≤ N*M := by
      rw [← hq',mul_comm]
      exact mul_le_mul_of_nonneg_right hwle (Nat.cast_nonneg _)
    have h' : q ≤ ((N*M : ℕ) : ℤ) := by exact_mod_cast hv
    omega
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0 < q.toNat by omega) hqle
  obtain ⟨z,hz⟩ := hint (M • R j) (fun P hP => by
    rw [Finsupp.nsmul_apply,nsmul_eq_mul]; exact (hhor P hP).2 j)
  rw [map_nsmul,nsmul_eq_mul,hq _ _ hrel,map_smul,smul_eq_mul,mul_left_comm,hq'] at hz
  refine ⟨a*z,?_⟩
  have eq : ls j.val * (q : ℚ) = z := by exact_mod_cast hz
  rw [ha,Int.cast_mul,Int.cast_natCast,← eq,Nat.cast_mul,
    show (q.toNat : ℚ) = q by exact_mod_cast Int.toNat_of_nonneg hqpos.le]
  ring


/-- Rows in either of the terminal cases of Mori reduction. -/
def TerminalRows (p d m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (π : X.S ⟶ Z.S) (K B : Divisor X) (R : Fin m → Divisor X),
    topologicalKrullDim X.S ≤ d ∧ Contraction π ∧ LC K B ∧ RationalDiv B ∧
    (∃ D : Divisor X, RationalDiv D ∧ 0 ≤ D ∧ QRel π (-(K+B)) D ∧
        ∃ P : Prime X, Horizontal π P ∧ 0 < D P) ∧
    (∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel π (R i) ((ls i.val : ℝ) • (-(K+B))) ∧
      LC K (B + row e i R)) ∧ Fractions B (-(K+B)) R ∧
    (topologicalKrullDim X.S = topologicalKrullDim Z.S+1 ∨
      (IsIso Z.toSpec ∧ RankOne π ∧ QFactorial X ∧ Ample π (-K) ∧ KltPair K B))

set_option maxHeartbeats 1000000 in
/-- Uniformly bounded index controls the denominators when the
average is klt. Otherwise one descends to the smaller dimension. -/
theorem terminalReduction (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ht : Triangular ls e) (hpos : ∀ i, 0 < ls i)
    (hfin : ∀ J, DCC J → Set.Finite {v | HorizontalValue.{u} p (d+1) J v})
    (hind : ∀ I : Set ℚ, DCC I → ∃ N : ℕ,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K C : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ),
        topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)) → RankOneCompletion π K C I →
        PrimitiveDegree π w → w (-K) ≤ N)
    (h : ∀ n, ∃ m ≥ n, TerminalRows.{u} p (d+1) m ls e) :
    CommonDenominator ls ∨ ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e := by
  by_cases hall : ∀ i, ∃ z : ℤ, ls i = z
  · exact Or.inl ⟨1,one_pos,fun i => by simpa using hall i⟩
  obtain ⟨a,ha⟩ := not_forall.mp hall
  obtain ⟨M,hM,hclear⟩ := horizontalDenominator ht ha hfin
  by_cases hsmall : ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e
  · exact Or.inr hsmall
  push Not at hsmall
  obtain ⟨b,hb⟩ := hsmall
  let t := max a b
  obtain ⟨N,hN⟩ := hind (avgSet e t) (avgDCC ht)
  let c := max 2 N
  refine Or.inl ⟨(c*M).factorial,Nat.factorial_pos _,fun i => ?_⟩
  obtain ⟨m,hlen,k,hk,halg,hchar,X,Z,π,K,B,R,hd,hπ,hl,hB,he,hR,hf,hcase⟩ :=
    h (max t i+1)
  have ht' : t < m := by omega
  have hhor := hclear k X Z π K B m R (by omega) hd hπ hl hB hR hf
  let j : Fin m := ⟨i,by omega⟩
  refine clearDegree hM (N := c) ?_ hl.2.1.2.1 hhor j (hR j).2.2.1
  rcases hcase with hdim | ⟨hz,hrank,hq,hamp,hklt⟩
  · obtain ⟨w,hw,hrel,h0,hp,hint⟩ := horizontalDegree π hπ hdim hl.2.1.1 hl.2.1.2.1
    obtain ⟨A,_,hA,hQ,P,hP,hpos⟩ := he
    refine ⟨w,(hrel _ _ hQ).symm ▸ hp A hA P hP hpos,?_,hrel,hint⟩
    have hc : (2 : ℝ) ≤ c := by exact_mod_cast le_max_left 2 N
    rw [map_neg,map_add]
    linarith [h0 _ hl.1]
  have hKB := Branch.addQ (hq _ (integralCanonical hl.2.1.2.1)) (Gap.qWeil hq hB)
  have pair : RationalPair K B := ⟨hklt,hB,hKB⟩
  rcases meanChoice hp hr pr hd ht hpos ha (le_max_left a b) ht' hz hπ hrank hq hamp pair hR hf with
    hs | ⟨C,hC⟩
  · exact (hb (t+1) (by omega) hs).elim
  obtain ⟨w,hw,hw'⟩ := primitiveExists hp hC
  exact rankDegree hz hπ pair he hw hw'
    ((hN k X Z π K C w hd hC hw).trans (Nat.cast_le.mpr (le_max_right _ _)))

end BCHM.Bounded.Marked
end
