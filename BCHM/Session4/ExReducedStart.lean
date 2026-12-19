module

public import BCHM.Session4.InductionBound
public import BCHM.ExceptionalSteps
public import BCHM.Numerical
public import BCHM.Session1.RationalInterior
public import BCHM.Session2.DilutionRegular
public import BCHM.Session4.ExFloorProgram
public import BCHM.Session4.ExLocalNum
public import BCHM.Session4.ExPullback
public import BCHM.Session4.ExRationalLC
public import BCHM.Session4.Mobile
public import BCHM.Session5.Ample
public import BCHM.Types.Effective
public import BCHM.Types.Steps
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Preparation and the initial floor program with a reduced ample divisor. -/
universe u

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- A reduced ample divisor disjoint in prime support from the initial
boundary may have several components. Its fractional part starts the
same program as a single ample prime. -/
theorem floorSupportedWithReducedDivisor {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hFlip : FloorFlipInput (p := p) U) (K B N H G : Divisor X)
    (hDlt : Dlt K B) (hSNC : ∀ x, SNCAt B x) (hN : 0 ≤ N) (hNum : NumEq π (K+B) N)
    (hFloor : ∀ P, N P ≠ 0 → B P = 1) (γ : ℝ)
    (hH : Ample π H) (hred : ∀ P, H P = 0 ∨ H P = 1) (hHG : ∀ P, H P ≠ 0 → G P = 0)
    (hγ : 0 < γ) (hγ' : γ < 1/2) (hBG : B = G+γ • H)
    (hUpper : Ample π (K+G+(1/2 : ℝ) • H)) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  have hSub := hDlt.1.2.1
  have hx := hSub.1
  have hreal := Dilution.realCartierOnRegular hx (fun x => (hSNC x).1)
  have hFac : QFactorial X := fun D hD => rationalCartierOfReal (hreal D) <| by
    intro P
    obtain ⟨m,hm⟩ := hD P
    exact ⟨m,by exact_mod_cast hm⟩
  let d := (1/2 : ℝ)-γ
  have hd : 0 < d := sub_pos.mpr hγ'
  let C := d • H
  have hHeff : 0 ≤ H := fun P => by rcases hred P with hp|hp <;> simp [hp]
  have hC : 0 ≤ C := smul_nonneg hd.le hHeff
  have hOn (t : ℝ) (P : Prime X) (hP : H P = 1) : (B+t • C) P = γ+t*d := by
    simp [hBG,C,hHG P (hP.trans_ne one_ne_zero),hP,smul_eq_mul]
  have hOff (t : ℝ) (P : Prime X) (hP : H P = 0) : (B+t • C) P = B P := by
    simp [C,hP]
  have hTop (t : ℝ) (ht : t ∈ Set.Icc 0 1) : γ+t*d ≤ (1/2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right ht.2 hd.le
    dsimp [d] at hm
    change γ+t*((1/2 : ℝ)-γ) ≤ (1/2 : ℝ)
    linarith only [hm]
  have hS (t : ℝ) (P : Prime X) (hP : (B+t • C) P ≠ 0) : B P ≠ 0 := by
    rcases hred P with hp|hp
    · rwa [hOff t P hp] at hP
    · have hb : B P = γ := by simpa only [zero_smul,add_zero,zero_mul] using hOn 0 P hp
      rw [hb]
      exact hγ.ne'
  have hFrac (t : ℝ) (ht : t ∈ Set.Icc 0 1) : γ • H ≤ Fraction (B+t • C) := by
    intro P
    rcases hred P with hp|hp
    · have hEff := add_nonneg hDlt.1.1 (smul_nonneg ht.1 hC)
      have h₀ : 0 ≤ Fraction (B+t • C) P := by
        rw [Fraction,Finsupp.filter_apply]
        split_ifs <;> first | exact hEff P | exact le_rfl
      simpa [hp] using h₀
    · have hne : (B+t • C) P ≠ 1 := by rw [hOn t P hp]; linarith only [hTop t ht]
      rw [Fraction,Finsupp.filter_apply,ite_eq_left hne,hOn t P hp]
      simpa [hp] using (le_add_of_nonneg_right (mul_nonneg ht.1 hd.le) : γ ≤ γ+t*d)
  have hCoeff (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      Dlt K (B+t • C) ∧ AmpleFraction π (B+t • C) := by
    have hB₀ : 0 ≤ B+t • C := add_nonneg hDlt.1.1 (smul_nonneg ht.1 hC)
    have hS' x := snc_of_subset (B+t • C) B (hS t) x (hSNC x)
    have hLC : LC K (B+t • C) := by
      refine ⟨hB₀,(sncSubLC K _ ⟨hx,hSub.2.1,hreal _⟩ hS').mpr ?_⟩
      intro P
      rcases hred P with hp|hp
      · rw [hOff t P hp]
        exact hDlt.1.2.bound P
      · rw [hOn t P hp]
        exact (hTop t ht).trans (by norm_num)
    exact ⟨⟨hLC,⊤,fun x _ => hS' x,by simp⟩,
      γ • H,smul_nonneg hγ.le hHeff,ampleScale hH hγ,hFrac t ht⟩
  have hUpperEq : B+C = G+(1/2 : ℝ) • H := by
    rw [hBG,show C = d • H by rfl,add_assoc,← add_smul]
    have he : γ+d = (1/2 : ℝ) := by unfold d; ring
    rw [he]
  have hNef : Nef π (K+B+(1 : ℝ) • C) := by
    rw [one_smul,add_assoc,hUpperEq,← add_assoc]
    exact Session5.nefOfAmple hUpper
  let s : Stage U := ⟨X,π,hπ,hFac,K,B,C,hDlt⟩
  have hControl : 0 ≤ C ∧ ∃ η : ℝ, 0 < η ∧ η • C ≤ Fraction B := by
    refine ⟨hC,γ/d,div_pos hγ hd,?_⟩
    have hEq : (γ/d) • C = γ • H := by
      change (γ/d) • (d • H) = γ • H
      rw [smul_smul,div_mul_cancel₀ _ hd.ne']
    rw [hEq]
    simpa only [zero_smul,add_zero] using hFrac 0 ⟨le_rfl,zero_le_one⟩
  exact floorSupportedProgram hp s hr hFlip N hN hNum hFloor 1 one_pos hNef hControl hCoeff

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- A fixed ample direction dominates every boundary with a prescribed
finite set of allowed components, uniformly in their coefficients. -/
theorem uniformBoundaryAmple (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (K A : Divisor X) (hA : Ample π A) (F : Finset (Prime X)) :
    ∃ r : ℝ, 0 < r ∧ ∀ T : Divisor X, IsBoundary T → T.support ⊆ F → Ample π (K+T+r • A) := by
  have hr := realCartierOfFactorial hf
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨e,he,hOpen⟩ := ampleOpen π hπ hx A K hA (hr K)
    let t := e / 2
    have ht : 0 < t := half_pos he
    have ho : |t| < e := by rw [abs_of_pos ht]; exact half_lt_self he
    have hm : Ample π (K+t⁻¹ • A) := by
      simpa only [smul_add,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,add_comm] using
        Session1.scale_ample π (hOpen t ho) (inv_pos.mpr ht)
    refine ⟨t⁻¹,inv_pos.mpr ht,fun T hT hF => ?_⟩
    have hzero : T = 0 := Finsupp.support_eq_empty.mp (Finset.Subset.antisymm hF (Finset.empty_subset _))
    simpa [hzero] using hm
  | @insert P F hP ih =>
    obtain ⟨r,hr₀,hrA⟩ := ih
    obtain ⟨e,he,hOpen⟩ := ampleOpen π hπ hx A P.divisor hA (hr _)
    let t := e / 2
    have ht : 0 < t := half_pos he
    refine ⟨r + t⁻¹,add_pos hr₀ (inv_pos.mpr ht),fun T hT hF => ?_⟩
    let S := T.erase P
    have hS (Q : Prime X) : S Q = if Q = P then 0 else T Q := by
      by_cases hQ : Q = P
      · subst Q; simp [S]
      · simp [S,Finsupp.erase_apply,hQ,Ne.symm hQ]
    have hST : S + T P • P.divisor = T := by
      ext Q
      by_cases hQ : Q = P
      · subst Q; simp [hS,Prime.divisor]
      · simp [hS,hQ,Prime.divisor,Ne.symm hQ]
    have hSb : IsBoundary S := by
      constructor
      · intro Q
        change 0 ≤ S Q
        rw [hS]
        split_ifs
        · exact le_rfl
        · exact hT.1 Q
      · intro Q
        rw [hS]
        split_ifs
        · exact zero_le_one
        · exact hT.2 Q
    have hSf : S.support ⊆ F := by
      intro Q hQ
      have h₀ := Finsupp.mem_support_iff.mp hQ
      rw [hS] at h₀
      split_ifs at h₀ with hQP
      · exact (h₀ rfl).elim
      · exact (Finset.mem_insert.mp (hF (Finsupp.mem_support_iff.mpr h₀))).resolve_left hQP
    have hTo : |t * T P| < e := by
      rw [abs_of_nonneg (mul_nonneg ht.le (hT.1 P))]
      calc
        t * T P ≤ t := by simpa using mul_le_mul_of_nonneg_left (hT.2 P) ht.le
        _ < e := half_lt_self he
    have hPa : Ample π (t⁻¹ • A + T P • P.divisor) := by
      have heq : t⁻¹ * (t * T P) = T P := by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
      simpa only [smul_add,smul_smul,heq] using
        Session1.scale_ample π (hOpen (t * T P) hTo) (inv_pos.mpr ht)
    have hn := Session1.ample_sum π (hrA S hSb hSf) hPa
    rwa [show K+S+r • A+(t⁻¹ • A+T P • P.divisor) = K+T+(r+t⁻¹) • A by
      rw [add_smul]
      calc
        _ = K+(S+T P • P.divisor)+(r • A+t⁻¹ • A) := by abel
        _ = _ := by rw [hST]] at hn

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Rationalize a real ample divisor on its given finite support,
preserving the sign of each coefficient. -/
theorem rationalAmpleSameSigns (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (D : Divisor X) (hD : Ample π D) :
    ∃ G : Divisor X, RationalDiv G ∧ Ample π G ∧
      ∀ P, (G P = 0 ↔ D P = 0) ∧ (0 < G P ↔ 0 < D P) := by
  have round (F : Finset (Prime X)) (A : Divisor X) (hA : Ample π A)
      (hr : ∀ Q, Q ∉ F → ∃ q : ℚ, A Q = (q : ℝ)) :
      ∃ G : Divisor X, RationalDiv G ∧ Ample π G ∧
        ∀ P, (G P = 0 ↔ A P = 0) ∧ (0 < G P ↔ 0 < A P) := by
    induction F using Finset.induction_on generalizing A with
    | empty =>
      exact ⟨A,fun Q => hr Q (Finset.notMem_empty Q),hA,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
    | @insert P F hP ih =>
      by_cases hz : A P = 0
      · refine ih A hA (fun Q hQ => ?_)
        by_cases he : Q = P
        · subst Q
          exact ⟨0,by simpa using hz⟩
        · exact hr Q (by simp [he,hQ])
      have hu : 0 < |A P| := abs_pos.mpr hz
      obtain ⟨e,he,hOpen⟩ :=
        ampleOpen π hπ hx A P.divisor hA (realCartierOfFactorial hf _)
      let b := min e |A P|
      have hb : 0 < b := lt_min he hu
      obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn (sub_lt_self (A P) hb)
      have hε : |(q : ℝ)-A P| < e := by
        rw [abs_of_neg (sub_neg.mpr hqhi)]
        have hle : b ≤ e := min_le_left _ _
        linarith only [hqlo,hle]
      have hqp : 0 < (q : ℝ) ↔ 0 < A P := by
        constructor
        · exact fun h => h.trans hqhi
        · intro hp
          have hle : b ≤ A P := (min_le_right e _).trans (abs_of_pos hp).le
          linarith only [hqlo,hle]
      have hq0 : (q : ℝ) ≠ 0 := by
        rcases lt_or_gt_of_ne hz with h|h
        · exact (hqhi.trans h).ne
        · exact ((hqp.mpr h)).ne'
      let J := A+((q : ℝ)-A P) • P.divisor
      have hJp : J P = (q : ℝ) := by simp [J,Prime.divisor]
      have hJq (Q : Prime X) (hQ : Q ≠ P) : J Q = A Q := by
        simp [J,Prime.divisor,Ne.symm hQ]
      have hJa : Ample π J := hOpen _ hε
      obtain ⟨G,hGr,hGa,hSign⟩ := ih J hJa (fun Q hQ => by
        by_cases hQP : Q = P
        · subst Q
          exact ⟨q,hJp⟩
        · rw [hJq Q hQP]
          exact hr Q (by simp [hQP,hQ]))
      refine ⟨G,hGr,hGa,fun Q => ?_⟩
      obtain ⟨h0,h1⟩ := hSign Q
      by_cases hQP : Q = P
      · subst Q
        rw [hJp] at h0 h1
        exact ⟨h0.trans (Iff.intro (fun hh => (hq0 hh).elim) (fun hh => (hz hh).elim)),
          h1.trans hqp⟩
      · rw [hJq Q hQP] at h0 h1
        exact ⟨h0,h1⟩
  exact round D.support D hD (fun Q hQ => ⟨0,by
    simpa using Finsupp.notMem_support_iff.mp hQ⟩)

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Removing a small portion of a divisor preserves the strict
coefficient bound. Wherever the removed portion is positive,
the old boundary must already be positive. -/
theorem smallBoundaryRemoval (B A : Divisor X) (hB : 0 ≤ B) (hLt : ∀ P, B P < 1)
    (hA : ∀ P, 0 < A P → 0 < B P) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ B-ε • A ∧ (∀ P, (B-ε • A) P < 1) ∧
      ∀ P, 0 < B P → 0 < (B-ε • A) P := by
  let I := ↥A.support
  let d (P : I) := if 0 < A P.val then min (B P.val) (1-B P.val) else 1-B P.val
  let g (P : I) := |A P.val|
  have hg (P : I) : 0 < g P := abs_pos.mpr (Finsupp.mem_support_iff.mp P.property)
  obtain ⟨ε,hε,hRes⟩ := ExceptionalSteps.reserve d g hg
  have hBound (P : Prime X) (hP : A P ≠ 0) :
      ε * |A P| < if 0 < A P then min (B P) (1-B P) else 1-B P := by
    let j : I := ⟨P,Finsupp.mem_support_iff.mpr hP⟩
    have hd : 0 < d j := by
      dsimp [d]
      split_ifs with ht
      · exact lt_min (hA P ht) (sub_pos.mpr (hLt P))
      · exact sub_pos.mpr (hLt P)
    have hh : ε < d j / g j := hRes {j} _ ⟨j,Set.mem_singleton _,hd⟩ (by
      intro Q hQ
      obtain rfl := Set.mem_singleton_iff.mp hQ
      rw [div_mul_cancel₀ _ (hg j).ne',sub_self])
    exact (lt_div_iff₀ (hg j)).mp hh
  have hPos (P : Prime X) (hp : 0 < A P) : 0 < (B-ε • A) P := by
    have he := hBound P hp.ne'
    rw [if_pos hp,abs_of_pos hp] at he
    simpa only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,sub_pos] using
      he.trans_le (min_le_left (B P) (1-B P))
  have hGe (P : Prime X) (hp : A P ≤ 0) : B P ≤ (B-ε • A) P := by
    have he := mul_nonpos_of_nonneg_of_nonpos hε.le hp
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith only [he]
  refine ⟨ε,hε,fun P => ?_,fun P => ?_,fun P hp => ?_⟩
  · exact (lt_or_ge 0 (A P)).elim (fun h => (hPos P h).le)
      (fun h => (hB P).trans (hGe P h))
  · by_cases h0 : A P = 0
    · simpa [h0] using hLt P
    have he := hBound P h0
    have he' : ε * |A P| < 1-B P := he.trans_le (by split_ifs <;> first | exact min_le_right _ _ | exact le_rfl)
    have h_neg : -(ε * A P) ≤ ε * |A P| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hε.le
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith only [he',h_neg]
  · exact (lt_or_ge 0 (A P)).elim (hPos P) (fun h => hp.trans_le (hGe P h))

/-- Once a sufficiently positive reduced divisor transverse to the
modified boundary is supplied, its small addition returns the numerical
adjoint and provides the uniform ampleness required for raising. -/
theorem smoothPreparedByCut (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (L B N A : Divisor X)
    (hL : IsCanonical L) (hB : 0 ≤ B) (hLt : ∀ P, B P < 1)
    (hN : 0 ≤ N) (hNB : ∀ P, N P ≠ 0 → 0 < B P)
    (hNum : NumEq π (L+B) N) (hA : Ample π A) (hApos : ∀ P, 0 < A P → 0 < B P)
    (cut : ∀ (G : Divisor X) (δ : ℝ), 0 < δ → G = B-δ • A →
      ∀ n₀ : ℕ, ∃ (m : ℕ) (H : Divisor X), n₀ ≤ m ∧
        (∀ P, H P = 0 ∨ H P = 1) ∧
        (∀ P, H P ≠ 0 → G P = 0) ∧ (∀ x, SNCAt (G+H) x) ∧
        NumEq π H (m • A)) :
    ∃ (D G H : Divisor X) (γ : ℝ), KltPair L D ∧ (∀ x, SNCAt D x) ∧
      NumEq π (L+D) N ∧ support N ⊆ support D ∧ Ample π H ∧
      (∀ P, H P = 0 ∨ H P = 1) ∧ (∀ P, H P ≠ 0 → G P = 0) ∧
      (∀ P, H P ≠ 0 → N P = 0) ∧ 0 < γ ∧ γ < 1/2 ∧ D = G+γ • H ∧
      ∀ T, IsBoundary T → T.support ⊆ G.support → Ample π (L+T+(1/2 : ℝ) • H) := by
  obtain ⟨δ,hδ,hG₀,hGlt,hGpos⟩ := smallBoundaryRemoval B A hB hLt hApos
  let G := B-δ • A
  obtain ⟨r,hr,hMargin⟩ := uniformBoundaryAmple hπ hx hf L A hA G.support
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (2 * max δ r)
  obtain ⟨m,H,hm,hHred,hHG,hSNC,hHLin⟩ := cut G δ hδ rfl n₀
  have hm₀ : 2 * max δ r < (m : ℝ) := hn₀.trans_le (by exact_mod_cast hm)
  have hmδ : 2*δ < (m : ℝ) := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans_lt hm₀
  have hmr : 2*r < (m : ℝ) := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans_lt hm₀
  have hmPos : 0 < (m : ℝ) := (mul_pos (by norm_num : (0 : ℝ) < 2) hδ).trans hmδ
  let γ := δ/(m : ℝ)
  have hγ : 0 < γ := div_pos hδ hmPos
  have hγmax : γ < (1/2 : ℝ) := (div_lt_iff₀ hmPos).mpr (by linarith only [hmδ])
  have hH₀ : 0 ≤ H := fun P => by rcases hHred P with e|e <;> simp [e]
  have hReal := realCartierOfFactorial hf
  have hHNum (C : Curve X) (hC : C.Vertical π) : degree C H = degree C (m • A) :=
    Session1.degree_eq hx (hReal H) (hReal (m • A)) hHLin hC
  have hH : Ample π H := ampleOfNumericComparison hπ hx (hReal H) (hReal _) hHNum (by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ampleScale hA hmPos)
  have hHN (P : Prime X) (hp : H P ≠ 0) : N P = 0 := by
    by_contra hn
    exact (hGpos P (hNB P hn)).ne' (hHG P hp)
  let D := G+γ • H
  have hD₀ : 0 ≤ D := add_nonneg hG₀ (smul_nonneg hγ.le hH₀)
  have hSub : SubPair L D := ⟨hx,hL,realCartierOfFactorial hf _⟩
  have hDLt (P : Prime X) : D P < 1 := by
    rcases hHred P with he|he
    · simpa [D,G,he] using hGlt P
    · have hz := hHG P (he.trans_ne one_ne_zero)
      simpa [D,hz,he] using hγmax.trans (by norm_num : (1/2 : ℝ) < 1)
  have hSNC' (x : X.S) : SNCAt D x := by
    apply snc_of_subset D (G+H) _ x (hSNC x)
    intro P hp
    by_contra hn
    have hsum : G P + H P = 0 := hn
    have hGz : G P = 0 ∧ H P = 0 := (add_eq_zero_iff_of_nonneg (hG₀ P) (hH₀ P)).mp hsum
    exact hp (by simp [D,hGz.1,hGz.2])
  have hKlt : KltPair L D := by
    obtain ⟨E,hE,_,hPush⟩ := pullbackExists hx hx (Modification.identity X) _ hSub.2.2
    rw [show E = L+D from Finsupp.ext fun P => hPush P P rfl] at hE
    exact ⟨hSub,hD₀,(kltOnResolution _ _ hSub _ hx L D hL
      (fun _ _ h => congrArg L (Subtype.ext h)) hE hSNC').mpr hDLt⟩
  have hRight : L+G+γ • (m • A) = L+B := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,show γ*(m : ℝ) = δ from
      div_mul_cancel₀ δ hmPos.ne']
    dsimp only [G]
    abel
  have hEqNum : NumEq π (L+D) N := by
    refine ⟨hReal _,fun C hC => ?_⟩
    have hOne : degree C (L+D) = degree C (L+B) := by
      rw [show L+D = L+G+γ • H by simp [D,add_assoc],← hRight,
        linearDegree hx C _ _ _ (hReal (L+G)) (hReal H),
        linearDegree hx C _ _ _ (hReal (L+G)) (hReal (m • A)),hHNum C hC]
    rw [degreeSub hx C (hReal (L+D)) (hReal N),hOne,
      Session1.degree_eq hx (hReal (L+B)) (hReal N) hNum hC,sub_self]
  refine ⟨D,G,H,γ,hKlt,hSNC',hEqNum,?_,hH,hHred,hHG,hHN,hγ,hγmax,rfl,?_⟩
  · simp only [support,Set.iUnion_subset_iff]
    intro P hP x hx'
    have hp := hGpos P (hNB P (Finsupp.mem_support_iff.mp hP))
    have hDp : 0 < D P := by
      exact add_pos_of_pos_of_nonneg hp (mul_nonneg hγ.le (hH₀ P))
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hDp.ne',hx'⟩
  · intro T hT hTG
    have hmargin := hMargin T hT hTG
    have hmargin' : Ample π (L+T+((m : ℝ)/2) • A) := by
      have he : 0 < (m : ℝ)/2-r := by linarith only [hmr]
      have ha := Session1.ample_sum π hmargin (ampleScale hA he)
      rw [add_assoc,← add_smul,show r+((m : ℝ)/2-r) = (m : ℝ)/2 by ring] at ha
      exact ha
    refine ampleOfNumericComparison hπ hx (hReal _) (hReal _) ?_ hmargin'
    intro C hC
    rw [← show (1/2 : ℝ) • (m • A) = ((m : ℝ)/2) • A by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]; ring_nf]
    rw [linearDegree hx C _ _ _ (hReal (L+T)) (hReal H),
      linearDegree hx C _ _ _ (hReal (L+T)) (hReal (m • A)),hHNum C hC]

end BCHM.Session4
end
