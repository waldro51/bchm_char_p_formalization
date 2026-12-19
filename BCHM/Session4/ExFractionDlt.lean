module

public import BCHM.Types.Directed
import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.DirLow
import BCHM.Session4.DirRepresentative
import BCHM.Session4.Strict
import BCHM.Divisors
import BCHM.Session2.DilutionDescent
import BCHM.Session5.Rational
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}

/-- A Q-factorial dlt boundary can be increased slightly on its
fractional support and remain dlt. -/
theorem enlargeFractionDlt {p : ℕ} [CharP k p] (hp : p.Prime) (hf : QFactorial X)
    (h : Dlt K B) : ∃ ε : ℝ, 0 < ε ∧ Dlt K (B+ε • Fraction B) := by
  let F := Fraction B
  have hF : 0 ≤ F := by
    intro P
    change (0 : ℝ) ≤ Fraction B P
    rw [Fraction,Finsupp.filter_apply]
    split_ifs <;> first | exact h.1.1 P | exact le_rfl
  have hReal := realCartierOfFactorial hf
  have hx := h.1.2.1.1
  have hF' (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B+t • F := add_nonneg h.1.1 (smul_nonneg ht hF)
  have hSub (t : ℝ) : SubPair K (B+t • F) := ⟨hx,h.1.2.1.2.1,hReal _⟩
  obtain ⟨W,a,L,G,hLG,hL,hG,_,hGmax,_,H,hH,hUnit,hSnc⟩ :=
    Directed.resolve_dlt_pencil hp h F (hReal _) hF le_rfl
  obtain ⟨ε,hε,hBound⟩ := upperPerturbation G H
  have hWPair : SubPair L (G+ε • H) := ⟨hLG.1,hLG.2.1,by
    rw [← add_assoc]
    exact Session1.realAdd hLG.2.2
      (Session1.realSmul (pullRCartier a hx hLG.1 (hReal F) hH) ε)⟩
  have hPull : PullsTo a (K+(B+ε • F)) (L+(G+ε • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hG hH ε
  have hTop : LC K (B+ε • F) := ⟨hF' ε hε.le,
    (Dilution.subLcCrepant a (hSub ε) hWPair hL hPull).mpr <|
      (sncSubLC L _ hWPair (hSnc ε)).mpr fun P => by
        rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
        by_cases hP : G P = 1
        · simp [hP,hUnit P hP]
        · exact (hBound P ((hGmax P).lt_of_ne hP)).le⟩
  let d := ε/2
  have hd : 0 < d := half_pos hε
  have hd' : d+d = ε := by dsimp [d]; ring
  have hMid : LC K (B+d • F) := lcLower hTop (hReal _) (hF' d hd.le)
    (add_le_add_right (smul_le_smul_of_nonneg_right (half_lt_self hε).le hF) B)
  obtain ⟨V,hV,hZero⟩ := h.2
  refine ⟨d,hd,hMid,V,?_,?_⟩
  · intro x hx'
    apply snc_of_subset (B+d • F) B _ x (hV x hx')
    intro P hP hP'
    have hFP : F P = 0 := by simp [F,Fraction,hP']
    exact hP (by simp [hP',hFP])
  · intro T ht b E he
    obtain ⟨N,hN,_,_⟩ := pullbackExists hx ht b F (hReal _)
    have hNonneg := (hN E).nonneg hx hF
    obtain ⟨J,hJ,hJp,hEq⟩ := he
    have hAdj : K+(B+d • F)+d • F = K+(B+ε • F) := by
      rw [add_assoc,add_assoc B,← add_smul,hd']
    have hUpper : LogDiscrepancy b K (B+ε • F) E (-(d*N E)) := by
      refine ⟨J,hJ,hJp,?_⟩
      have hpull := hEq.add_smul (hN E) d
      change PullbackCoeff b (K+(B+d • F)+d • F) E _ at hpull
      rw [hAdj] at hpull
      simpa only [sub_zero,sub_neg_eq_add] using hpull
    obtain ⟨z,hz,hz₀⟩ := hTop.2.2 T ht b E
    rw [← discrepancyUnique (hSub ε) ht hUpper hz] at hz₀
    have hNE : N E = 0 := by
      by_contra! hNE
      exact (neg_lt_zero.mpr (mul_pos hd (hNonneg.lt_of_ne hNE.symm))).not_ge hz₀
    have hRaw := hEq.add_smul (hN E) (-d)
    change PullbackCoeff b (K+(B+d • F)+(-d) • F) E _ at hRaw
    have hBack : K+(B+d • F)+(-d) • F = K+B := by
      rw [add_assoc,add_assoc B,← add_smul,add_neg_cancel,zero_smul,add_zero]
    rw [hBack,hNE,mul_zero,add_zero] at hRaw
    exact hZero T ht b E ⟨J,hJ,hJp,hRaw⟩

/-- Between rational coordinate bounds below a fixed dlt boundary, real
coefficients decompose into rational dlt vertices with the same floor. -/
theorem rationalDltHullWithFloor (hf : QFactorial X) {G D : Divisor X}
    (hG : Dlt K G)
    (hZero : ∀ P, B P = 0 → D P = 0)
    (hOne : ∀ P, B P = 1 → D P = 1 ∧ G P = 1)
    (hFrac : ∀ P, B P ≠ 0 → B P ≠ 1 → 0 < D P ∧ D P < G P) :
    D ∈ convexHull ℝ {E : Divisor X | Dlt K E ∧ QCartier (K+E) ∧
      ∀ P, B P = 1 ↔ E P = 1} := by
  let I := {P : Prime X // P ∈ B.support}
  let c (i : I) := D i.val
  have hq (i : I) : ∃ q : ℚ, B i.val ≠ 1 → c i < (q : ℝ) ∧ (q : ℝ) < G i.val := by
    by_cases hi : B i.val = 1
    · exact ⟨1,fun hn => (hn hi).elim⟩
    · obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (hFrac i.val (Finsupp.mem_support_iff.mp i.property) hi).2
      exact ⟨q,fun _ => ⟨h₀,h₁⟩⟩
  choose q hq using hq
  let cuts := Finset.univ.image c ∪ Finset.univ.image (fun i => (q i : ℝ)-c i)
  let P : Set (I → ℝ) := {z | (∀ i, ∃ a : ℚ, z i = a) ∧
    (∀ i, B i.val = 1 → z i = 1) ∧ ∀ i, B i.val ≠ 1 → 0 < z i ∧ z i < (q i : ℝ)}
  have hc : c ∈ convexHull ℝ P := by
    apply Session5.rationalHull c cuts P
    intro f hf hcuts hRat
    refine ⟨hRat,?_,?_⟩
    · intro i hi
      change f (D i.val) = 1
      rw [(hOne i.val hi).1,hf]
    · intro i hi
      have hci := (hFrac i.val (Finsupp.mem_support_iff.mp i.property) hi).1
      have h₀ := hcuts (c i) (Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ _))) hci
      have h₁ := hcuts ((q i : ℝ)-c i)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (sub_pos.mpr (hq i hi).1)
      rw [map_sub,Session5.linear_rat f hf] at h₁
      exact ⟨h₀,sub_pos.mp h₁⟩
  let lift : (I → ℝ) →ₗ[ℝ] Divisor X := {
    toFun := fun z => ∑ i : I, z i • i.val.divisor
    map_add' := fun z w => by
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun a z => by
      simp only [Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply] }
  have hCoeffIn (z : I → ℝ) (Q : Prime X) (hQ : Q ∈ B.support) :
      lift z Q = z ⟨Q,hQ⟩ := by
    let i : I := ⟨Q,hQ⟩
    let eval : Divisor X →ₗ[ℝ] ℝ := Finsupp.lapply Q
    change eval (∑ j : I, z j • j.val.divisor) = z i
    rw [map_sum,Finset.sum_eq_single i]
    · change (z i • i.val.divisor) Q = z i
      simp [i,Prime.divisor]
    · intro j _ hj
      have he : j.val ≠ Q := fun he => hj (Subtype.ext he)
      change (z j • j.val.divisor) Q = 0
      simp [Prime.divisor,he]
    · simp
  have hCoeffOut (z : I → ℝ) (Q : Prime X) (hQ : Q ∉ B.support) :
      lift z Q = 0 := by
    let eval : Divisor X →ₗ[ℝ] ℝ := Finsupp.lapply Q
    change eval (∑ j : I, z j • j.val.divisor) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : i.val ≠ Q := fun he => hQ (he ▸ i.property)
    change (z i • i.val.divisor) Q = 0
    simp [Prime.divisor,he]
  have hcD : lift c = D := by
    ext Q
    by_cases hQ : Q ∈ B.support
    · exact hCoeffIn c Q hQ
    · exact (hCoeffOut c Q hQ).trans (hZero Q (Finsupp.notMem_support_iff.mp hQ)).symm
  have hImage : lift c ∈ convexHull ℝ (lift '' P) := by
    rw [← LinearMap.image_convexHull]
    exact ⟨c,hc,rfl⟩
  rw [← hcD]
  refine convexHull_mono ?_ hImage
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨?_,?_,?_⟩
  · apply Directed.dlt_lower hG (realCartierOfFactorial hf _)
    · intro Q
      by_cases hQ : Q ∈ B.support
      · rw [Finsupp.zero_apply,hCoeffIn z Q hQ]
        by_cases he : B Q = 1
        · exact (hz.2.1 ⟨Q,hQ⟩ he).symm ▸ zero_le_one
        · exact (hz.2.2 ⟨Q,hQ⟩ he).1.le
      · rw [hCoeffOut z Q hQ,Finsupp.zero_apply]
    · intro Q
      by_cases hQ : Q ∈ B.support
      · rw [hCoeffIn z Q hQ]
        by_cases he : B Q = 1
        · rw [hz.2.1 ⟨Q,hQ⟩ he,(hOne Q he).2]
        · exact ((hz.2.2 ⟨Q,hQ⟩ he).2.trans (hq ⟨Q,hQ⟩ he).2).le
      · rw [hCoeffOut z Q hQ]
        exact hG.1.1 Q
  · apply rationalCartierOfReal (realCartierOfFactorial hf _)
    intro Q
    obtain ⟨_,_,_,_,hK⟩ := hG.1.2.1.2.1
    obtain ⟨m,hm,_⟩ := hK Q
    rw [Finsupp.add_apply,hm]
    by_cases hQ : Q ∈ B.support
    · obtain ⟨q,hq⟩ := hz.1 ⟨Q,hQ⟩
      exact ⟨(m : ℚ)+q,by rw [hCoeffIn z Q hQ,hq,Rat.cast_add,Rat.cast_intCast]⟩
    · exact ⟨m,by rw [hCoeffOut z Q hQ,add_zero,Rat.cast_intCast]⟩
  · intro Q
    by_cases hQ : Q ∈ B.support
    · rw [hCoeffIn z Q hQ]
      refine ⟨hz.2.1 ⟨Q,hQ⟩,?_⟩
      intro he
      by_contra hne
      have hlt : z ⟨Q,hQ⟩ < G Q := (hz.2.2 ⟨Q,hQ⟩ hne).2.trans (hq ⟨Q,hQ⟩ hne).2
      exact (he ▸ hlt).not_ge (hG.1.2.bound Q)
    · rw [hCoeffOut z Q hQ,Finsupp.notMem_support_iff.mp hQ]

end BCHM.Session4
end
end
