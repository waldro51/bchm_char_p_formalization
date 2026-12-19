module

public import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsOrders
import BCHM.Session5.DimCurve
import BCHM.Numerical
import BCHM.Session1.PrincipalDegree
import BCHM.Session4.FibreDimensions
import BCHM.Session1.SystemsMissing
import BCHM.Session1.SystemsCurve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The rank one bounds on curves use ordinary degree and hold independently
of the discrepancy margin and the coefficient set. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.RankCurve
open Session1
variable {k : Type u} [Field k] {X Z : Variety k} {π : X.S ⟶ Z.S}
  {K B D : Divisor X} {I : Set ℚ}

open Foundations

private theorem totalZero [IsAlgClosed k] (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = 1) (hx : IsNormal X.S)
    (hz : IsIso Z.toSpec) (h : NumEq π D 0) : total X D = 0 := by
  let C := Dimension.CurveTheory.asCurve hp hd hx
  have hv : C.Vertical π := fun _ _ => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  have hc : RCartier D := by simpa using h.1
  have he : C.cls D = total X D := Dimension.CurveTheory.clsTotal hp hd hx D hc
  rw [← he,Curve.cls,ite_eq_left hc]
  simpa using h.2 C hv

private theorem absoluteProjective (h : RankOneCompletion π K B I) :
    IsHProjective X.toSpec := by
  have := h.1
  have : IsProper π := isProper_of_isProjectiveMorphism _ h.2.1.1.1
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨X.quasiProjective,by rw [← h.2.1.1.2]; infer_instance⟩


private theorem totalTwist [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (h : RankOneCompletion π K B I) {D G : Divisor X} (hr : QRel π D G) :
    total X D = total X G := by
  obtain ⟨m,hm,hb⟩ := hr
  have hlin : RelLinEq π (D-G) 0 := by
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (D-G),fun _ => hb,?_⟩
    rw [sub_zero,Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]
  have hx := h.2.2.2.2.2.1.1.1
  have h0 := totalZero (absoluteProjective h) hd hx h.1
    (numericalOfLinear π h.2.1.1 hx _ _ hlin)
  rwa [map_sub,sub_eq_zero] at h0

private theorem antiDegree [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (h : RankOneCompletion π K B I) : total X (-K) ≤ 2 := by
  have he := totalTwist hd h h.2.2.2.2.2.2.2
  rw [map_zero,map_add] at he
  rw [map_neg,show -total X K = total X B by linarith]
  by_cases hB : B = 0
  · rw [hB,map_zero]; norm_num
  obtain ⟨P,hP⟩ := Finsupp.support_nonempty_iff.mpr hB
  obtain ⟨hz,hπ,_,_,_,hk,hi,hr⟩ := h
  have : Subsingleton Z.S := ⟨fun x y => Z.toSpec.homeomorph.injective (Subsingleton.elim _ _)⟩
  have hdZ : topologicalKrullDim Z.S = 0 := by
    refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
    obtain ⟨e,he⟩ := Session4.dimensionNatural Z
    rw [he]
    exact Nat.cast_nonneg _
  have hrat : RationalDiv B := by
    intro Q
    by_cases hq : B Q = 0
    · exact ⟨0,by simp [hq]⟩
    obtain ⟨q,_,he⟩ := hi Q hq
    exact ⟨_,he⟩
  obtain ⟨w,hw,he⟩ := genericCurveWeights π hπ (by rw [hd,hdZ,zero_add]) K B
    ⟨hrat,kltSubLC hk,hr⟩ P (Subsingleton.elim _ _)
    (lt_of_le_of_ne (hk.2.1 _) (Ne.symm (Finsupp.mem_support_iff.mp hP)))
  rw [total_eq,Finsupp.sum,← he]
  exact Finset.sum_le_sum fun Q hQ => le_mul_of_one_le_left (hk.2.1 Q)
    (by exact_mod_cast Nat.succ_le_of_lt ((hw Q hQ).mpr (Subsingleton.elim _ _)))

theorem index [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (h : RankOneCompletion π K B I) {w : Divisor X →ₗ[ℝ] ℝ}
    (hw : PrimitiveDegree π w) : w (-K) ≤ 2 := by
  obtain ⟨D,hD,hD'⟩ := hw.2.1
  have he := totalZero (absoluteProjective h) hd h.2.2.2.2.2.1.1.1 h.1
    ((hw.2.2.1 (-K - w (-K) • D)).mp (by simp [hD']))
  rw [map_sub,map_smul,smul_eq_mul] at he
  have hub := antiDegree hd h
  have hlow : 0 ≤ total X (-K) := by
    have e := totalTwist hd h h.2.2.2.2.2.2.2
    rw [map_add,map_zero] at e
    rw [map_neg, show -total X K = total X B by linarith,total_eq,Finsupp.sum]
    exact Finset.sum_nonneg (fun i _ => h.2.2.2.2.2.1.2.1 i)
  have hn : total X D ≠ 0 := by
    obtain ⟨P,_⟩ := Finsupp.support_nonempty_iff.mpr (show D ≠ 0 from
      fun e => by simp [e] at hD')
    have hz := totalZero (absoluteProjective h) hd h.2.2.2.2.2.1.1.1 h.1
      ((hw.2.2.1 (P.divisor - w P.divisor • D)).mp (by simp [hD']))
    intro hh
    rw [map_sub,map_smul,hh,smul_zero,sub_zero,total_eq] at hz
    simp [Prime.divisor] at hz
  choose z hz using hD
  have hi : total X D = ((∑ Q ∈ D.support, z Q : ℤ) : ℝ) := by
    simp [total_eq,Finsupp.sum,hz]
  have hp := hw.2.2.2 _ h.2.2.2.2.1
  have ht : 0 < total X D := lt_of_le_of_ne
    ((nonneg_of_mul_nonneg_right (show 0 ≤ w (-K) * total X D by linarith) hp)) (Ne.symm hn)
  have hone : 1 ≤ total X D := by
    rw [hi] at ht ⊢
    exact_mod_cast (Int.add_one_le_of_lt (Int.cast_pos.mp ht))
  exact (le_mul_of_one_le_right hp.le hone).trans (by linarith)


private theorem centre [IsAlgClosed k] {T : Variety k} (hd : topologicalKrullDim X.S = 1)
    (ht : IsNormal T.S) (a : Modification T X) (E : Prime T) :
    Order.coheight (a.f E.val) = 1 := by
  have hne := notGeneric a ht E
  have hlt : a.f E.val < genericPoint X.S :=
    ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h => hne
      ((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes _)).eq⟩
  have hle : (Order.coheight (a.f E.val) : WithBot ℕ∞) ≤ 1 := by
    rw [← hd,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))

theorem alpha [IsAlgClosed k] (hd : topologicalKrullDim X.S = 1)
    (h : RankOneCompletion π K B I) (hn : 0 ≤ D) (hr : QRel π D (-K)) :
    LC K ((1/2 : ℝ) • D) := by
  have hk := h.2.2.2.2.2.1
  have hx := hk.1.1
  have hq := h.2.2.2.1
  have he := (totalTwist hd h hr).le.trans (antiDegree hd h)
  let A := (1/2 : ℝ) • D
  have hbound (P : Prime X) : A P ≤ 1 := by
    have hle : D P ≤ 2 := by
      by_cases hP : P ∈ D.support
      · refine le_trans ?_ he
        rw [total_eq,Finsupp.sum]
        exact Finset.single_le_sum (fun i _ => hn i) hP
      rw [Finsupp.notMem_support_iff.mp hP]
      norm_num
    change (1/2 : ℝ) * D P ≤ 1
    linarith
  have hc := realCartierOfFactorial hq (K+A)
  refine ⟨smul_nonneg (by norm_num) hn,⟨hx,hk.1.2.1,hc⟩,?_⟩
  intro T ht a E
  let P : Prime X := ⟨_,centre hd ht a E⟩
  obtain ⟨L,hL,hl,_⟩ := hk.2.2 T ht a
  obtain ⟨s,hs,_⟩ := pullbackCoeffUnique hx ht a E (K+A) hc
  have e := coeffSource hx ht hc hs P rfl
  rw [Finsupp.add_apply,← hl P E rfl] at e
  refine ⟨1 + L E - s,⟨L,hL,hl,by simpa only [sub_sub_cancel] using hs⟩,?_⟩
  linarith [hbound P]

end BCHM.Bounded.RankCurve
end
