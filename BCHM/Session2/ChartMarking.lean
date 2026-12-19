module

public import BCHM.Session2.ChartSystems
import BCHM.Session2.ResolutionComposite
import BCHM.Session3.GStepsSupport
import BCHM.Session1.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The bad divisor can be taken principal on the affine base. Its pullback
contains every exceptional prime of a modification preserving its complement.
Adding it to the exceptional polarization gives the desired full support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Refinement
open Resolution
variable {k : Type u} [Field k] {X Y Z : Variety k}

theorem shrink (hx : IsNormal X.S) [IsAffine X.S] (U : X.S.Opens)
    (hu : genericPoint X.S ∈ U) :
    ∃ (D : Divisor X) (f : X.F), Principal D f ∧ 0 ≤ D ∧
      ∀ x, x ∉ support D → x ∈ U := by
  obtain ⟨q,hq,hg⟩ := (isAffineOpen_top X.S).exists_basicOpen_le
    (V := U) ⟨_,hu⟩ trivial
  let t := X.S.germToFunctionField ⊤ q
  have h0 : t ≠ 0 := by
    rw [X.S.mem_basicOpen q _ trivial] at hg
    exact (show IsUnit t from hg).ne_zero
  have hq0 : q ≠ 0 := fun h => h0 (by simp [t,h])
  obtain ⟨D,hD,_⟩ := principalExists t h0
  refine ⟨D,t,hD,fun P => ?_,fun x h => hq ?_⟩
  · rw [Finsupp.zero_apply,hD.2]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_section_nonneg
      (⟨P.val,trivial⟩ : (⊤ : X.S.Opens)) hq0)
  let V : X.S.Opens := ⟨_,(Graphs.support_closed D).isOpen_compl⟩
  obtain ⟨u,hu',he⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hx (show x ∈ V from h)
    t h0 (fun P hp => by
      have hz : D P = 0 := by_contra fun hn => hp (Graphs.support_of_coeff hn)
      rw [hD.2] at hz
      exact_mod_cast hz)
  have heq := (FaithfulSMul.algebraMap_injective (X.S.presheaf.stalk x) X.S.functionField)
    ((X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.S.Opens) from trivial) q).trans
      he.symm)
  exact (X.S.mem_basicOpen q x trivial).mpr (heq.symm ▸ hu')

theorem scaleFull {B C : Divisor Y} (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : Cartier C)
    (hs : C.support = B.support) {π : Y.S ⟶ X.S} (ha : AmpleCartier π (-C)) :
    ∃ E : Divisor Y, QCartier E ∧ 0 ≤ E ∧ E ≤ B ∧ E.support = B.support ∧ Ample π (-E) := by
  have aux : ∀ P ∈ B.support, ∃ m : ℕ, ∀ l ≥ m, C P ≤ (l : ℝ) * B P := by
    intro P hp
    have hb : 0 < B P := lt_of_le_of_ne (hB P) (Finsupp.mem_support_iff.mp hp).symm
    obtain ⟨m,hm⟩ := exists_nat_gt (C P / B P)
    exact ⟨m,fun l hl => (div_le_iff₀ hb).mp (hm.le.trans (Nat.cast_le.mpr hl))⟩
  choose! m hm using aux
  let b := B.support.sup m + 1
  have hb : 0 < b := Nat.succ_pos _
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  let E := (b:ℝ)⁻¹ • C
  have heq : b • E = C := by
    unfold E
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hb'.ne',one_smul]
  refine ⟨E,⟨b,hb,by rwa [heq]⟩,smul_nonneg (inv_pos.mpr hb').le hC,fun P => ?_,?_,?_⟩
  · change ((b:ℝ)⁻¹ • C) P ≤ B P
    rw [Finsupp.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hb']
    by_cases hp : P ∈ B.support
    · exact hm P hp b ((Finset.le_sup hp).trans (Nat.le_succ _))
    · rw [Finsupp.notMem_support_iff.mp (show P ∉ C.support by rwa [hs])]
      exact mul_nonneg hb'.le (hB P)
  · rw [← hs]
    ext P
    simp [E,Finsupp.mem_support_iff,hb'.ne']
  · refine ⟨0,fun _ => (b:ℝ)⁻¹,fun _ => -C,fun _ => ⟨inv_pos.mpr hb',ha⟩,?_⟩
    rw [Fin.sum_univ_one,smul_neg]

theorem polarFull (a : Modification Y X) (hy : IsNormal Y.S)
    {B G : Divisor Y} {f : Y.F} (hf : Principal B f) (hb : 0 ≤ B)
    (hc : Cartier G) (hg : 0 ≤ G) (ha : Ample a.f (-G))
    (hs : G.support ⊆ B.support) :
    ∃ E : Divisor Y, QCartier E ∧ 0 ≤ E ∧ E ≤ B ∧ E.support = B.support ∧ Ample a.f (-E) := by
  have hbc : Cartier B := fun _ => ⟨⊤,f,trivial,hf.1,fun P _ => hf.2 P⟩
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  have hG := ample_cartier (-G) (by simpa using cartierInt hc (-1)) ha
  have ham := ample_twist hy a _ B hG hbc (fun _ => ⟨⊤,f,trivial,hf.1,fun P _ => hf.2 P⟩)
  refine scaleFull hb (add_nonneg hg hb) (cartierAdd hc hbc) ?_ (π := a.f)
    (by simpa only [neg_add,sub_eq_add_neg] using ham)
  ext P
  simp only [Finsupp.mem_support_iff,Finsupp.add_apply]
  constructor
  · intro h hz
    have hG0 : G P = 0 := by
      by_contra hn
      exact Finsupp.mem_support_iff.mp (hs (Finsupp.mem_support_iff.mpr hn)) hz
    exact h (by rw [hz,hG0,add_zero])
  · intro h
    exact (add_pos_of_nonneg_of_pos (hg P) (lt_of_le_of_ne (hb P) h.symm)).ne'

end BCHM.Comparison.Refinement
end
