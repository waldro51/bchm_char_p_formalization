module

public import BCHM.Session3.GStepsGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two directions of passage between a finite system and its members.
A single klt average verifies the strict order test. An lc average controls
all simultaneous strict decreases of its positive coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ}
    {K B : Divisor X} {M : Fin n → Mark X} {A : Fin n → Fin r → Divisor X}
    {w : Fin n → ℝ}

/-- A least order exists because, after subtracting the fixed part,
the possible orders are integers bounded below. -/
theorem order_exists (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (E : Prime Y) (M : Mark X) :
    ∃ d, MarkOrder a E M d := by
  obtain ⟨b,hb⟩ := (pullbackCoeffUnique hx hy a E M.G (qCartierReal M.rational)).exists
  let S (z : ℤ) := ∃ f ∈ M.V, f ≠ 0 ∧ z = ord E (a.pull f)
  have hlow : ∀ z, S z → ⌈-b⌉ ≤ z := by
    rintro _ ⟨f,hf,hf0,rfl⟩
    obtain ⟨F,hF,-⟩ := principalExists f hf0
    have hc : Cartier F := fun _ => ⟨⊤,f,trivial,hf0,fun P _ => hF.2 P⟩
    apply Int.ceil_le.mpr
    refine neg_le_iff_add_nonneg'.mpr (coeffNonneg hx hy
      (realAdd (qCartierReal M.rational) (realCartier hc)) ?_ (coeffAdd hb (coeffPrincipal hF)))
    intro P
    rw [Finsupp.add_apply,hF.2]
    exact M.effective f hf hf0 P
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot M.ne
  obtain ⟨z,⟨g,hg,hg0,rfl⟩,hmin⟩ :=
    Int.exists_least_of_bdd (P := S) ⟨_,hlow⟩ ⟨_,f,hf,hf0,rfl⟩
  refine ⟨_,b,hb,⟨g,hg,hg0,rfl⟩,?_⟩
  rintro _ ⟨u,hu,hu0,rfl⟩
  exact add_le_add_right (Int.cast_le.mpr (hmin _ ⟨u,hu,hu0,rfl⟩)) _

theorem average_test [IsAlgClosed k] (h : RationalPair K B) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i)
    (hA : ∀ i j, ∃ f ∈ (M i).V, Principal (A i j - (M i).G) f)
    (hk : KltPair K (B + ∑ i, (w i/r) • ∑ j, A i j)) :
    TestSystems K B M w true := by
  intro Y hy a E
  choose v hv using fun i => order_exists h.1.1.1 hy a E (M i)
  have hcoeff (i : Fin n) (j : Fin r) :
      ∃ z, PullbackCoeff a (A i j) E z ∧ v i ≤ z := by
    obtain ⟨b,hb,hl⟩ := hv i
    obtain ⟨f,hf,hf'⟩ := hA i j
    have he := coeffAdd hb (coeffPrincipal hf')
    rw [add_sub_cancel] at he
    exact ⟨_,he,hl.2 ⟨f,hf,hf'.1,rfl⟩⟩
  choose z hz hle using hcoeff
  obtain ⟨d,_,hd⟩ := discPositive h.1 hy a E
  obtain ⟨d',hd',he⟩ := discPositive hk hy a E
  rw [discUnique hk.1 hy he (discSub hd
    (coeffSum Finset.univ fun i => coeffSmul (coeffSum Finset.univ (hz i)) (w i/r)))] at hd'
  refine ⟨d,v,hd,hv,lt_of_le_of_lt ?_ (sub_pos.mp hd')⟩
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ = (w i/r) * ∑ _ : Fin r, v i := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hle i j)
      (div_nonneg (hw i) hr'.le)

theorem dilute [IsAlgClosed k] (h : RationalPair K B) {F : Fin n → Divisor X}
    (he : ∀ i, 0 ≤ F i) (hr : ∀ i, RCartier (F i))
    (hlc : LC K (B + ∑ i, w i • F i)) {w' : Fin n → ℝ}
    (hne : ∀ i, 0 ≤ w' i) (hle : ∀ i, w' i ≤ w i)
    (hlt : ∀ i, 0 < w' i → w' i < w i) :
    KltPair K (B + ∑ i, w' i • F i) := by
  refine ⟨⟨h.1.1.1,h.1.1.2.1,?_⟩,add_nonneg h.1.2.1
    (Finset.sum_nonneg fun i _ => smul_nonneg (hne i) (he i)),?_⟩
  · rw [← add_assoc]
    exact realAdd h.1.1.2.2 (realSum _ _ fun i => realSmul (hr i) _)
  intro Y hy a
  obtain ⟨L,hL,hp,hdisc⟩ := h.1.2.2 Y hy a
  refine ⟨L,hL,hp,fun E => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hdisc E
  choose x hx using fun i => (pullbackCoeffUnique h.1.1.1 hy a E _ (hr i)).exists
  have hpos (i) : 0 ≤ x i := coeffNonneg h.1.1.1 hy (hr i) (he i) (hx i)
  have hδ : LogDiscrepancy a K B E (1+L E-b) :=
    ⟨L,hL,hp,by simpa using hb⟩
  obtain ⟨d,hd,hd'⟩ := hlc.2.2 Y hy a E
  rw [discUnique hlc.2.1 hy hd (discSub hδ
    (coeffSum Finset.univ fun i => coeffSmul (hx i) (w i)))] at hd'
  rw [← add_assoc]
  refine ⟨_,coeffAdd hb (coeffSum Finset.univ fun i => coeffSmul (hx i) (w' i)),?_⟩
  by_cases h0 : ∀ i, w' i * x i = 0
  · simpa only [h0,Finset.sum_const_zero,add_zero] using hb'
  push Not at h0
  obtain ⟨i,hi⟩ := h0
  have hp' : 0 < w' i ∧ 0 < x i := ⟨(hne i).lt_of_ne (mul_ne_zero_iff.mp hi).1.symm,
    (hpos i).lt_of_ne (mul_ne_zero_iff.mp hi).2.symm⟩
  have hs : ∑ j, w' j * x j < ∑ j, w j * x j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hle j) (hpos j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (hlt i hp'.1) hp'.2⟩
  linarith only [hs,hd']

end BCHM.Graphs.SystemGap
end
