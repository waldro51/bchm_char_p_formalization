module

public import BCHM.Session5.DesBaseIdeal
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Ratios regular in a local ring compare the orders of all sections
along all primes through its point. This produces the free Cartier part. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}

lemma regularRatioOrder (y : Y.S) {s t : Y.F} (hs : s ≠ 0) (ht : t ≠ 0)
    (v : Y.S.presheaf.stalk y) (hv : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField v = t / s)
    (P : Prime Y) (hp : P.val ⤳ y) : ord P s ≤ ord P t := by
  let w := Y.S.presheaf.stalkSpecializes hp v
  have hw : algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField w = t / s :=
    (congrArg (fun g => (g : Y.S.presheaf.stalk y ⟶ Y.S.functionField) v)
      (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)).trans hv
  have hw0 : w ≠ 0 := fun he => div_ne_zero ht hs (hw.symm.trans (by rw [he, map_zero]))
  have h := Scheme.ord_algebraMap_nonneg hw0
  rwa [hw, Scheme.ord_div _ ht hs, sub_nonneg] at h

lemma generatesOfLocalOrders {Q : Divisor Y} {m : ℕ} {s : Y.F} {y : Y.S}
    (hs : s ≠ 0) (h : ∀ P : Prime Y, P.val ⤳ y → (ord P s : ℝ) + m * Q P = 0) :
    GeneratesAt Q m s y := by
  let Z := {P : Prime Y | (ord P s : ℝ) + m * Q P ≠ 0}
  have hf : Z.Finite := ((finiteOrderSupport s).union Q.support.finite_toSet).subset (by
    intro P hP
    by_contra hn
    have h0 : ord P s = 0 := by_contra fun e => hn (Or.inl e)
    have h1 := Finsupp.notMem_support_iff.mp (show P ∉ Q.support from fun e => hn (Or.inr e))
    exact hP (by simp [h0,h1]))
  let V : Y.S.Opens := ⟨(⋃ P ∈ Z, P.locus)ᶜ,
    (hf.isClosed_biUnion fun P _ => isClosed_closure).isOpen_compl⟩
  refine ⟨hs, V, ?_, ?_⟩
  · intro hmem
    obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp hmem
    exact hP (h P (specializes_iff_mem_closure.mpr h'))
  · exact fun P hP => by_contra fun hn => hP
      (Set.mem_iUnion₂.mpr ⟨P,hn,subset_closure (Set.mem_singleton _)⟩)

private lemma sectionNonnegative (hx : IsNormal X.S) (a : Modification Y X)
    {D : Divisor X} {T : Divisor Y} (h : PullsTo a D T) {m : ℕ}
    (s : SystemSection D m) (P : Prime Y) :
    0 ≤ (ord P (a.pull s.val) : ℝ) + m * T P := by
  obtain ⟨J, hj, _⟩ := principalExists s.val s.property.1
  have hJ : PullbackCoeff a J P (ord P (a.pull s.val)) :=
    EquationOn.pullCoeff (V := ⊤) ⟨hj.1,fun E _ => hj.2 E⟩ a P trivial
  apply (hJ.add_smul (h P) m).nonneg hx
  intro Q
  rw [Finsupp.zero_apply, Finsupp.add_apply, hj.2, Finsupp.smul_apply, smul_eq_mul]
  exact (unroundedSectionTest _ _ _ _ s.property.1).mp s.property.2 Q trivial

lemma buildParts (hx : IsNormal X.S) (D : Divisor X) (m : ℕ)
    (hm : 0 < m) (hd : Cartier (m • D)) (hs : ∃ s, s ≠ 0 ∧ IsSection D ⊤ m s) :
    ∃ R : Parts D, R.m = m := by
  obtain ⟨v,hv⟩ := hs
  let s₀ : SystemSection D m := ⟨v,hv⟩
  obtain ⟨Y,a,hy,h⟩ := dominatingSection hx D m hd ⟨s₀⟩
  choose s hs using h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : RCartier D := by
    have h : RCartier ((m : ℝ)⁻¹ • (m • D)) := Session1.realSmul (Session1.realCartier hd) _
    rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm'.ne'] at h
  obtain ⟨T,ht,_,_⟩ := pullbackExists hx hy a _ hr
  have h0 (z : SystemSection D m) : a.pull z.val ≠ 0 := (map_ne_zero a.pull).mpr z.property.1
  have hle (y : Y.S) (P : Prime Y) (hp : P.val ⤳ y) (z : SystemSection D m) :
      ord P (a.pull (s y).val) ≤ ord P (a.pull z.val) := by
    obtain ⟨t, ht⟩ := hs y z
    exact regularRatioOrder y (h0 _) (h0 _) t ht P hp
  let q := fun P : Prime Y => - (ord P (a.pull (s P.val).val) : ℝ) / m
  have hq (P : Prime Y) : (m : ℝ) * q P = - (ord P (a.pull (s P.val).val) : ℝ) :=
    mul_div_cancel₀ _ hm'.ne'
  have hfin : (Function.support q).Finite := by
    refine ((finiteOrderSupport (a.pull s₀.val)).union T.support.finite_toSet).subset ?_
    intro P hp
    by_contra hn
    have h₁ : ord P (a.pull s₀.val) = 0 := by_contra fun e => hn (Or.inl e)
    have h₂ := Finsupp.notMem_support_iff.mp (show P ∉ T.support from fun e => hn (Or.inr e))
    have h₃ : (ord P (a.pull (s P.val).val) : ℝ) ≤ 0 :=
      by exact_mod_cast ((hle P.val P (specializes_refl _) s₀).trans_eq h₁)
    have h₄ := sectionNonnegative hx a ht (s P.val) P
    rw [h₂, mul_zero, add_zero] at h₄
    exact hp (by simp only [q, le_antisymm h₃ h₄, neg_zero, zero_div])
  let Q := Finsupp.ofSupportFinite q hfin
  have heq (P : Prime Y) : (m : ℝ) * Q P = - (ord P (a.pull (s P.val).val) : ℝ) := hq P
  have hgen (y : Y.S) : GeneratesAt Q m (a.pull (s y).val) y := by
    apply generatesOfLocalOrders (h0 _)
    intro P hp
    have he := le_antisymm (hle y P hp (s P.val)) (hle P.val P (specializes_refl _) (s y))
    rw [heq, he, add_neg_cancel]
  have hc : Cartier (m • Q) := by
    intro y
    obtain ⟨hz,U,hu,hU⟩ := hgen y
    refine ⟨U, (a.pull (s y).val)⁻¹, hu, inv_ne_zero hz, fun P hp => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_inv, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hU P hp)
  have he : Q ≤ T := by
    intro P
    apply le_of_mul_le_mul_left _ hm'
    rw [heq]
    exact neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact sectionNonnegative hx a ht (s P.val) P)
  refine ⟨⟨Y, hy, a, Q, T-Q, m, hm, hd, hc, ?_, sub_nonneg.mpr he,
    fun y => ⟨_, (s y).property.2, hgen y⟩, ?_⟩, rfl⟩
  · rwa [add_sub_cancel]
  intro w hw
  by_cases hz : w = 0
  · exact Or.inl (by rw [hz, map_zero])
  apply (unroundedSectionTest _ _ _ _ ((map_ne_zero a.pull).mpr hz)).mpr
  intro P _
  rw [heq, ← sub_eq_add_neg, sub_nonneg, Int.cast_le]
  exact hle P.val P (specializes_refl _) ⟨w,hz,hw⟩

end BCHM.NV
end
end
