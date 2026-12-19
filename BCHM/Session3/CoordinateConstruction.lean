module

public import BCHM.Session3.CoordinateGraph
import BCHM.Session3.GMainGraph
import BCHM.Session3.GStepsPolarization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Normalize the blowup of a common denominator ideal on the old
affine target. The graph includes one coordinate of order −1, so the
first chart misses the strict transform of the original pole divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

private theorem coordinate_members [IsAffine W.S] {ι : Type u} [Finite ι]
    (f : ι → W.F) (h : ∀ i, f i ≠ 0) :
    ∃ (A : Divisor W) (M : ι → Divisor W), Cartier A ∧ ∀ i, Member A (f i) (M i) := by
  have := functionField_isFractionRing_of_isAffineOpen W.S ⊤ (isAffineOpen_top W.S)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(W.S, ⊤)) f
  let q := algebraMap Γ(W.S, ⊤) W.F d.val
  have hq : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero d.property)
  obtain ⟨A,hA,_⟩ := principalExists q hq
  have hc : Cartier A := fun _ => ⟨⊤,q,trivial,hq,fun P _ => hA.2 P⟩
  have he (i) : ∃ M, Member A (f i) M := by
    obtain ⟨M,hM,_⟩ := principalExists _ (mul_ne_zero hq (h i))
    obtain ⟨r,hr⟩ := hd i
    rw [Algebra.smul_def] at hr
    have eq : W.S.germToFunctionField ⊤ r = q * f i := hr
    have hr0 : r ≠ 0 := fun g => (mul_ne_zero hq (h i)) (by rw [← eq,g,map_zero])
    refine ⟨M,⟨h i,fun P => ?_⟩,fun P => ?_⟩
    · rw [Finsupp.sub_apply,hM.2,hA.2,ord,ord,ord,Scheme.ord_mul hq (h i),
        Int.cast_add,add_sub_cancel_left]
    · rw [Finsupp.zero_apply,hM.2,← eq]
      apply Int.cast_nonneg
      exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ hr0
  choose M hM using he
  exact ⟨A,M,hc,hM⟩

private theorem coordinate_model (hw : IsNormal W.S) [IsAffine W.S]
    {ι : Type u} [Finite ι] (f : ι → W.F) (h : ∀ i, f i ≠ 0)
    (o : ι) (ho : f o = 1) :
    ∃ (Z : Variety k) (b : Modification Z W) (H : Divisor Z),
      IsNormal Z.S ∧ AmpleCartier b.f H ∧
      (∀ z : Z.S, ∃ i, GeneratesAt H 1 (b.pull (f i)) z) ∧
      (∀ i, IsSection H ⊤ 1 (b.pull (f i))) ∧
      ∀ (i : ι) (P : Prime Z), -(ord P (b.pull (f i)) : ℝ) ≤ H P := by
  have : Nonempty ι := ⟨o⟩
  obtain ⟨A,D,hA,hD⟩ := coordinate_members f h
  obtain ⟨Z,b,B,M,hZ,_,_,hm,hcov⟩ := normalized_members hw hD (m := 1) one_pos (by simpa using hA)
  have eq (i : ι) (P : Prime Z) :
      M i P = M o P + (ord P (b.pull (f i)) : ℝ) := by
    have hpr : Principal (D i - D o) (f i) := by
      refine ⟨h i,fun Q => ?_⟩
      have hi := (hD i).1.2 Q
      have hh := (hD o).1.2 Q
      simp [ho,ord,Scheme.ord_one] at hh
      simp only [Finsupp.sub_apply] at hi hh ⊢
      linarith
    have he : EquationOn (D i-D o) ⊤ (f i) := ⟨h i,fun Q _ => hpr.2 Q⟩
    have hv := ((hm i).2.2 P).add_smul ((hm o).2.2 P) (-1)
    rw [neg_one_smul,← sub_eq_add_neg] at hv
    have hg := hv.unique (he.pullCoeff b P trivial) hw
    simp only [Finsupp.add_apply] at hg
    linarith
  have hz (i) : b.pull (f i) ≠ 0 := (map_ne_zero_iff _ b.pull.injective).mpr (h i)
  have hp (i : ι) (P : Prime Z) : -(ord P (b.pull (f i)) : ℝ) ≤ M o P := by
    have hh : 0 ≤ M i P := (hm i).1 P
    rw [eq] at hh
    linarith
  refine ⟨Z,b,M o,hZ,(hm o).2.1,fun z => ?_,fun i => ?_,hp⟩
  · obtain ⟨i,hi⟩ := hcov z
    refine ⟨i,hz i,⟨(support (M i))ᶜ,(Session3.supportClosed _).isOpen_compl⟩,hi,fun P hP => ?_⟩
    have h0 : M i P = 0 := by
      by_contra hn
      exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)
    rw [eq] at h0
    rw [Nat.cast_one,one_mul,add_comm]
    exact h0
  · apply (unroundedSectionTest _ _ _ _ (hz i)).mpr
    intro P _
    rw [Nat.cast_one,one_mul]
    linarith only [hp i P]

theorem coordinate_graph (hw : IsAffine W.S) (a : Modification X W)
    (hc : Contraction a.f) (D : Prime W) (F : Finset X.F)
    (hf : (F : Set X.F) ⊆ Complement a D) : Nonempty (CoordinateGraph a D F) := by
  have hW := hc.2.1
  have := primeStalkDVR hW D
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk D.val)
  let r : W.F := (algebraMap (W.S.presheaf.stalk D.val) W.S.functionField t)⁻¹
  have hr : ord D r = -1 := by
    unfold r
    rw [ord,Scheme.ord_inv,Scheme.ord_algebraMap_irreducible ht]
  have hr0 : r ≠ 0 := fun h => by simp [h,ord,Scheme.ord_zero] at hr
  obtain ⟨s,hs0,hs,hclear⟩ := clearOtherPoles hW hw D r
  let g := a.pull (s*r)
  have hg : g ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr (mul_ne_zero hs0 hr0)
  have hgc : g ∈ Complement a D := by
    refine .inr fun P hP => ?_
    rw [show a.pull.symm g = s*r from a.pull.symm_apply_apply _]
    exact hclear P hP
  let G := insert (1 : X.F) (insert g F)
  have hf1 : (1 : X.F) ∈ G := Finset.mem_insert_self _ _
  have hg1 : g ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfg : F ⊆ G := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hgc' : (G : Set X.F) ⊆ Complement a D := by
    intro f h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact .inr fun P _ => by simp [ord,Scheme.ord_one]
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hgc
    exact hf h
  let J := G.erase 0
  let f (i : J) := a.pull.symm i.val
  let o : J := ⟨1,Finset.mem_erase.mpr ⟨one_ne_zero,hf1⟩⟩
  let j : J := ⟨g,Finset.mem_erase.mpr ⟨hg,hg1⟩⟩
  have h0 (i : J) : f i ≠ 0 :=
    (map_ne_zero_iff _ a.pull.symm.injective).mpr (Finset.mem_erase.mp i.property).1
  obtain ⟨Z,b,H,hZ,hH,hcov,hsec,hlo⟩ := coordinate_model hW f h0 o (map_one _)
  refine ⟨⟨Z,b,hZ,H,hH,G,hfg,hf1,hgc',fun z => ?_,fun t ht => ?_,fun P hp => ?_⟩⟩
  · obtain ⟨i,hi⟩ := hcov z
    exact ⟨i.val,(Finset.mem_erase.mp i.property).2,hi⟩
  · by_cases h : t = 0
    · exact .inl (by simp [h])
    exact hsec ⟨t,Finset.mem_erase.mpr ⟨h,ht⟩⟩
  · apply lt_of_lt_of_le _ (hlo j P)
    rw [b.ord_pull hW hZ P D hp,show f j = s*r from a.pull.symm_apply_apply _,
      ord,Scheme.ord_mul hs0 hr0]
    unfold ord at hr hs
    rw [hs,hr]
    norm_num

end BCHM.Graphs
end
