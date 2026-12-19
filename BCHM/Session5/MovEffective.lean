module

public import BCHM.Session5.MovNef
import BCHM.Session2.Sections
import BCHM.Session3.Rational

/-! Testing the sign of the degree of a real Cartier divisor away from its support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X : Variety k}

/-- Rational functionals preserving finitely many signs reduce the
intersection with an effective real Cartier divisor to the integral case. -/
theorem degreeOffOpen [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hd : RCartier D) (he : 0 ≤ D) (O : X.S.Opens)
    (ho : C.f (genericPoint C.T.S) ∈ O) (hz : ∀ P : Prime X, P.val ∈ O → D P = 0) :
    0 ≤ degree C D := by
  by_contra! hn
  obtain ⟨r,c,A,ha,e⟩ := hd
  let S := insert (-degree C D) (D.support.image D)
  have hs : ∀ x ∈ S, 0 < x := by
    intro x h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact neg_pos.mpr hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
    exact lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
  obtain ⟨φ,n,hφ,hc⟩ := integerFunctional c S hs
  let B := ∑ i, n i • A i
  have hb : Cartier B := Comparison.cartierSum _ _ fun i => Comparison.cartierInt (ha i) _
  have applyφ (w : Fin r → ℝ) (hw : ∀ i, ∃ z : ℤ, w i = z) :
      (φ (∑ i, c i * w i) : ℝ) = ∑ i, (n i : ℝ) * w i := by
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨z,hz⟩ := hw i
    rw [hz, mul_comm, ← zsmul_eq_mul, map_zsmul, hc, zsmul_eq_mul]
    simp [mul_comm]
  have coeff (P : Prime X) : B P = (φ (D P) : ℝ) := by
    simp only [B, e, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul]
    exact (applyφ (fun i => A i P) fun i => Comparison.integralOfCartier (ha i) P).symm
  have hsec : IsSection B ⊤ 1 1 := by
    refine (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => ?_
    have hn' : 0 ≤ φ (D P) := by
      by_cases hp : D P = 0
      · simp [hp]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D
        (Finsupp.mem_support_iff.mpr hp)))).le
    simp only [ord, Scheme.ord_one, Pi.zero_apply, Int.cast_zero, Nat.cast_one, one_mul, zero_add, coeff]
    exact_mod_cast hn'
  have hg : GeneratesAt B 1 1 (C.f (genericPoint C.T.S)) :=
    ⟨one_ne_zero, O, ho, fun P hp => by simp [coeff, hz P hp, ord]⟩
  have hpos := sectionDegree hx C hb hsec hg
  have hdeg : degree C B = (φ (degree C D) : ℝ) := by
    have hd (a : Fin r → ℝ) : degree C (∑ i, a i • A i) = ∑ i, a i * degree C (A i) := by
      rw [degree_sum hx C _ _ (fun i => realSmul (realCartier (ha i)) _)]
      exact Finset.sum_congr rfl fun i _ => degree_smul hx C (realCartier (ha i)) _
    simp only [B, e, ← Int.cast_smul_eq_zsmul ℝ, hd]
    exact (applyφ (fun i => degree C (A i)) fun i => integralDegree hx C _ (ha i)).symm
  have hneg := hφ _ (Finset.mem_insert_self (-degree C D) (D.support.image D))
  rw [map_neg, neg_pos] at hneg
  rw [hdeg] at hpos
  exact hneg.not_ge (by exact_mod_cast hpos)

theorem degreeComparisonOpen [IsAlgClosed k] (hx : IsNormal X.S)
    {D E : Divisor X} (hd : RCartier D) (he : RCartier E) (hle : D ≤ E) :
    ∃ O : X.S.Opens, (O : Set X.S).Nonempty ∧ ∀ C : Curve X,
      C.f (genericPoint C.T.S) ∈ O → degree C D ≤ degree C E := by
  let F := E-D
  have hc : IsClosed (support F) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨(support F)ᶜ, hc.isOpen_compl⟩
  refine ⟨O, ⟨genericPoint X.S, ?_⟩, fun C ho => ?_⟩
  · intro h
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp h
    have eq := ((specializes_iff_mem_closure.mpr hp).antisymm (genericPoint_specializes _)).eq
    have hmax : IsMax P.val := by
      rw [eq]
      exact fun x _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
    exact zero_ne_one ((Order.coheight_eq_zero.mpr hmax).symm.trans P.property)
  · have h := degreeOffOpen hx C (realSub he hd) (sub_nonneg.mpr hle) O ho (fun P hp => by
      by_contra hn
      exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
        subset_closure (Set.mem_singleton _)⟩))
    have e : degree C (E-D) = degree C E - degree C D := by
      simpa [sub_eq_add_neg] using linearDegree hx C E D (-1) he hd
    exact sub_nonneg.mp (e ▸ h)

end BCHM.NV
