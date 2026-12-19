module

public import BCHM.Session2.Shifts
import BCHM.Divisors
import BCHM.Numerical
import BCHM.Session1.CurveBounds
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Testing a collection of local lifts on a parametrized curve. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {D : Divisor X}

theorem zeroOnGeneric (hx : IsNormal X.S) (ι : Y.S ⟶ X.S) (f t : X.F)
    (hf : Local D (ι (genericPoint Y.S)) f) (hv : Vanishes D (ι (genericPoint Y.S)) f)
    (ht : LocalEquation D (ι (genericPoint Y.S)) t) : RestrictsFunction ι (f*t) 0 := by
  obtain ⟨u, hu⟩ := regFromEquation hx hf t ht
  refine ⟨u, hu, ?_⟩
  let φ := (ι.stalkMap (genericPoint Y.S)).hom
  apply not_ne_iff.mp
  intro hne
  have hv' := (isUnit_map_iff φ u).mp (isUnit_iff_ne_zero.mpr hne)
  obtain ⟨U, hU, ht0, he⟩ := ht
  rcases hv with h | ⟨P, hp, hh⟩
  · exact (hv'.map (algebraMap _ X.S.functionField)).ne_zero (hu.trans (by simp [h]))
  have hunit := hv'.map (X.S.presheaf.stalkSpecializes hp).hom
  have hη : genericPoint X.S ⤳ P.val := genericPoint_specializes _
  have heq : algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes hp u) = f*t :=
    (congrArg (fun g => (g : X.S.presheaf.stalk _ ⟶ X.S.functionField) u)
      (X.S.presheaf.stalkSpecializes_comp hη hp)).trans hu
  have hf0 : f ≠ 0 := by
    intro h
    exact (hv'.map (algebraMap _ X.S.functionField)).ne_zero (hu.trans (by simp [h]))
  rw [he P (hp.mem_open U.isOpen hU), ord, ord, ← Int.cast_add, ← Scheme.ord_mul hf0 ht0,
    ← heq, Scheme.ord_algebraMap_eq_zero_of_isUnit hunit] at hh
  simpa using hh

theorem degreeOnClosed [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    (M : Divisor X) (Z : Set X.S) (h : GeneratedOn M Z) (hz : ∀ x, C.f x ∈ Z) :
    0 ≤ degree C M := by
  obtain ⟨m, I, V, n, s, hm, hc, hv, hs, hg, he⟩ := h
  let η := genericPoint C.T.S
  obtain ⟨i, hi⟩ := hv (C.f η) (hz η)
  obtain ⟨j, hj, B, hB, h⟩ := hg i (C.f η) (hz η) hi
  obtain ⟨G, hG⟩ := restrictCartier_exists hx C.f hc
  have hr : RCartier M := by
    have h' := realSmul (realCartier hc) (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h'
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < m)
  rw [← degree_smul hx C hr, Nat.cast_smul_eq_nsmul, degree_cartier hx C hG]
  obtain ⟨_, _, t, r, ht, hr0, hP⟩ := hG
  have hti : LocalEquation (m • M) (C.f η) (s i j)⁻¹ := by
    refine ⟨B, hB, inv_ne_zero hj, fun P hp => ?_⟩
    have hq := h P hp
    rw [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_inv, Int.cast_neg]
    unfold ord at hq
    linarith
  obtain ⟨w, hw, hw0⟩ := restrict_ratio (f := C.f) hx ht hti
  rw [div_inv_eq_mul, mul_comm] at hw
  obtain ⟨L, hL, _⟩ := principalExists (w/r) (div_ne_zero hw0 hr0)
  have hpos : 0 ≤ L + G := by
    intro P
    obtain ⟨a, b, ha, hb, hb0, hG⟩ := hP P
    obtain ⟨l, hl⟩ := hv _ (hz P.val)
    have hl' := ((genericPoint_specializes P.val).map C.f.continuous).mem_open (V l).isOpen hl
    have hloc := sectionOn.mp (hs l j) _ hl
    have hzero := zeroOnGeneric hx C.f _ t (localSub hx (sectionOn.mp (hs l j) _ hl')
      (sectionOn.mp (hs i j) _ hi)) (he l i j _ (hz η) hl' hi) ht
    have hsl := restrictAdd hzero hw
    rw [← add_mul, sub_add_cancel, zero_add] at hsl
    have hmul := restrictMul hsl hb
    have ht0 : t ≠ 0 := by obtain ⟨_, _, h, _⟩ := ht; exact h
    rw [mul_assoc, mul_div_cancel₀ _ ht0] at hmul
    obtain ⟨u, hu⟩ := regFromEquation hx hloc a ha
    have hf := restrict_germ C.f P.val u
    rw [hu] at hf
    have heq := restrictUnique hf hmul
    have hne : C.f.stalkMap P.val u ≠ 0 := by
      intro he'
      rw [he', map_zero] at heq
      exact mul_ne_zero hw0 hb0 heq.symm
    have hp := Scheme.ord_algebraMap_nonneg hne
    rw [heq] at hp
    rw [Finsupp.zero_apply, Finsupp.add_apply, hL.2, hG, ord, ord, Scheme.ord_div _ hw0 hr0,
      Scheme.ord_mul hr0 hb0]
    rw [Scheme.ord_mul hw0 hb0] at hp
    exact_mod_cast (show (0 : ℤ) ≤ Scheme.ord w P.val - Scheme.ord r P.val +
      (Scheme.ord r P.val + Scheme.ord b P.val) by omega)
  have htotal : 0 ≤ total C.T (L+G) := Finset.sum_nonneg fun P _ => hpos P
  rwa [map_add, degree_principal C hL, zero_add] at htotal

theorem degreeAway [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    (π : X.S ⟶ W.S) (hw : IsAffine W.S)
    (M H : Divisor X) (E : Prime X) (hm : QCartier M)
    (hc : SemiampleQ π H) (a : ℕ) (h : LinEq M (H + a • E.divisor))
    (hz : C.f (genericPoint C.T.S) ∉ E.locus) : 0 ≤ degree C M := by
  obtain ⟨d, hd, hm⟩ := hm
  obtain ⟨m, hpos, _, hg⟩ := hc
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs, hs0, V, hv, hV⟩ := hg ⟨⊤, isAffineOpen_top W.S⟩
    (C.f (genericPoint C.T.S)) trivial
  have hr : RCartier M := by
    have h' := realSmul (realCartier hm) (d : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h'
  have hec : Cartier ((m*d) • M) := by rw [mul_smul]; exact cartierNat hm _
  obtain ⟨G, hG⟩ := restrictCartier_exists hx C.f hec
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < ((m*d : ℕ) : ℝ))
  rw [← degree_smul hx C hr, Nat.cast_smul_eq_nsmul, degree_cartier hx C hG]
  apply degree_of_section hx C hG (W := ⊤) (fun _ => trivial) (s := s^d / t^(m*d))
  · refine sectionOn.mpr fun x _ => ?_
    rw [one_smul]
    have he := principalPow ht (m*d)
    rw [smul_sub] at he
    apply principalReturn he
    rw [smul_add, mul_comm m d, mul_smul]
    have hh : Local (m • H) x s := by simpa using sectionOn.mp hs x trivial
    exact localMono (le_add_of_nonneg_right (smul_nonneg (Nat.zero_le _)
      (smul_nonneg (Nat.zero_le _) (primeEffective E)))) (localPow hh d)
  · let U : X.S.Opens := ⟨E.locusᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨div_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ ht.1), V ⊓ U,
      ⟨hv, hz⟩, fun P hp => ?_⟩
    have hne : E ≠ P := by
      intro he
      subst P
      exact hp.2 (subset_closure (Set.mem_singleton _))
    have he := ht.2 P
    have he' := hV P hp.1
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
      Prime.divisor, Finsupp.single_apply, if_neg hne, mul_zero, add_zero, Nat.cast_one,
      one_mul, ord] at he he'
    rw [ord, Scheme.ord_div _ (pow_ne_zero _ hs0) (pow_ne_zero _ ht.1),
      Scheme.ord_pow, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    rw [← he]
    linarith only [congrArg (fun x : ℝ => (d : ℝ) * x) he']

end BCHM.Comparison
end
end
