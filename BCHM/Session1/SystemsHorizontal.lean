module

public import BCHM.Session1.SystemsOrders
import BCHM.Session1.BoundedAmple
import BCHM.Session3.Rational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Horizontal components of relatively ample effective divisors. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z : Variety k} {π : X.S ⟶ Z.S}

private theorem horizontalRegular (hx : IsNormal X.S) (hπ : Contraction π)
    {f : X.F} (h : ∀ Q : Prime X, Horizontal π Q → 0 ≤ ord Q f) :
    ∃ (V : Z.S.Opens) (_ : genericPoint Z.S ∈ V) (_ : Nonempty (π ⁻¹ᵁ V))
      (s : Γ(Z.S,V)), X.S.germToFunctionField _ (π.app V s) = f := by
  let S := {P : Prime X | ord P f < 0}
  have hf : S.Finite := (finiteOrderSupport f).subset fun P hP => ne_of_lt hP
  let V : Z.S.Opens := ⟨⋂ P ∈ S, (closure {π P.val})ᶜ,
    hf.isOpen_biInter (fun _ _ => isClosed_closure.isOpen_compl)⟩
  have hv : genericPoint Z.S ∈ V := by
    refine Set.mem_iInter₂.mpr fun P hP hcl => ?_
    have hgen : Horizontal π P := ((specializes_iff_mem_closure.mpr hcl).antisymm
      ((genericPoint_spec Z.S).specializes trivial)).eq
    exact (h P hgen).not_gt hP
  obtain ⟨x, hx'⟩ := hπ.2.2.1 (genericPoint Z.S)
  have hne : Nonempty (π ⁻¹ᵁ V) := ⟨x, show π x ∈ V by rwa [hx']⟩
  have hr (P : Prime X) (hP : P.val ∈ π ⁻¹ᵁ V) : 0 ≤ ord P f := by
    by_contra! hn
    exact Set.mem_iInter₂.mp (show π P.val ∈ V from hP) P hn (subset_closure (Set.mem_singleton _))
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx (π ⁻¹ᵁ V) f hr
  have := hπ.2.2.2 V
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (π.app V)).2 s
  exact ⟨V, hv, hne, b, hs⟩

private theorem regularOrders (hx : IsNormal X.S) (hπ : Contraction π)
    {f : X.F} (hf : f ≠ 0) (h : ∀ Q : Prime X, Horizontal π Q → 0 ≤ ord Q f)
    (P : Prime X) (hp : Horizontal π P) : ord P f = 0 := by
  obtain ⟨V, hV, hne, s, he⟩ := horizontalRegular hx hπ h
  have hmem : π P.val ∈ V := by rwa [show π P.val = genericPoint Z.S from hp]
  have hst : IsField (Z.S.presheaf.stalk (π P.val)) := by
    rw [show π P.val = genericPoint Z.S from hp]
    exact Field.toIsField _
  have heq : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
      (π.stalkMap P.val (Z.S.presheaf.germ V _ hmem s)) = f := by
    rw [π.germ_stalkMap_apply, X.S.algebraMap_germ_eq_germToFunctionField hmem, he]
  have hn : Z.S.presheaf.germ V _ hmem s ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at heq
    exact hf heq.symm
  rw [← heq]
  let _ := hst.toField
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit (IsUnit.map _ (isUnit_iff_ne_zero.mpr hn))

private theorem horizontalExists (hx : IsNormal X.S) (hπ : Contraction π)
    (hd : topologicalKrullDim Z.S < topologicalKrullDim X.S) :
    ∃ P : Prime X, Horizontal π P := by
  by_contra! hn
  have : Surjective π := ⟨hπ.2.2.1⟩
  have hη := map_genericPoint_of_isDominant π
  have hsurj : Function.Surjective (π.stalkMap (genericPoint X.S)) := by
    intro f
    obtain ⟨V, hv, _, s, he⟩ := horizontalRegular hx hπ (f := f)
      (fun Q hQ => False.elim (hn Q hQ))
    have hm : π (genericPoint X.S) ∈ V := by rwa [hη]
    exact ⟨_, (π.germ_stalkMap_apply V (genericPoint X.S) hm s).trans he⟩
  have he : IsIso (π.stalkMap (genericPoint X.S)) := by
    let _ := (isField_stalk_map_genericPoint π).toField
    let e := RingEquiv.ofBijective (π.stalkMap (genericPoint X.S)).hom
      ⟨(π.stalkMap (genericPoint X.S)).hom.injective, hsurj⟩
    exact e.toCommRingCatIso.isIso_hom
  have hbir : IsBirational π := by
    simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨hη, he⟩
  have := isProper_of_isProjectiveMorphism π hπ.1.1
  exact hd.ne (hbir.topologicalKrullDim_eq_of_isClosedMap π.isClosedMap).symm

/-- Rationalize the coefficients simultaneously on all primes occurring
in the principal divisors before applying the function-field argument. -/
private theorem horizontalPrincipal {r : ℕ} (hx : IsNormal X.S) (hπ : Contraction π)
    (c : Fin r → ℝ) (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0)
    (h : ∀ Q, Horizontal π Q → 0 ≤ ∑ i, c i * ord Q (f i)) (P : Prime X)
    (hp : Horizontal π P) : ∑ i, c i * ord P (f i) = 0 := by
  let d := fun Q : Prime X => ∑ i, c i * ord Q (f i)
  have hs : {Q | 0 < d Q}.Finite := by
    apply (Set.finite_iUnion (fun i => finiteOrderSupport (f i))).subset
    intro Q hQ
    by_contra hn
    have hz : ∀ i, ord Q (f i) = 0 := fun i =>
      not_ne_iff.mp fun he => hn (Set.mem_iUnion.mpr ⟨i, he⟩)
    exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa [d, hz] using (show 0 < d Q from hQ))
  let S := (hs.image d).toFinset
  obtain ⟨φ, z, hφ, hz⟩ := integerFunctional c S (by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := (hs.image d).mem_toFinset.mp hx
    exact hQ)
  have hpos (Q) (hq : 0 < d Q) : 0 < φ (d Q) :=
    hφ _ ((hs.image d).mem_toFinset.mpr ⟨Q, hq, rfl⟩)
  let t := ∏ i, (f i) ^ z i
  have hne (i) : (f i) ^ z i ≠ 0 := zpow_ne_zero _ (hf i)
  have he (Q : Prime X) : φ (d Q) = ord Q t := by
    unfold d t ord
    rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => hne i), Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, hz, Scheme.ord_zpow, zsmul_eq_mul, Int.cast_mul, mul_comm]
  have hnn (Q) (hq : Horizontal π Q) : 0 ≤ ord Q t := by
    have hnn' : 0 ≤ φ (d Q) := by
      rcases (show 0 ≤ d Q from h Q hq).eq_or_lt with heq | hlt
      · rw [← heq, map_zero]
      · exact (hpos _ hlt).le
    rw [he] at hnn'
    exact_mod_cast hnn'
  apply le_antisymm _ (h P hp)
  by_contra! hlt
  have hh := hpos P hlt
  rw [he, regularOrders hx hπ (Finset.prod_ne_zero_iff.mpr fun i _ => hne i) hnn P hp,
    Int.cast_zero] at hh
  exact (lt_irrefl _ hh)

/-- An ample Cartier divisor has a multiple with a nonzero effective
representative on the generic fibre. -/
private theorem horizontalSection (hx : IsNormal X.S) (hπ : Contraction π)
    (P : Prime X) (hp : Horizontal π P) {A : Divisor X} (ha : AmpleCartier π A) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ s ≠ 0 ∧
      (∀ Q, Horizontal π Q → 0 ≤ (ord Q s : ℝ) + m*A Q) ∧
        ∃ Q, Horizontal π Q ∧ 0 < (ord Q s : ℝ) + m*A Q := by
  obtain ⟨V, hv, hm, _⟩ := exists_isAffineOpen_mem_and_subset
    (show π P.val ∈ (⊤ : Z.S.Opens) from trivial)
  obtain ⟨m, s, U, hm', hs, hu, hu', hg⟩ := ha.2 ⟨V,hv⟩ P.val hm
  have hs0 := ((hg _).mp hu).2.1
  have hsec (Q) (hq : Horizontal π Q) : 0 ≤ (ord Q s : ℝ) + m*A Q :=
    (unroundedSectionTest _ _ _ _ hs0).mp hs Q (show π Q.val ∈ V by
      rwa [show π Q.val = π P.val from hq.trans hp.symm])
  obtain ⟨a, ha', hpa, hqa⟩ := affineFactor hx U hu' P hu
  by_cases hex : ∃ Q, Horizontal π Q ∧ 0 < (ord Q s : ℝ) + m*A Q
  · exact ⟨m, s, hm', hs0, hsec, hex⟩
  · have hreg (Q) (hQ : Horizontal π Q) : 0 ≤ ord Q a := by
      have he := le_antisymm (le_of_not_gt fun h => hex ⟨Q, hQ, h⟩) (hsec Q hQ)
      exact hqa Q ((hg Q.val).mpr ⟨show π Q.val ∈ V by
        rwa [show π Q.val = π P.val from hQ.trans hp.symm], generatesAtPrime hs0 he⟩)
    exact False.elim (hpa.ne' (regularOrders hx hπ ha' hreg P hp))

theorem horizontalOfAmple (hx : IsNormal X.S) (hπ : Contraction π)
    (hd : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    {D L : Divisor X} (hD : 0 ≤ D) (hL : Ample π L)
    {q : ℝ} (hq : 0 < q) (h : QRel π D (q • L)) :
    ∃ P : Prime X, Horizontal π P ∧ 0 < D P := by
  by_contra! hnone
  obtain ⟨P, hp⟩ := horizontalExists hx hπ hd
  obtain ⟨n, hn, _, I, V, t, hv, ht, _⟩ := h
  have hη : genericPoint Z.S ∈ iSup V := by rw [hv]; trivial
  obtain ⟨u, hu⟩ := Opens.mem_iSup.mp hη
  have hgen (Q) (hQ : Horizontal π Q) : (ord Q (t u) : ℝ) = -(n*q)*L Q := by
    have eq := (ht u).2 Q (show π Q.val ∈ V u by rwa [show π Q.val = genericPoint Z.S from hQ])
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      le_antisymm (hnone Q hQ) (hD Q)] at eq
    rw [← eq]
    ring
  obtain ⟨r, c, A, hc, hL⟩ := hL
  choose m f hm hf hs hpos using fun i => horizontalSection hx hπ P hp (hc i).2
  let d := fun i => c i / m i
  let w : Fin (r+2) → ℝ := Fin.cons (-((n : ℝ) * q)⁻¹) d
  let s : Fin (r+2) → X.F := Fin.cons (t u) f
  have hsne (i) : s i ≠ 0 := by
    cases i using Fin.cases
    · exact (ht u).1
    · rename_i i
      exact hf i
  have heq (Q) (hQ : Horizontal π Q) :
      ∑ i, w i * ord Q (s i) = ∑ i, d i * ((ord Q (f i) : ℝ) + m i*A i Q) := by
    rw [Fin.sum_univ_succ]
    simp only [s, w, Fin.cons_zero, Fin.cons_succ, hgen _ hQ]
    have hne : (n : ℝ) * q ≠ 0 := by positivity
    rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hne, one_mul, hL,
      Finsupp.finsetSum_apply, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
      show d i * m i = c i from div_mul_cancel₀ _ (by exact_mod_cast (hm i).ne')]
  have hdpos (i) : 0 < d i := div_pos (hc i).1 (Nat.cast_pos.mpr (hm i))
  have hnn (Q) (hQ : Horizontal π Q) : 0 ≤ ∑ i, w i * ord Q (s i) := by
    rw [heq _ hQ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hdpos i).le (hs i Q hQ)
  obtain ⟨Q, hQ, hstrict⟩ := hpos 0
  have hzero := horizontalPrincipal hx hπ w s hsne hnn Q hQ
  rw [heq _ hQ] at hzero
  exact (Finset.sum_pos' (fun i _ => mul_nonneg (hdpos i).le (hs i Q hQ))
    ⟨0, Finset.mem_univ _, mul_pos (hdpos 0) hstrict⟩).ne hzero.symm

end BCHM.Bounded
end
end
