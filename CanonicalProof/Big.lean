module

public import BCHM.Definitions
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import BCHM.Divisors
import BCHM.Session3.Frames
import BCHM.Session2.BundlePositive
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal transcendence degree implies bigness

If the section algebra R has transcendence degree dim X + 1, then k(X)[T]
is algebraic over R. At each prime P, choose s = t T with t of sufficiently
large order at P. A nonzero element of R lies in s R[s], so we obtain a
positive-degree section vanishing to any prescribed order at P. Multiplying
these sections for the components of an ample divisor proves bigness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace BCHM
open scoped Classical

universe u

namespace CanonicalProof

variable {k : Type u} [Field k] {X U : Variety k} {n : ℕ}

attribute [local instance] BCHM.Variety.scalars

/-- Polynomials whose coefficients satisfy the section inequalities at P. -/
private def regularAt (K : Divisor X) (P : BCHM.Prime X) (q : Polynomial X.F) : Prop :=
  ∀ m : ℕ, q.coeff m ≠ 0 → 0 ≤ (ord P (q.coeff m) : ℝ) + m * K P

private lemma sumBound (hx : IsNormal X.S) (P : BCHM.Prime X) (w : ℝ) (a b : X.F)
    (ha : a ≠ 0 → 0 ≤ (ord P a : ℝ) + w)
    (hb : b ≠ 0 → 0 ≤ (ord P b : ℝ) + w)
    (h : a + b ≠ 0) : 0 ≤ (ord P (a + b) : ℝ) + w := by
  by_cases az : a = 0
  · rw [az, zero_add] at h ⊢
    exact hb h
  by_cases bz : b = 0
  · rw [bz, add_zero] at h ⊢
    exact ha h
  have := primeStalkDVR hx P
  have hmin : min (ord P a : ℝ) (ord P b : ℝ) ≤ (ord P (a+b) : ℝ) := by
    exact_mod_cast Scheme.ord_add (x := P.val) h
  rw [← neg_le_iff_add_nonneg]
  exact (le_min (neg_le_iff_add_nonneg.mpr (ha az))
    (neg_le_iff_add_nonneg.mpr (hb bz))).trans hmin

private lemma productOrder (K : Divisor X) (P : BCHM.Prime X) (m n : ℕ)
    {a b : X.F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (ord P (a*b) : ℝ) + ((m+n : ℕ) : ℝ) * K P =
      ((ord P a : ℝ) + m * K P) + ((ord P b : ℝ) + n * K P) := by
  simp only [ord, Scheme.ord_mul ha hb, Int.cast_add, Nat.cast_add]
  ring

private lemma regularAt_adjoin (hx : IsNormal X.S) (K : Divisor X) (P : BCHM.Prime X)
    {B : Type u} [CommRing B] [Algebra B (Polynomial X.F)]
    {s : Set (Polynomial X.F)}
    (hb : ∀ b : B, regularAt K P (algebraMap B (Polynomial X.F) b))
    (hs : ∀ q ∈ s, regularAt K P q)
    {q : Polynomial X.F} (hq : q ∈ Algebra.adjoin B s) : regularAt K P q := by
  induction hq using Algebra.adjoin_induction with
  | mem q h => exact hs q h
  | algebraMap b => exact hb b
  | add f g _ _ hf hg =>
    intro m
    rw [Polynomial.coeff_add]
    exact sumBound hx P _ _ _ (hf m) (hg m)
  | mul f g _ _ hf hg =>
    intro m
    rw [Polynomial.coeff_mul]
    refine Finset.sum_induction _
      (fun a : X.F => a ≠ 0 → 0 ≤ (ord P a : ℝ) + m * K P)
      (sumBound hx P _) (fun h => (h rfl).elim) ?_
    intro ij hij h
    have a := left_ne_zero_of_mul h
    have b := right_ne_zero_of_mul h
    rw [← Finset.mem_antidiagonal.mp hij, productOrder K P _ _ a b]
    exact add_nonneg (hf _ a) (hg _ b)

private lemma regularAt_sections (hx : IsNormal X.S) (K : Divisor X) (P : BCHM.Prime X)
    {q : Polynomial X.F}
    (hq : q ∈ Algebra.adjoin k {p : Polynomial X.F | ∀ m, IsSection K ⊤ m (p.coeff m)}) :
    regularAt K P q := by
  refine regularAt_adjoin hx K P ?_ ?_ hq
  · intro b m
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split
    · subst m
      intro h
      have h' : b ≠ 0 := fun he => h (by rw [he, map_zero])
      let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
      have ho : ord P (algebraMap k X.F b) = 0 :=
        Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr h').map f.hom) (Opens.mem_top _)
      simp [ho]
    · exact fun h => (h rfl).elim
  · intro p hp m h
    exact (unroundedSectionTest _ _ _ _ h).mp (hp m) P trivial

/-- Adjoining all polynomials of sections preserves the coefficient condition. -/
theorem mem_section_adjoin (hx : IsNormal X.S) (K : Divisor X) (q : Polynomial X.F) :
    q ∈ Algebra.adjoin k {p : Polynomial X.F | ∀ m, IsSection K ⊤ m (p.coeff m)} ↔
      ∀ m, IsSection K ⊤ m (q.coeff m) := by
  refine ⟨fun h m => ?_, fun h => Algebra.subset_adjoin h⟩
  by_cases hq : q.coeff m = 0
  · exact Or.inl hq
  exact (unroundedSectionTest _ _ _ _ hq).mpr fun P _ => regularAt_sections hx K P h m hq

/-- The ambient polynomial ring is algebraic over any subalgebra of the
maximum transcendence degree. This works without a finite type assumption on R. -/
private lemma algebraic_of_trdeg (hn : topologicalKrullDim X.S = n)
    (R : Subalgebra k (Polynomial X.F)) (ht : Algebra.trdeg k R = n + 1) :
    Algebra.IsAlgebraic R (Polynomial X.F) := by
  have := X.genericDimension.1
  have hdim : Algebra.trdeg k X.F = n := by
    have h : Cardinal.toNat (Algebra.trdeg k X.F) = n := by
      exact_mod_cast X.genericDimension.2.symm.trans hn
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F), h]
  have hfin : Algebra.trdeg k R < Cardinal.aleph0 := by
    rw [ht, ← Nat.cast_succ]
    exact Cardinal.natCast_lt_aleph0
  have : FaithfulSMul k R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k R).injective
  have : FaithfulSMul R (Polynomial X.F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  refine trdeg_eq_zero_iff.mp ((Cardinal.add_right_inj_of_lt_aleph0 hfin).mp ?_)
  rw [zero_add, add_comm, trdeg_add_eq k R, ← trdeg_add_eq k X.F,
    Polynomial.trdeg_of_isDomain, hdim, ht]

/-- Contract a multiple of a local parameter times the degree variable.
The degree variable ensures that the resulting nonzero coefficient has
strictly positive degree. -/
private lemma vanishAt (hx : IsNormal X.S) (K : Divisor X) (P : BCHM.Prime X)
    (c : ℝ) (R : Subalgebra k (Polynomial X.F))
    [Algebra.IsAlgebraic R (Polynomial X.F)]
    (hR : ∀ Q : BCHM.Prime X, ∀ r : R, regularAt K Q r.val) :
    ∃ (m : ℕ) (v : X.F), 0 < m ∧ v ≠ 0 ∧
      (∀ Q : BCHM.Prime X, 0 ≤ (ord Q v : ℝ) + m * K Q) ∧
      c ≤ (ord P v : ℝ) + m * K P := by
  have := primeStalkDVR hx P
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let z := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField u
  have hz : ord P z = 1 := Scheme.ord_algebraMap_irreducible hu
  have hz' : z ≠ 0 := fun h => by simp [h, ord] at hz
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 c - K P)
  let t : X.F := z^a
  have ht : t ≠ 0 := pow_ne_zero _ hz'
  have horder : max 0 c ≤ (ord P t : ℝ) + K P := by
    have h : ord P t = a := by
      change Scheme.ord (z^a) P.val = _
      rw [Scheme.ord_pow, show Scheme.ord z P.val = 1 from hz, mul_one]
    rw [h, Int.cast_natCast]
    exact (sub_lt_iff_lt_add.mp ha).le
  let s : Polynomial X.F := Polynomial.C t * Polynomial.X
  have hs : s ≠ 0 := mul_ne_zero (by simpa using ht) Polynomial.X_ne_zero
  obtain ⟨q,hq,r,hr,he⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := R) s).exists_ne_zero_eq_adjoin_mul
      (mem_nonZeroDivisors_of_ne_zero hs)
  have hreg : regularAt K P q := by
    refine regularAt_adjoin hx K P (hR P) ?_ hq
    intro p hp m
    obtain rfl := Set.mem_singleton_iff.mp hp
    unfold s
    rw [Polynomial.coeff_C_mul_X]
    split
    · subst m
      intro _
      simpa using (le_max_left 0 c).trans horder
    · exact fun h => (h rfl).elim
  change Polynomial.C t * Polynomial.X * q = r.val at he
  have hr' : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  obtain ⟨m, hm⟩ : ∃ m, r.val.coeff m ≠ 0 :=
    ⟨r.val.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hr'⟩
  refine ⟨m,r.val.coeff m,?_,hm,fun Q => hR Q r m hm,?_⟩
  · by_contra! hn
    simp [← he, Nat.eq_zero_of_le_zero hn] at hm
  · rw [← he, mul_assoc, Polynomial.coeff_C_mul] at hm ⊢
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [Polynomial.coeff_X_mul] at hm ⊢
      have hn := right_ne_zero_of_mul hm
      rw [Nat.add_comm m 1, productOrder K P _ _ ht hn,
        Nat.cast_one, one_mul]
      exact ((le_max_right 0 c).trans horder).trans (le_add_of_nonneg_right (hreg m hn))

/-- Multiply sections meeting the finitely many components of E, so the
divisor of the product dominates E. No common degree is needed. -/
private lemma dominate (K E : Divisor X)
    (h : ∀ P : BCHM.Prime X, ∃ (m : ℕ) (v : X.F), 0 < m ∧ v ≠ 0 ∧
      (∀ Q : BCHM.Prime X, 0 ≤ (ord Q v : ℝ) + m * K Q) ∧
      E P ≤ (ord P v : ℝ) + m * K P) :
    ∃ (m : ℕ) (v : X.F), 0 < m ∧ v ≠ 0 ∧
      ∀ Q : BCHM.Prime X, E Q ≤ (ord Q v : ℝ) + m * K Q := by
  cases isEmpty_or_nonempty (BCHM.Prime X) with
  | inl hempty => exact ⟨1, 1, one_pos, one_ne_zero, fun P => isEmptyElim P⟩
  | inr hprime =>
    have aux (S : Finset (BCHM.Prime X)) :
        ∃ (m : ℕ) (v : X.F), 0 < m ∧ v ≠ 0 ∧ ∀ Q : BCHM.Prime X,
          0 ≤ (ord Q v : ℝ) + m * K Q ∧
          (Q ∈ S → E Q ≤ (ord Q v : ℝ) + m * K Q) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨m, v, hm, hv, hQ, _⟩ := h hprime.some
        exact ⟨m, v, hm, hv, fun Q => ⟨hQ Q, by simp⟩⟩
      | @insert P S _ ih =>
        obtain ⟨m, v, hm, hv, hS⟩ := ih
        obtain ⟨r, u, hr, hu, hu', hP⟩ := h P
        refine ⟨m+r, v*u, Nat.add_pos_left hm _, mul_ne_zero hv hu, fun Q => ?_⟩
        rw [productOrder K Q m r hv hu]
        refine ⟨add_nonneg (hS Q).1 (hu' Q), fun hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact hP.trans (le_add_of_nonneg_left (hS _).1)
        exact ((hS Q).2 hQ).trans (le_add_of_nonneg_right (hu' Q))
    obtain ⟨m, v, hm, hv, hv'⟩ := aux E.support
    refine ⟨m, v, hm, hv, fun Q => ?_⟩
    by_cases hQ : Q ∈ E.support
    · exact (hv' Q).2 hQ
    rw [Finsupp.notMem_support_iff.mp hQ]
    exact (hv' Q).1

/-- A divisor on a normal projective variety with a section algebra of
maximal transcendence degree is big, even without knowing finite generation. -/
theorem big_of_trdeg (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (hn : topologicalKrullDim X.S = n) (hx : IsNormal X.S) (K : Divisor X)
    (ht : letI := X.scalars
          Algebra.trdeg k (Algebra.adjoin k
            {q : Polynomial X.F | ∀ m, IsSection K ⊤ m (q.coeff m)}) = n + 1) :
    Big π K := by
  let R := Algebra.adjoin k {q : Polynomial X.F | ∀ m, IsSection K ⊤ m (q.coeff m)}
  have := algebraic_of_trdeg hn R ht
  obtain ⟨E, ha, _⟩ := Session3.effectiveAmple hx hπ
  obtain ⟨m, v, hm, hv, hdom⟩ := dominate K E
    (fun P => vanishAt hx K P (E P) R (fun Q r => regularAt_sections hx K Q r.property))
  obtain ⟨G, hG, _⟩ := principalExists v hv
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha' : AmpleCartier π (E-G) :=
    Comparison.Bundle.changeFrame ha (a := v) (by rw [sub_sub_cancel]; exact hG)
  refine ⟨(m : ℝ)⁻¹ • (E-G), ⟨0, fun _ => (m : ℝ)⁻¹, fun _ => E-G,
    fun _ => ⟨inv_pos.mpr hm', ha'⟩, by simp⟩, fun P => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply, hG.2, inv_mul_le_iff₀ hm']
  linarith [hdom P]

end CanonicalProof
end
