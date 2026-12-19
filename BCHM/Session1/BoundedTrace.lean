module

public import BCHM.Types.Bounded
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A version of the absolute trace assertion with the integrality supplied
by a canonical divisor. This makes the local equation test available in
codimension one, without a global Cartier hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X : Variety k}

private lemma equationAtPrime {K : Divisor X} (hK : IntegralDiv K)
    (hx : IsNormal X.S) (P : Prime X) : ∃ f, LocalEquation K P.val f := by
  have := primeStalkDVR hx P
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  obtain ⟨m,hm⟩ := hK P
  let f := (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField a)^m
  have hf : f ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ha.ne_zero)
  obtain ⟨D,hD,_⟩ := principalExists f hf
  let Z := support (K-D)
  have hZ : IsClosed Z :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hP : K P = D P := by
    rw [hm, hD.2]
    simp only [ord, f, Scheme.ord_zpow_algebraMap_irreducible ha]
  refine ⟨f, ⟨Zᶜ, hZ.isOpen_compl⟩, ?_, hf, fun Q hQ => ?_⟩
  · change P.val ∉ Z
    intro h
    obtain ⟨Q,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hQ,hPQ⟩ := Set.mem_iUnion.mp h
    have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
    have he : P = Q := by
      apply Subtype.ext
      by_contra hn
      have hlt : P.val < Q.val :=
        lt_iff_le_not_ge.mpr ⟨hle, fun h => hn (Specializes.antisymm h hle).eq⟩
      have hc := Order.coheight_add_one_le hlt
      rw [P.property, Q.property] at hc
      norm_num at hc
    subst Q
    exact (Finsupp.mem_support_iff.mp hQ) (by simp [hP])
  · rw [← hD.2]
    by_contra h
    exact (show Q.val ∉ Z from hQ)
      (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
        ⟨Finsupp.mem_support_iff.mpr (by simpa [sub_eq_zero] using h),
          subset_closure (Set.mem_singleton Q.val)⟩⟩)

theorem absoluteTraceAtPrimes (K : Divisor X) (hK : IntegralDiv K) (q : ℕ) (hq : 0 < q)
    (hx : IsNormal X.S) (T : X.F →+ X.F) (ht : ∀ z t, T (z^q*t) = z*T t)
    (hl : ∀ (P : Prime X) (f), LocalEquation K P.val f →
      let R := X.S.presheaf.stalk P.val
      let a := algebraMap R X.S.functionField
      ∀ t : R, T (f^(q-1)*a t) ∈ Set.range a) (j : ℕ) :
    T '' complete (-K) (q*(j+1)-1) ⊆ complete (-K) j := by
  rintro _ ⟨s,hs,rfl⟩
  by_cases h : T s = 0
  · exact Or.inl h
  have hs0 : s ≠ 0 := fun h0 => h (by rw [h0,map_zero])
  apply (unroundedSectionTest _ _ _ _ h).mpr
  intro P _
  have := primeStalkDVR hx P
  obtain ⟨f,hf⟩ := equationAtPrime hK hx P
  have hi := hl P f hf
  obtain ⟨U,hU,hf0,hf⟩ := hf
  let m := q*(j+1)-1
  have hn : f^m ≠ 0 := pow_ne_zero _ hf0
  have hloc : 0 ≤ Scheme.ord (s/f^m) P.val := by
    rw [Scheme.ord_div _ hs0 hn, Scheme.ord_pow]
    have hg := (unroundedSectionTest (-K) ⊤ m s hs0).mp hs P trivial
    rw [Finsupp.neg_apply, hf P hU, mul_neg, ← sub_eq_add_neg] at hg
    exact_mod_cast hg
  obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hloc
  obtain ⟨c,hc⟩ := hi b
  have he : T s = f^j * algebraMap (X.S.presheaf.stalk P.val) X.S.functionField c := by
    rw [hc, ← ht, hb, ← mul_assoc, ← pow_mul, ← pow_add]
    have he' : j*q + (q-1) = m := by
      unfold m
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q j]
      omega
    rw [he', mul_div_cancel₀ _ hn]
  have hc0 : c ≠ 0 := fun hc0 => h (by rw [he,hc0,map_zero,mul_zero])
  have ho := Scheme.ord_algebraMap_nonneg (X := X.S) (x := P.val) hc0
  rw [he, Finsupp.neg_apply, hf P hU]
  unfold ord
  rw [Scheme.ord_mul (pow_ne_zero _ hf0) (Scheme.algebraMap_functionField_ne_zero hc0),
    Scheme.ord_pow]
  push_cast
  linarith [show (0 : ℝ) ≤ (Scheme.ord
    (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField c) P.val : ℝ) by exact_mod_cast ho]

theorem absoluteTraceIntegral (K : Divisor X) (hK : IntegralDiv K) (q : ℕ) (hq : 0 < q)
    (hx : IsNormal X.S) (T : X.F →+ X.F) (ht : PerfectTrace K q T) (j : ℕ) :
    T '' complete (-K) (q*(j+1)-1) ⊆ complete (-K) j := by
  exact absoluteTraceAtPrimes K hK q hq hx T ht.1 (fun P f hf => (ht.2 P.val f hf).1) j

end BCHM.Bounded
end
end
