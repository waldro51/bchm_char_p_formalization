module

public import BCHM.Session1.BoundedMonomials
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Detecting regular parameters by arbitrarily large non-vanishing top monomials. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Parameters
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {b : ℕ}

omit [IsLocalRing A] [IsNoetherianRing A] in
private theorem quotient_survives (w : Fin (b+1) → A)
    (q : ℕ) (hq : 0 < q) (ht : topMonomial w q ∉ frobeniusIdeal w q) :
    let J := Ideal.span {w 0}
    let v := fun i : Fin b => Ideal.Quotient.mk J (w i.succ)
    topMonomial v q ∉ frobeniusIdeal v q := by
  let J := Ideal.span {w 0}
  let π := Ideal.Quotient.mk J
  let K := frobeniusIdeal w q
  let I := Ideal.span (Set.range fun i : Fin b => w i.succ ^ q)
  let a := ∏ i : Fin b, w i.succ ^ (q-1)
  have hI : I ≤ K := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i.succ)
  have hJ (z : A) (hz : z ∈ J) : w 0 ^ (q-1) * z ∈ K := by
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hz
    rw [hy,← mul_assoc,← pow_succ,Nat.sub_add_cancel hq]
    exact K.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self 0))
  dsimp only
  intro h
  have hm : π a ∈ I.map π := by
    simpa only [I,a,π,Ideal.map_span,← Set.range_comp,Function.comp_def,map_pow,map_prod,
      topMonomial,frobeniusIdeal] using h
  have hc : a ∈ I ⊔ J := by
    have h' : a ∈ (I.map π).comap π := hm
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot,Ideal.mk_ker] at h'
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hc
  apply ht
  rw [topMonomial,Fin.prod_univ_succ]
  change w 0 ^ _ * a ∈ K
  rw [← he,mul_add]
  exact K.add_mem (K.mul_mem_left _ (hI hx)) (hJ y hy)

private theorem dimension_lower (w : Fin b → A) (hw : Ideal.span (Set.range w) = maximalIdeal A)
    (ht : ∀ n : ℕ, ∃ q > n, topMonomial w q ∉ frobeniusIdeal w q) :
    (b : WithBot ℕ∞) ≤ ringKrullDim A := by
  induction b generalizing A with
  | zero => simpa using (ringKrullDim_nonneg_of_nontrivial (R := A))
  | succ b ih =>
    have hn : w 0 ∈ nonZeroDivisors A := by
      apply mem_nonZeroDivisors_iff_right.mpr
      intro x hx
      rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
        (maximalIdeal.isMaximal A).ne_top]
      rw [Submodule.mem_iInf]
      intro n
      obtain ⟨q,hq,h⟩ := ht (n+1)
      by_contra h'
      have hs := survival_of_top w hw h (show 1 < q by omega) {0} x
        (fun he => h' (Ideal.pow_le_pow_right (show n ≤ q-1 by omega) he))
      exact hs (by simpa [hx])
    let J := Ideal.span {w 0}
    let B := A ⧸ J
    let π := Ideal.Quotient.mk J
    let v : Fin b → B := fun i => π (w i.succ)
    have hj : J ≠ ⊤ := by
      have h : J ≤ maximalIdeal A := Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (hw ▸ Ideal.subset_span (Set.mem_range_self 0)))
      exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top h
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hj
    have : IsLocalRing B := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    have hv : Ideal.span (Set.range v) = maximalIdeal B := by
      rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,← hw,Ideal.map_span]
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨i,rfl⟩
        exact ⟨_,Set.mem_range_self i.succ,rfl⟩
      · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
        cases i using Fin.cases with
        | zero =>
          rw [show π (w 0) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_singleton _))]
          exact (Ideal.span _).zero_mem
        | succ i => exact Ideal.subset_span (Set.mem_range_self i)
    have hd := ih v hv (fun n => by
      obtain ⟨q,hq,h⟩ := ht n
      exact ⟨q,hq,quotient_survives w q (Nat.zero_lt_of_lt hq) h⟩)
    rw [Nat.cast_succ]
    exact (add_le_add_left hd 1).trans (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hn)

/-- A generating tuple of the maximal ideal is regular when arbitrarily
large top monomials survive. Successively quotient by a parameter. The
socle test and Krull intersection prove it is a non-zero-divisor. -/
theorem regular (w : Fin b → A) (hw : Ideal.span (Set.range w) = maximalIdeal A)
    (ht : ∀ n : ℕ, ∃ q > n, topMonomial w q ∉ frobeniusIdeal w q) :
    IsRegularLocalRing A ∧ ringKrullDim A = b := by
  have ha := dimension_lower w hw ht
  have hb : (maximalIdeal A).spanFinrank ≤ b := by
    rw [← hw]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
      (by simpa using (Set.ncard_image_le (f := w) (Set.finite_univ)))
  have hc : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ b := by exact_mod_cast hb
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le A (hc.trans ha),
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal A).trans hc) ha⟩

end BCHM.Bounded.Parameters
