module

public import BCHM.Session5.ProjectionCoordinates
import Mathlib.RingTheory.Ideal.Operations

/-! The projected image still misses the origin. -/
@[expose] public noncomputable section
open scoped Classical
open MvPolynomial
universe u
namespace BCHM.NR.Projection
variable {k R E : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Field E] [Algebra k E] {m : ℕ}

theorem missesOrigin (e : R →ₐ[k] E) (w : Fin m → R) (hw : Avoids w)
    (hi : Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) R)
    (g : MvPolynomial (Fin m) k) (hg : RingHom.ker (aeval (e ∘ w)).toRingHom = Ideal.span {g}) :
    aeval (fun _ => (0:k)) g ≠ 0 := by
  intro hz
  let B := Algebra.adjoin k (Set.range w)
  let f : MvPolynomial (Fin m) k →ₐ[k] B :=
    (aeval w).codRestrict B fun p => by
      unfold B
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    change x ∈ Algebra.adjoin k (Set.range w) at hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨q,hq⟩ := hx
    exact ⟨q,Subtype.ext hq⟩
  let v : MvPolynomial (Fin m) k →ₐ[k] k := aeval (fun _ => (0:k))
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker v.toRingHom := by
    intro p hp
    have h : aeval (R := k) w p = 0 := congrArg Subtype.val (show f p = 0 from hp)
    have h' : p ∈ RingHom.ker (aeval (R := k) (e ∘ w)).toRingHom := by
      exact RingHom.mem_ker.mpr (show aeval (e ∘ w) p = 0 by
        change aeval (fun i => e (w i)) p = _
        rw [← comp_aeval_apply,h,map_zero])
    rw [hg] at h'
    have hle : Ideal.span {g} ≤ RingHom.ker v.toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    exact hle h'
  let u := AlgHom.liftOfSurjective f hf v hker
  have hu (p : MvPolynomial (Fin m) k) : u (f p) = v p :=
    AlgHom.liftOfSurjective_apply f hf v hker p
  let P := RingHom.ker u.toRingHom
  have hp : P.IsPrime := RingHom.ker_isPrime _
  have : FaithfulSMul B R :=
    (faithfulSMul_iff_algebraMap_injective B R).mpr Subtype.val_injective
  obtain ⟨Q,hQ,hQ'⟩ := (inferInstance : Nonempty (Ideal.primesOver P R)).some
  apply hw Q hQ
  intro i
  have h : f (X i) ∈ P := by
    change u (f (X i)) = 0
    rw [hu]
    exact aeval_X _ _
  have hr : algebraMap B R (f (X i)) ∈ Q := (Ideal.mem_of_liesOver Q P _).mp h
  change aeval (R := k) w (X i) ∈ Q at hr
  rwa [aeval_X] at hr

private theorem avoidsOfEquation (x : Fin m → R) (q : MvPolynomial (Fin m) k)
    (hq : aeval x q = 0) (hz : aeval (fun _ => (0:k)) q ≠ 0) : Avoids x := by
  intro I hI hi
  let f := Ideal.Quotient.mkₐ k I
  have h := congrArg f hq
  rw [comp_aeval_apply,map_zero] at h
  have hf : (fun i => f (x i)) = fun _ => (Algebra.ofId k (R ⧸ I)) 0 := by
    funext i
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi i)
  rw [hf,← comp_aeval_apply] at h
  exact hz ((map_eq_zero_iff _ (Algebra.ofId k (R ⧸ I)).injective).mp h)

theorem project [Infinite k] {n : ℕ} (hd : Algebra.trdeg k E = n)
    (x : Fin m → E) (hg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) E)
    (q : MvPolynomial (Fin m) k) (hq : aeval x q = 0) (hz : aeval (fun _ => (0:k)) q ≠ 0) :
    ∃ w : Fin (n+1) → E, (∀ i, w i ∈ Submodule.span k (Set.range x)) ∧
      AlgebraicIndependent k (fun i : Fin n => w i.succ) ∧ ¬ AlgebraicIndependent k w ∧
      ∀ g : MvPolynomial (Fin (n+1)) k, RingHom.ker (aeval w).toRingHom = Ideal.span {g} →
        aeval (fun _ => (0:k)) g ≠ 0 := by
  let A := Algebra.adjoin k (Set.range x)
  let v : Fin m → A := fun i => ⟨x i,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let z := Fin.cons (α := fun _ => A) 0 v
  have hav : Avoids v := by
    refine avoidsOfEquation v q ?_ hz
    apply Subtype.val_injective
    change A.val (aeval v q) = A.val 0
    rw [comp_aeval_apply,map_zero]
    exact hq
  have haz : Avoids z := fun I hI h => hav I hI fun i => h i.succ
  have hz' : Algebra.IsIntegral (Algebra.adjoin k (Set.range z)) A := by
    constructor
    intro r
    have hm : r ∈ Algebra.adjoin k (Set.range v) := by
      have hr : A.val r ∈ (Algebra.adjoin k (Set.range v)).map A.val := by
        rw [AlgHom.map_adjoin,← Set.range_comp]
        exact r.property
      obtain ⟨t,ht,he⟩ := hr
      exact (Subtype.val_injective he : t = r) ▸ ht
    have hle : Set.range v ⊆ Set.range z := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,rfl⟩
    let s : Algebra.adjoin k (Set.range z) := ⟨r,Algebra.adjoin_mono hle hm⟩
    exact isIntegral_algebraMap (x := s)
  have hm : n ≤ m := by
    have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)
    rw [hd] at h
    letI := (Set.finite_range x).fintype
    rw [Cardinal.mk_fintype] at h
    have h' : Fintype.card (Set.range x) ≤ m := by simpa using Fintype.card_range_le x
    exact (show n ≤ Fintype.card (Set.range x) by exact_mod_cast h).trans h'
  have hA : Function.Injective (algebraMap A E) := Subtype.val_injective
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr hA
  obtain ⟨w,hw,hi,hs⟩ := reduce hA hd (Nat.succ_le_succ hm) z haz hz'
  obtain ⟨b,hb,ht⟩ := reorder (transDegree (R := A) hd) w hi
  have hi' : Algebra.IsIntegral (Algebra.adjoin k (Set.range b)) A := by rw [hb]; exact hi
  have hb' : Avoids b := by
    intro I hI h
    refine hw I hI fun i => ?_
    obtain ⟨j,hj⟩ := hb.ge (Set.mem_range_self i)
    rw [← hj]
    exact h j
  refine ⟨A.val ∘ b,?_,ht.map' (f := A.val) Subtype.val_injective,?_,missesOrigin A.val b hb' hi'⟩
  · intro i
    obtain ⟨j,hj⟩ := hb.le (Set.mem_range_self i)
    have hle : Submodule.span k (Set.range z) ≤
        (Submodule.span k (Set.range x)).comap A.val.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      induction l using Fin.cases with
      | zero => exact Submodule.zero_mem _
      | succ l => exact Submodule.subset_span (Set.mem_range_self l)
    rw [Function.comp_apply,← hj]
    exact hle (hs j)
  · intro h
    have h' := h.lift_cardinalMk_le_trdeg
    simp [hd] at h'

end BCHM.NR.Projection
end
