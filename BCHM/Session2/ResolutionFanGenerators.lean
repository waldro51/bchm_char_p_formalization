module

public import BCHM.Session2.ResolutionFanHull
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Generators of a chart maximal ideal modulo constants. A parameter
with transcendental residue contributes no relation. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S]

def generated (f : R →+* S) (u v : S) : Prop :=
  letI := f.toAlgebra
  ∀ z : S, z ∈ hull (Algebra.adjoin R ({u,v} : Set S)).toSubring

variable [IsLocalRing R] (f : R →+* S) [IsLocalHom f]

def Relation (v x : S) : Prop :=
  x ∈ maximalIdeal S ∧ ∀ J : Ideal S, (maximalIdeal R).map f ≤ J → x ∈ J →
    ∀ P : Polynomial R, P.eval₂ f v ∈ maximalIdeal S → P.eval₂ f v ∈ J

omit [IsLocalRing S] [IsLocalHom f] in
private theorem eval_reduce (v : S)
    (J : Ideal S) (hJ : (maximalIdeal R).map f ≤ J) :
    ∃ g : ResidueField R →+* S ⧸ J, ∀ Q : Polynomial R,
      (Ideal.Quotient.mk J) (Q.eval₂ f v) =
        (Q.map (residue R)).eval₂ g (Ideal.Quotient.mk J v) := by
  let g : ResidueField R →+* S ⧸ J := Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp f)
    fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem f hr))
  refine ⟨g,fun Q => ?_⟩
  rw [Polynomial.eval₂_map,Polynomial.hom_eval₂]
  rfl

private theorem eval_residue (v : S) (Q : Polynomial R) :
    residue S (Q.eval₂ f v) = (Q.map (residue R)).eval₂ (ResidueField.map f) (residue S v) := by
  rw [Polynomial.eval₂_map,Polynomial.hom_eval₂]
  rfl

theorem relation (v : S) : ∃ x : S, Relation f v x := by
  let I := RingHom.ker (Polynomial.eval₂RingHom (ResidueField.map f) (residue S v))
  obtain ⟨P,hP⟩ := Polynomial.map_surjective (residue R) residue_surjective
    (Submodule.IsPrincipal.generator I)
  refine ⟨P.eval₂ f v, ?_, ?_⟩
  · rw [← residue_eq_zero_iff,eval_residue,hP]
    exact RingHom.mem_ker.mp (Submodule.IsPrincipal.generator_mem I)
  intro J hJ hx Q hQ
  obtain ⟨g,hg⟩ := eval_reduce f v J hJ
  rw [← residue_eq_zero_iff,eval_residue] at hQ
  have he : Q.map (residue R) ∈ I := RingHom.mem_ker.mpr hQ
  rw [← Submodule.IsPrincipal.span_singleton_generator I,← hP] at he
  obtain ⟨T,hT⟩ := Ideal.mem_span_singleton.mp he
  rw [← Ideal.Quotient.eq_zero_iff_mem,hg] at hx ⊢
  rw [hT,Polynomial.eval₂_mul,hx,zero_mul]

theorem relation_zero (v : S) (hv : letI := (ResidueField.map f).toAlgebra
    Transcendental (ResidueField R) (residue S v)) : Relation f v 0 := by
  let := (ResidueField.map f).toAlgebra
  refine ⟨Ideal.zero_mem _,fun J hJ _ Q hQ => ?_⟩
  obtain ⟨g,hg⟩ := eval_reduce f v J hJ
  rw [← residue_eq_zero_iff,eval_residue] at hQ
  have he : Q.map (residue R) = 0 := by
    apply transcendental_iff_injective.mp hv
    rw [map_zero,Polynomial.aeval_def]
    exact hQ
  rw [← Ideal.Quotient.eq_zero_iff_mem,hg,he,Polynomial.eval₂_zero]

omit [IsLocalHom f] in
theorem relation_self (v : S) (hv : v ∈ maximalIdeal S) : Relation f v v := by
  refine ⟨hv,fun J hJ hx Q hQ => ?_⟩
  have h (K : Ideal S) (hv : v ∈ K) :
      Q.eval₂ f v ∈ K ↔ f (Q.coeff 0) ∈ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem,
      Polynomial.hom_eval₂,Ideal.Quotient.eq_zero_iff_mem.mpr hv,Polynomial.eval₂_at_zero]
    rfl
  have hr := (h _ hv).mp hQ
  exact (h _ hx).mpr (hJ (Ideal.mem_map_of_mem f (fun hu => hr (hu.map f))))

omit [IsLocalHom f] in
theorem generated.span {u v x : S} (h : generated f u v) (hJ : Ideal S)
    (hm : hJ ≤ maximalIdeal S) (hf : (maximalIdeal R).map f ≤ hJ)
    (hu : u ∈ hJ) (hx : x ∈ hJ) (hr : Relation f v x) :
    hJ = maximalIdeal S := by
  let := f.toAlgebra
  let π := Ideal.Quotient.mk hJ
  have hp (a : S) (ha : a ∈ Algebra.adjoin R ({u,v} : Set S)) :
      ∃ P : Polynomial R, π a = π (P.eval₂ f v) := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases (show a = u ∨ a = v from ha) with rfl | rfl
      · exact ⟨0,by rw [Polynomial.eval₂_zero,map_zero];exact Ideal.Quotient.eq_zero_iff_mem.mpr hu⟩
      · exact ⟨Polynomial.X,by rw [Polynomial.eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C r,by rw [Polynomial.eval₂_C];rfl⟩
    | add _ _ _ _ hi hj =>
      obtain ⟨P,hP⟩ := hi
      obtain ⟨Q,hQ⟩ := hj
      exact ⟨P+Q,by rw [Polynomial.eval₂_add,map_add,map_add,hP,hQ]⟩
    | mul _ _ _ _ hi hj =>
      obtain ⟨P,hP⟩ := hi
      obtain ⟨Q,hQ⟩ := hj
      exact ⟨P*Q,by rw [Polynomial.eval₂_mul,map_mul,map_mul,hP,hQ]⟩
  refine le_antisymm hm (fun z hz => ?_)
  obtain ⟨d,_,hd,he⟩ := h z
  obtain ⟨P,hP⟩ := hp _ he
  have hr' := hr.2 hJ hf hx P
    ((maximalIdeal S).sub_mem (Ideal.mul_mem_right _ _ hz) (hm (Ideal.Quotient.eq.mp hP)) |>
      fun hz => by rwa [sub_sub_cancel] at hz)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π z = 0
  apply (hd.map π).mul_right_cancel
  rw [zero_mul,← map_mul,hP]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hr'

end BCHM.Comparison.FanBlowup
end
end

