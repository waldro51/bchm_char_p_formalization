module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clear the parameter denominators simultaneously at the generic
point and at a specialization. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.NR.Projection
variable {k R E : Type u} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]

private theorem scaledCoefficients (S : Submodule k R) (p : R[X])
    (hp : ∀ i, p.coeff i ∈ S) (b : k[X]) (i : ℕ) :
    ((b.map (algebraMap k R)) * p).coeff i ∈ S := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro a _
  rw [coeff_map,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hp _)

private theorem coefficientEvaluation (α : R →ₐ[k] E) (y : E) (b : k[X]) :
    eval₂ α.toRingHom y (b.map (algebraMap k R)) = aeval y b := by
  rw [eval₂_map,show α.toRingHom.comp (algebraMap k R) = algebraMap k E from
    RingHom.ext α.commutes]
  rfl

theorem clearCoefficients (S : Submodule k R) (α β : R →ₐ[k] E) (y : E)
    {x : E × E}
    (hx : x ∈ Submodule.span (IntermediateField.adjoin k {y}) ((α.prod β) '' (S : Set R))) :
    ∃ (p : R[X]) (b : k[X]), (∀ i, p.coeff i ∈ S) ∧ aeval y b ≠ 0 ∧
      eval₂ α.toRingHom y p = aeval y b * x.1 ∧ eval₂ β.toRingHom y p = aeval y b * x.2 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,hr,rfl⟩ := hz
    refine ⟨C r,1,fun i => ?_,by simp,by simp,by simp⟩
    rw [coeff_C]
    split
    · exact hr
    exact S.zero_mem
  | zero => exact ⟨0,1,by simp,by simp,by simp,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨p,b,hp,hb,h₁,h₂⟩ := hu
    obtain ⟨q,c,hq,hc,h₃,h₄⟩ := hv
    refine ⟨c.map (algebraMap k R) * p + b.map (algebraMap k R) * q, b*c,fun i => ?_,
      by rw [map_mul]; exact mul_ne_zero hb hc,?_,?_⟩
    · rw [coeff_add]
      exact S.add_mem (scaledCoefficients S p hp _ _) (scaledCoefficients S q hq _ _)
    · rw [eval₂_add,eval₂_mul,eval₂_mul,coefficientEvaluation,coefficientEvaluation,h₁,h₃,
        map_mul,Prod.fst_add]
      ring
    · rw [eval₂_add,eval₂_mul,eval₂_mul,coefficientEvaluation,coefficientEvaluation,h₂,h₄,
        map_mul,Prod.snd_add]
      ring
  | smul c u _ hu =>
    obtain ⟨p,b,hp,hb,h₁,h₂⟩ := hu
    obtain ⟨r,s,he,hs⟩ : ∃ r s : k[X], c.val = aeval y r / aeval y s ∧ aeval y s ≠ 0 := by
      obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) _).mp c.property
      by_cases hs : aeval y s = 0
      · exact ⟨0,1,by simp [he,hs],by simp⟩
      exact ⟨r,s,he,hs⟩
    refine ⟨r.map (algebraMap k R) * p,s*b,scaledCoefficients S p hp _,
      by rw [map_mul]; exact mul_ne_zero hs hb,?_,?_⟩
    · change _ = _ * (c.val * u.1)
      rw [eval₂_mul,coefficientEvaluation,h₁,map_mul,he]
      field_simp
    · change _ = _ * (c.val * u.2)
      rw [eval₂_mul,coefficientEvaluation,h₂,map_mul,he]
      field_simp

end BCHM.NR.Projection
end
