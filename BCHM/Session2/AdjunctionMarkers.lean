module
public import BCHM.Session2.AdjunctionPeriod
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The marked weights are actual integral orders on the branch.
Any prime meeting the centre has positive weight. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {Q : Prime Y} {n m : ℕ}

theorem markPositive (hx : IsNormal X.S) (hm : 0 < m) (R : Prime X)
    {t : X.F} {s : Y.F} (ht : LocalEquation (m • R.divisor) (ν.ι Q.val) t)
    (hr : RestrictsFunction ν.ι t s) (hs : s ≠ 0) :
    0 ≤ ord Q s ∧ (ν.ι Q.val ∈ R.locus → 0 < ord Q s) := by
  obtain ⟨V,hV,ht0,he⟩ := ht
  have h₀ : Local 0 (ν.ι Q.val) t := by
    refine .inr (fun T hT => ?_)
    rw [Finsupp.zero_apply,add_zero,← he T (hT.mem_open V.isOpen hV)]
    exact (show 0 ≤ m • R.divisor from nsmul_nonneg (primeEffective R) m) T
  have h := imageZero hx (Q := Q) (ν := ν) ⟨t,h₀,hr⟩ hs
  refine ⟨h,fun hR => h.lt_of_ne (fun hn => ?_)⟩
  obtain ⟨u,hu,hu'⟩ := unitOfImage hx h₀ hr hs hn.symm
  have hR' := specializes_iff_mem_closure.mpr hR
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := R.val)
    (hu.map (X.S.presheaf.stalkSpecializes hR').hom)
  rw [Session3.compatibleGerm R hR',hu'] at ho
  have he' := he R (hR'.mem_open V.isOpen hV)
  simp [Prime.divisor,ord,ho,nsmul_eq_mul,hm.ne'] at he'

theorem markedFormula [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (hx : IsNormal X.S) (ν : Normalization P Y) (K : Frame X (n+1))
    (R : Frame Y n) (hr : Residue ν K R) (Q : Prime Y)
    (hc : Order.coheight (ν.ι Q.val) = 2) (B : Divisor X) (hb : 0 ≤ B) (hB : B P = 0)
    (Θ : Divisor Y) (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ))
    (hΘ : Θ Q < 1) :
    ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
      Θ Q = 1 - (1 - ∑ T ∈ B.support, (l T : ℝ) * B T) / m ∧
      ∀ T ∈ B.support, ν.ι Q.val ∈ T.locus → 0 < l T := by
  obtain ⟨m,hm,⟨G,hG,hGQ⟩,he⟩ := period p hx ν K R hr Q hc B hb Θ h hΘ
  have mark (T : Prime X) : ∃ (D : Divisor Y) (l : ℕ), T ∈ B.support →
      LocalRestriction ν (ν.ι Q.val) (m • T.divisor) D ∧ D Q = l ∧
      (ν.ι Q.val ∈ T.locus → 0 < l) := by
    by_cases hT : T ∈ B.support
    · have hn : T ≠ P := fun h => Finsupp.mem_support_iff.mp hT (h.symm ▸ hB)
      obtain ⟨t,s,ht,ht',hs⟩ := he _ (primeIntegral T) (by simp [Prime.divisor,hn])
      obtain ⟨D,hD,_⟩ := principalExists s hs
      obtain ⟨h₀,h₁⟩ := markPositive hx hm T ht ht' hs
      exact ⟨D,(ord Q s).toNat,fun _ => ⟨.localEquation ht ht' hD,
        by rw [hD.2];exact_mod_cast (Int.toNat_of_nonneg h₀).symm,
        fun h => by have := h₁ h; omega⟩⟩
    exact ⟨0,0,fun h => (hT h).elim⟩
  choose D l hl using mark
  refine ⟨m,l,hm,?_,fun T hT => (hl T hT).2.2⟩
  have hv := hG.add (LocalRestriction.marked m B D (fun T hT => (hl T hT).1))
  rw [← smul_add] at hv
  have hq := (h.nsmul m).unique hx Q hv
  rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,Finsupp.add_apply,hGQ,
    Finsupp.finsetSum_apply] at hq
  have hsum : (∑ T ∈ B.support, (B T • D T) Q) =
      ∑ T ∈ B.support, (l T : ℝ) * B T :=
    Finset.sum_congr rfl fun T hT => by
      rw [Finsupp.smul_apply,smul_eq_mul,(hl T hT).2.1,mul_comm]
  rw [hsum] at hq
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linarith only [hq]

end BCHM.Adjunction.Duality
end
