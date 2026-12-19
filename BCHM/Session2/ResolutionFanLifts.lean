module

public import BCHM.Session2.ResolutionFanFibres
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Basic

/-! Two charts with the same ratios inside a common field.
The nonvanishing of a polynomial denominator persists by
transcendence of the residue in the second chart. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {R S T K : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [CommRing T] [IsLocalRing T] [Field K] {f : R →+* S} {g : R →+* T}
    [IsLocalHom f] [IsLocalHom g] {u v : S} {a b : T}

theorem generated.inclusion (h : generated f u v) (hu : u ∈ maximalIdeal S) (ha : a ∈ maximalIdeal T)
    (hb : Free g b) (i : S →+* K) (j : T →+* K)
    (hf : ∀ r, i (f r) = j (g r)) (hu' : i u = j a) (hv' : i v = j b) :
    ∀ z : S, ∃ z' : T, i z = j z' := by
  let := f.toAlgebra
  let := (ResidueField.map f).toAlgebra
  let := (ResidueField.map g).toAlgebra
  have lift (x : S) (hx : x ∈ Algebra.adjoin R ({u,v} : Set S)) :
      ∃ y : T, i x = j y ∧ ∃ P : Polynomial (ResidueField R),
        residue S x = Polynomial.aeval (residue S v) P ∧
        residue T y = Polynomial.aeval (residue T b) P := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases (show x = u ∨ x = v from hx) with rfl|rfl
      · exact ⟨a,hu',0,by rw [map_zero];exact (residue_eq_zero_iff _).mpr hu,
          by rw [map_zero];exact (residue_eq_zero_iff _).mpr ha⟩
      · exact ⟨b,hv',Polynomial.X,by rw [Polynomial.aeval_X],by rw [Polynomial.aeval_X]⟩
    | algebraMap r =>
      exact ⟨g r,hf r,Polynomial.C (residue R r),
        by rw [Polynomial.aeval_C];rfl,by rw [Polynomial.aeval_C];rfl⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨x',hx,P,hP,hP'⟩ := h₁
      obtain ⟨y',hy,Q,hQ,hQ'⟩ := h₂
      exact ⟨x'+y',by rw [map_add,map_add,hx,hy],P+Q,
        by rw [map_add,map_add,hP,hQ],by rw [map_add,map_add,hP',hQ']⟩
    | mul x y _ _ h₁ h₂ =>
      obtain ⟨x',hx,P,hP,hP'⟩ := h₁
      obtain ⟨y',hy,Q,hQ,hQ'⟩ := h₂
      exact ⟨x'*y',by rw [map_mul,map_mul,hx,hy],P*Q,
        by rw [map_mul,map_mul,hP,hQ],by rw [map_mul,map_mul,hP',hQ']⟩
  intro z
  obtain ⟨d,hd,hd',hz⟩ := h z
  obtain ⟨z',hz',_⟩ := lift _ hz
  obtain ⟨t,ht,P,hP,hP'⟩ := lift d hd
  have hu : IsUnit t := by
    by_contra hn
    have he : P = 0 := transcendental_iff_injective.mp hb (by
      rw [map_zero,← hP'];exact (residue_eq_zero_iff _).mpr hn)
    rw [he,map_zero,residue_eq_zero_iff] at hP
    exact hP hd'
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨z'*c,by rw [map_mul,← hz',map_mul,ht,mul_assoc,← map_mul,hc,map_one,mul_one]⟩

end BCHM.Comparison.FanBlowup
end
end

