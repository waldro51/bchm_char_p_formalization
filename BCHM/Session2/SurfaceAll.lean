module
public import BCHM.Session2.SurfaceComparison
public import BCHM.Session2.AdjunctionTame
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Linarith

/-! Complete the branchwise comparison using the finite projection
argument in characteristic zero and trace in positive characteristic. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Surface
open Adjunction
variable {k : Type u} [Field k] {X S : Variety k} {L : Prime X} {n : ℕ}
  {ν : Normalization L S} {x : X.S} {G Θ : Divisor S} {D : Divisor X}

variable [IsAlgClosed k]

theorem canonicalAll (hn : IsNormal X.S)
    (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n)
    (hr : Residue ν K R) (x : X.S) (hc : Order.coheight x = 2) (hl : x ∈ L.locus) :
    FibreSections ν R.K x ⊆ LocalImage ν (K.K+L.divisor) x := by
  obtain ⟨p,hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | rfl
  · exact canonical h hn ν K R hr x hc hl
  · have : CharZero k := CharP.charP_to_charZero k
    exact Adjunction.Tame.canonicalResidue hn ν K R hr x hc hl

theorem lowerZero [CharZero k] (hn : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame S n) (B : Divisor X) (hB : Adjoins ν K R B Θ)
    (hc : Order.coheight x = 2) (hl : x ∈ L.locus) (hd : D L = 0)
    (hg : Restriction ν.ι D G) (hf : FractionBound D B) :
    FibreSections ν (RoundUp (G-Θ)) x ⊆ LocalImage ν D x := by
  intro z hz
  by_cases he : z = 0
  · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (ν.ι.stalkMap _).hom).trans he.symm⟩
  have hL := specializes_iff_mem_closure.mpr hl
  by_cases hq : ∃ Q : Prime S, ν.ι Q.val = x
  · obtain ⟨P,rfl⟩ := hq
    have h := (LocalRestriction.ofRational ν hn P hg).sub
      (LocalRestriction.ofRational ν hn P hB.2.2.2)
    refine Adjunction.Tame.surfaceLift ν hn K R hB.1 _ hc hL B D _ h hf z (fun Q hQ => ?_) hd
    have ht := (hz Q.val hQ).resolve_left he Q (specializes_refl _)
    rw [RoundUp,Finsupp.mapRange_apply] at ht
    have hr := Int.ceil_lt_add_one ((G-Θ) Q)
    simp only [Finsupp.sub_apply,Finsupp.add_apply] at ht hr ⊢
    linarith only [ht,hr]
  obtain ⟨_,_,h⟩ := localConductor ν hn x hc hL D hd
  exact h z he (fun Q hQ => (hq ⟨Q,hQ⟩).elim)

theorem localSurfaceAll (hX : IsNormal X.S)
    (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n) (B : Divisor X) (Θ : Divisor S)
    (hB : Adjoins ν K R B Θ) (x : X.S) (hx : Order.coheight x = 2) (hL : x ∈ L.locus)
    (D : Divisor X) (G : Divisor S) (hD : D L = 0) (hd : Restriction ν.ι D G)
    (hfrac : FractionBound D B) :
    FibreSections ν (RoundUp (G - Θ)) x ⊆ LocalImage ν D x ∧
    LocalImage ν D x ⊆ FibreSections ν G x ∧
    (∀ P : Prime S, ν.ι P.val = x → G P - (⌊G P⌋ : ℝ) ≤ Θ P) ∧
    ((∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) →
      FibreSections ν (RoundUp (G - Θ)) x = LocalImage ν D x ∧
      LocalImage ν D x = FibreSections ν G x ∧
      LocalImage ν 0 x = FibreSections ν 0 x) := by
  obtain ⟨p,hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with h | rfl
  · exact localSurfacePositive h hX ν K R B Θ hB x hx hL D G hD hd hfrac
  have : CharZero k := CharP.charP_to_charZero k
  have hi := upper hX hx hd
  have lo := lowerZero hX K R B hB hx hL hD hd hfrac
  refine ⟨lo,hi,fraction hx lo hi,fun ht => ?_⟩
  have hl := lowerZero hX K R B hB hx hL rfl (restrictZero ν)
    (fun Q => by simpa using hB.2.2.1 Q)
  have he := equalities hx lo hi (fun Q hQ => (ht Q hQ).2)
  exact ⟨he.1,he.2,(equalities hx hl (upper hX hx (restrictZero ν))
    (fun Q hQ => (ht Q hQ).2)).2⟩

end BCHM.Comparison.Surface
end
