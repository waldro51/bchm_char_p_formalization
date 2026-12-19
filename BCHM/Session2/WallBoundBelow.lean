module

public import BCHM.Session2.WallEndpoint
public import BCHM.Session2.WallBoundAbove
import BCHM.Session2.WallFixed
import BCHM.Session2.WallAffine
import BCHM.Session2.Sections
import Mathlib.Tactic.Ring

/-! The near and far monomials give the reverse order bound on the
comparison bundle, with a single fixed conductor section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint.Coordinates
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y}

theorem boundBelow [IsAlgClosed k] (A : Coordinates G T ν)
    (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hc : Retained C) (hg : G.Valid)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) :
    WallCompare.Lower μ σ A.e (L+(n*C.h) • wall F U.E i)
      (A.H+(n*C.h) • A.U.Zᵢ.divisor) := by
  intro x
  obtain ⟨l,e,s,t,hl',hs,ht,hpow⟩ := allPowers hc G hg (A.U.π x)
  have hs' := (map_ne_zero A.U.ι).mpr hs.1
  have ht' := (map_ne_zero A.U.ι).mpr ht
  by_cases hx : x ∈ A.U.U₀
  · refine ⟨l,e,_,_,hl',hs',ht',A.nearZero hs hx _,fun r => ?_⟩
    obtain ⟨f,hf,hr⟩ := hpow r
    refine ⟨image U D f,_,hl.oldSection T.start tr i _ hf,hσ _ _ (A.res hr),?_⟩
    rw [A.coeff,map_mul,map_pow]
  let v := F.v i.castSucc
  let b := 1+n*weight C v
  refine ⟨l,e,_,_,hl',mul_ne_zero (pow_ne_zero b hs') (pow_ne_zero (n*l) (A.chi_ne hg)),
    mul_ne_zero (pow_ne_zero b ht') (pow_ne_zero (n*e) (A.chi_ne hg)),
    A.nearInfinity pos hg hs hx n,fun r => ?_⟩
  obtain ⟨f,hf,hr⟩ := hpow r
  let g := f^b * character C v^(n*(r*l+e))
  have hres : RestrictsFunction ν.ι (p.pull g)
      ((A.ι (s^r*t))^b * (A.e.symm A.χ)^(n*(r*l+e))) := by
    unfold g
    rw [map_mul,map_pow,map_pow]
    exact restrictMul (restrictPow (A.res hr) _) (restrictPow (A.chi_res hg) _)
  refine ⟨image U D g,_,corrected T pos tr hl hf n,hσ _ _ hres,?_⟩
  rw [map_mul,map_pow,map_pow,RingEquiv.apply_symm_apply,A.coeff,map_mul,map_pow,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    show n*(r*l+e) = n*l*r+n*e by ring,pow_add,Nat.mul_comm r b]
  ring

end BCHM.Comparison.WallChart.Joint.Coordinates
end
