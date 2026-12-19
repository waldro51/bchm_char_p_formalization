module

public import BCHM.Session2.WallBoundBelow
import BCHM.Session2.WallFixed
import BCHM.Session2.Sections
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! With a fixed wall, multiply each corrected section by arbitrary
further powers of its old coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint.Coordinates
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y}

theorem varyBelow [IsAlgClosed k] (A : Coordinates G T ν)
    (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hc : Retained C) (hg : G.Valid)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) (hn : 0 < n) :
    WallCompare.Lower μ σ A.e (C.h • wall F U.E i+n • L)
      (C.h • A.U.Zᵢ.divisor+n • A.H) := by
  intro x
  obtain ⟨l,e,s,t,hl',hs,ht,hpow⟩ := allPowers hc G hg (A.U.π x)
  have hs' := (map_ne_zero A.U.ι).mpr hs.1
  have ht' := (map_ne_zero A.U.ι).mpr ht
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let v := F.v i.castSucc
  let q : ℕ := if x ∈ A.U.U₀ then 0 else 1
  let b := 1+q*weight C v
  have hloc : Local (-(l • (A.H+C.h • A.U.Zᵢ.divisor))) x ((A.U.ι s)^b*A.χ^(q*l))⁻¹ := by
    by_cases hx : x ∈ A.U.U₀
    · simpa [b,q,hx] using A.nearZero hs hx C.h
    simpa [b,q,hx,v] using A.nearInfinity pos hg hs hx 1
  have hcorr (a : ℕ) (f : X.F) (hf : f ∈ Sections (a • C.P)) :
      image U D (f^b*character C v^(q*a)) ∈ Sections (a • (L+C.h • wall F U.E i)) := by
    by_cases hx : x ∈ A.U.U₀
    · simpa [b,q,hx] using hl.oldSection T.start tr i C.h hf
    simpa [b,q,hx,v] using corrected T pos tr hl hf 1
  refine ⟨l,e,_,_,hl',mul_ne_zero (pow_ne_zero (b+d) hs') (pow_ne_zero (q*l) (A.chi_ne hg)),
    mul_ne_zero (pow_ne_zero (b+d) ht') (pow_ne_zero (q*e) (A.chi_ne hg)),?_,fun r => ?_⟩
  · have h := localMul hloc (localPow (A.pullInverse hs) d)
    rw [inv_pow,← mul_inv] at h
    rw [pow_add,mul_right_comm]
    convert h using 1
    rw [succ_nsmul,smul_add,smul_add,smul_add,smul_comm l d,smul_neg]
    abel
  obtain ⟨f,hf,hr⟩ := hpow r
  let g := f^(b+d) * character C v^(q*(r*l+e))
  have hres : RestrictsFunction ν.ι (p.pull g)
      ((A.ι (s^r*t))^(b+d) * (A.e.symm A.χ)^(q*(r*l+e))) := by
    unfold g
    rw [map_mul,map_pow,map_pow]
    exact restrictMul (restrictPow (A.res hr) _) (restrictPow (A.chi_res hg) _)
  refine ⟨image U D g,_,?_,hσ _ _ hres,?_⟩
  · intro y
    have ho : image U D f ∈ Sections ((r*l+e) • L) := by
      simpa using hl.oldSection T.start tr i 0 hf
    have h := localMul (hcorr _ f hf y) (localPow (ho y) d)
    unfold g
    rw [pow_add,mul_right_comm,map_mul _ (f^b * _),map_pow]
    convert h using 1
    rw [succ_nsmul,smul_add,smul_add,smul_add,smul_comm (r*l+e) d]
    abel
  rw [map_mul,map_pow,map_pow,RingEquiv.apply_symm_apply,A.coeff,map_mul,map_pow,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,
    show q*(r*l+e) = q*l*r+q*e by ring,pow_add,Nat.mul_comm r (b+d)]
  ring

end BCHM.Comparison.WallChart.Joint.Coordinates
end
