module

public import BCHM.Session4.QuotientFrame
public import BCHM.Session4.Lengths
public import BCHM.Session5.Relative
public import BCHM.Session5.TwistDescent
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {Y W U : Variety k} {v : Y.S ⟶ U.S}
    {g : W.S ⟶ Y.S} {P : Divisor Y} {L G : Divisor W}

/-- Absorb the principal divisor into the rational trivialization on the
source and retain the actual multiple of the divisor downstairs. -/
theorem QPull.exact (hg : QPull g G P) :
    ∃ n : ℕ, 0 < n ∧ RestrictsCartier g (n • P) (n • G) := by
  obtain ⟨n,D,hn,hD,u,hu⟩ := hg
  have h' : RestrictsCartier g 0 (n • G - D) := by
    refine ⟨(restrict_zero g).1,cartierPrincipal hu,1,u,
      ⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,hu.1,
      fun Q => ⟨1,1,⟨⊤,trivial,one_ne_zero,by simp [ord]⟩,⟨1,by simp,map_one _⟩,
        one_ne_zero,by rw [mul_one,hu.2]⟩⟩
  exact ⟨n,hn,by simpa using restrict_add h' hD⟩

theorem QPull.ofExact {n : ℕ} (hn : 0 < n) (he : RestrictsCartier g (n • P) (n • G)) :
    QPull g G P :=
  ⟨n,n • G,hn,he,1,by rw [sub_self]; exact ⟨one_ne_zero,fun _ => by simp [ord]⟩⟩

/-- Absorb the relative correction into a linearly equivalent quotient class. -/
theorem twistQuotient (hc : Contraction g) (hg : QPull g G P) (hr : QRel (g ≫ v) L G) :
    ∃ Q : Divisor Y, QCartier Q ∧ RelLinEq v Q P ∧ QPull g L Q := by
  obtain ⟨m,hm,hg'⟩ := hg.exact
  obtain ⟨n,hpos,ht⟩ := qRelIffTwist.mp hr
  obtain ⟨H,hH,hH'⟩ := Session5.descendTwist g v hc.2.2.1 ht
  let Q := P + (n : ℝ)⁻¹ • H
  have hclear : (m*n) • Q = n • (m • P) + m • H := by
    have hH0 : n • ((n : ℝ)⁻¹ • H) = H := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hpos.ne')]
    dsimp only [Q]
    rw [smul_add,mul_smul,mul_smul,
      smul_comm m n P,hH0]
  have hres : RestrictsCartier g ((m*n) • Q) ((m*n) • L) := by
    have he := restrict_add (restrict_nat hg' n) (restrict_nat hH' m)
    rw [hclear]
    convert he using 1
    rw [mul_smul,smul_comm n m G,smul_sub,smul_sub]
    abel
  have hq : QCartier Q := ⟨m*n,Nat.mul_pos hm hpos,hres.1⟩
  have heq : RelLinEq v Q P := by
    have he := ((RelLinEq.refl v P).add ((RelLinEq.ofTwist hH).smul (n : ℝ)⁻¹))
    simpa only [smul_zero,add_zero,Q] using he
  exact ⟨Q,hq,heq,QPull.ofExact (Nat.mul_pos hm hpos) hres⟩

/-- Place a relative correction on the quotient itself. The resulting
rational divisor is still nef and big, and the weight is now its pullback
up to absolute rational linear equivalence. -/
theorem adjustQuotient [IsAlgClosed k] (hc : Contraction g) (hv : ProjectiveOver v)
    (hn : Nef v P) (hb : Big v P) (hg : QPull g G P) (hr : QRel (g ≫ v) L G) :
    ∃ P' : Divisor Y, QCartier P' ∧ Nef v P' ∧ Big v P' ∧ QPull g L P' := by
  obtain ⟨Q,hq,heq,hpull⟩ := twistQuotient hc hg hr
  have hy := hc.2.1
  have hnum := numericalOfLinear v hv hy _ _ heq
  refine ⟨Q,hq,?_,bigOfNumerical v hv hy _ _ (numericalOfLinear v hv hy _ _ heq.symm) hb,
    hpull⟩
  refine (nefCurveCriterion v hv hy Q (realOfQ hq)).mpr fun C hC => ?_
  rw [degree_eq hy (realOfQ hq) hn.1 hnum hC]
  exact (nefCurveCriterion v hv hy P hn.1).mp hn C hC

end BCHM.BPF
end
end
