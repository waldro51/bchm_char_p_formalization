module

public import BCHM.Session2.WallOrderTest
public import BCHM.Session2.WallPower
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Old sections corrected by a character give global sections reaching
the far endpoint of the allowed interval of exponents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y} {L : Divisor U.Y}

theorem corrected (T : Joint C R p i) (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (tr : Tracks R U)
    (hl : OldFrame C U L) {l : ℕ} {f : X.F} (hf : f ∈ Sections (l • C.P)) (n : ℕ) :
    image U D (f^(1+n*weight C (F.v i.castSucc)) *
      character C (F.v i.castSucc)^(n*l)) ∈ Sections (l • (L+(n*C.h) • wall F U.E i)) := by
  let v := F.v i.castSucc
  let b := 1+n*weight C v
  let a := character C v
  have ha := character_ne C v
  by_cases hz : f = 0
  · exact fun _ => .inl (by rw [hz,zero_pow (by omega : 1+n*weight C (F.v i.castSucc) ≠ 0),
      zero_mul,map_zero])
  apply (hl.systemTest T.start tr i (n*C.h) l
    (mul_ne_zero (pow_ne_zero b hz) (pow_ne_zero (n*l) ha))).mpr
  constructor
  · intro P hs hA
    have h := sectionAtPrime hf hz P
    have h' := characterOld C v pos P hs hA
    rw [ord,Scheme.ord_mul (pow_ne_zero b hz) (pow_ne_zero (n*l) ha),Scheme.ord_pow,Scheme.ord_pow]
    rw [Finsupp.smul_apply,nsmul_eq_mul] at h ⊢
    unfold ord at h h'
    push_cast
    rw [h']
    unfold b
    push_cast
    convert mul_nonneg (show (0 : ℝ) ≤ 1+n*(weight C v:ℝ) by positivity) h using 1
    ring
  intro j
  have h : (0 : ℝ) ≤ (ord (R.E j) (p.pull f):ℝ) := by
    exact_mod_cast T.start.oldNonnegative hf j
  have he := characterLabel T j
  rw [map_mul,map_pow,map_pow,ord,Scheme.ord_mul (pow_ne_zero b ((map_ne_zero _).mpr hz))
      (pow_ne_zero (n*l) ((map_ne_zero _).mpr ha)),Scheme.ord_pow,Scheme.ord_pow]
  unfold ord at he h
  rw [he]
  push_cast
  have h' := mul_nonneg (show (0 : ℝ) ≤ (l:ℝ)*n*C.h by positivity) (wallBound U i j)
  convert add_nonneg (mul_nonneg (Nat.cast_nonneg b) h) h' using 1
  ring

namespace Coordinates
variable (A : Coordinates G T ν)

def χ : A.U.T.F := A.U.ζ^C.h * A.U.ι G.z ^ (F.v i.castSucc).1

theorem chi_ne (hg : G.Valid) : A.χ ≠ 0 := by
  obtain ⟨_,_,h⟩ := A.U.divisor
  exact mul_ne_zero (pow_ne_zero _ h.1)
    (pow_ne_zero _ ((map_ne_zero _).mpr hg.2.2.2.2.2.1.1))

theorem chi_res (hg : G.Valid) :
    RestrictsFunction ν.ι (p.pull (character C (F.v i.castSucc))) (A.e.symm A.χ) := by
  rw [character,map_mul,map_pow,map_pow]
  have h := restrictMul (restrictPow A.root C.h) (restrictPow (A.res hg.2.2.2.2.1)
    (F.v i.castSucc).1)
  change RestrictsFunction ν.ι ((variableOn T)^C.h * (p.pull C.z)^(F.v i.castSucc).1) _
  convert h using 1
  apply A.e.injective
  rw [RingEquiv.apply_symm_apply,map_mul,map_pow,map_pow,A.var,A.coeff]
  rfl

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
