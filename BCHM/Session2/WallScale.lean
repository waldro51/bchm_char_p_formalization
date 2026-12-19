module

public import BCHM.Session2.WallIndex
import BCHM.Comparison
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Joint
import BCHM.Session2.LocalOrders
import BCHM.Session2.PencilTerm
import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Clearing the two axial poles and reading the individual terms of a
wall section on the affine bundle chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

abbrev twist (G : Cut C) (F : Fan r) (o : Fin r) : Divisor G.G :=
  (F.v o.castSucc).2 • G.H - (F.v o.castSucc).1 • G.Q

structure Coordinates (G : Cut C) (T : Joint C R p o) (ν : Normalization (R.E o.castSucc) Y)
    extends Root G T ν where
  U : Bundle (twist G F o)
  H : Divisor U.T
  pol : Restriction U.π G.H H
  e : Y.F ≃+* U.T.F
  var : e t = U.ζ
  coeff : ∀ c, e (ι c) = U.ι c

theorem clear {f : X.F} {n : ℤ} (hf : f ≠ 0)
    (h : ∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f:ℝ) + (n • C.P) P) :
    ∃ l m : ℕ, f*(C.t^l*C.u^m) ∈ Sections (Weight C (n+l) m) := by
  obtain ⟨l,hl⟩ := exists_nat_ge (-((ord D.S f : ℝ) + (n • C.P) D.S))
  obtain ⟨m,hm⟩ := exists_nat_ge (-((ord D.A f : ℝ) + (n • C.P) D.A))
  refine ⟨l,m,fun _ => .inr fun P _ => ?_⟩
  have hp : 0 ≤ (ord P f:ℝ) + (n • C.P) P + l * D.S.divisor P + m * D.A.divisor P := by
    by_cases hS : P = D.S
    · rw [hS]
      exact add_nonneg (by simpa [Prime.divisor] using (neg_le_iff_add_nonneg'.mp hl))
        (mul_nonneg (Nat.cast_nonneg _) (by simp [Prime.divisor,Finsupp.single_apply];split <;> simp))
    have hs : D.S.divisor P = 0 := by simp [Prime.divisor,Ne.symm hS]
    rw [hs,mul_zero,add_zero]
    by_cases hA : P = D.A
    · rw [hA]
      simpa [Prime.divisor] using (neg_le_iff_add_nonneg'.mp hm)
    rw [show D.A.divisor P = 0 by simp [Prime.divisor,Ne.symm hA],mul_zero,add_zero]
    exact h P hS hA
  have ht := C.divt.2 P
  have hu := C.divu.2 P
  rw [Finsupp.sub_apply] at ht hu
  rw [Weight,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,zsmul_eq_mul,zsmul_eq_mul,
    ord,Scheme.ord_mul hf (mul_ne_zero (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1)),
    Scheme.ord_mul (pow_ne_zero _ C.divt.1) (pow_ne_zero _ C.divu.1),Scheme.ord_pow,Scheme.ord_pow]
  push_cast
  unfold ord at ht hu hp
  rw [← ht,← hu]
  rw [Finsupp.smul_apply,zsmul_eq_mul] at hp
  linarith

theorem restrictionInt {M : Divisor X} {N : Divisor Y} {π : Y.S ⟶ X.S}
    (h : Restriction π M N) (n : ℤ) : Restriction π (n • M) (n • N) := by
  cases n with
  | ofNat n => simpa using restrictionNat h n
  | negSucc n => simpa only [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg_smul,natCast_zsmul,zero_smul,zero_sub] using restrictionSub (restrictionNat h 0) (restrictionNat h (n+1))

namespace Coordinates
variable (L : Coordinates G T ν)

theorem localTerm {n : ℤ} {s : G.G.F} {z : ℕ} {x : L.U.T.S} (hx : x ∈ L.U.U₀)
    (hs : s ∈ Sections (n • G.H + z • twist G F o)) :
    Local (n • L.H) x (L.U.ι s * L.U.ζ^z) := by
  obtain ⟨N,hn,hζ⟩ := L.U.divisor
  have h := L.U.pullLocal G.normal (L.U.sumRest (restrictionInt L.pol n) (restrictionNat hn z))
    (y := x) (hs _)
  have hz : Local (-N) x L.U.ζ := by
    refine .inr fun Q hQ => ?_
    have hne : L.U.Zᵢ ≠ Q := by
      intro e
      have hmem : x ∈ L.U.Zᵢ.locus := by rw [e];exact specializes_iff_mem_closure.mp hQ
      rw [L.U.axes.2] at hmem
      exact hmem hx
    have he := hζ.2 Q
    simp only [Finsupp.add_apply,Finsupp.sub_apply] at he
    rw [← he,Finsupp.neg_apply,show L.U.Zᵢ.divisor Q = 0 by simp [Prime.divisor,hne]]
    have : 0 ≤ L.U.Z₀.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> simp
    linarith
  simpa only [smul_neg,add_neg_cancel_right] using localMul h (localPow hz z)

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
