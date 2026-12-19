module

public import BCHM.Session2.WallInverse
import BCHM.Session2.WallFixed
import BCHM.Session2.PencilTranscendence
import Mathlib.Tactic.Abel
import BCHM.Session2.WallPolar
import BCHM.Session2.Primitive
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

/-! The monomial obtained from an old section is regular on the wall chart and has the prescribed leading term. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}


def character (C : Crossing D) (v : Ray) : X.F :=
  (C.u^v.1 / C.t^v.2)^C.h * C.z^v.1

theorem character_ne (C : Crossing D) (v : Ray) : character C v ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ C.divu.1) (pow_ne_zero _ C.divt.1)))
    (pow_ne_zero _ C.divz.1)

theorem characterOld (C : Crossing D) (v : Ray) (pos : 0 ≤ slope D.ρ v) (P : Prime X)
    (hs : P ≠ D.S) (ha : P ≠ D.A) :
    (ord P (character C v):ℝ) = (weight C v : ℝ) * C.P P := by
  have ht := C.divt.2 P
  have hu := C.divu.2 P
  have hz := C.divz.2 P
  rw [Finsupp.sub_apply,show D.S.divisor P = 0 by simp [Prime.divisor,Ne.symm hs]] at ht
  rw [Finsupp.sub_apply,show D.A.divisor P = 0 by simp [Prime.divisor,Ne.symm ha]] at hu
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,zsmul_eq_mul] at hz
  rw [character,ord,Scheme.ord_mul (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ C.divu.1)
      (pow_ne_zero _ C.divt.1))) (pow_ne_zero _ C.divz.1),Scheme.ord_pow,Scheme.ord_pow,
    Scheme.ord_div _ (pow_ne_zero _ C.divu.1) (pow_ne_zero _ C.divt.1),Scheme.ord_pow,Scheme.ord_pow,
    weight_real C v pos]
  unfold ord at ht hu hz
  push_cast
  rw [← ht,← hu,← hz]
  ring

theorem characterLabel (T : Joint C R p o) (i : Fin (r+1)) :
    ord (R.E i) (p.pull (character C (F.v o.castSucc))) =
      (C.h:ℤ)*det (F.v o.castSucc) (F.v i) := by
  have ht := T.start.firstValue i
  have hu := T.start.secondValue i
  have hz := T.start.thirdValue i
  rw [character,map_mul,map_pow,map_pow,map_div₀,map_pow,map_pow,ord,
    Scheme.ord_mul (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1))
      (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))))
      (pow_ne_zero _ ((map_ne_zero _).mpr C.divz.1)),Scheme.ord_pow,Scheme.ord_pow,
    Scheme.ord_div _ (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1))
      (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1)),Scheme.ord_pow,Scheme.ord_pow]
  unfold ord at ht hu hz
  rw [ht,hu,hz,det]
  ring

def Regular (T : Joint C R p o) (f : X.F) : Prop :=
  (∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ ord P f) ∧
    0 ≤ ord (R.E o.castSucc) (p.pull f) ∧ 0 ≤ ord (R.E o.succ) (p.pull f)

namespace Coordinates
variable (L : Coordinates G T ν)

theorem realize (pos : 0 ≤ slope D.ρ (F.v o.castSucc)) (hg : G.Valid)
    {m : ℕ} {s : G.G.F} {f : X.F} (hf : f ∈ Sections (m • C.P)) (hs : G.reduces f s)
    (hs₀ : s ≠ 0) :
    ∃ g : X.F, Regular T g ∧ RestrictsFunction ν.ι (p.pull g) (L.e.symm (L.leading m s)) := by
  let v := F.v o.castSucc
  let d := weight C v
  let a := character C v
  have ha := character_ne C v
  have hf₀ : f ≠ 0 := by
    intro he
    apply hs₀
    apply L.ι.injective
    rw [map_zero]
    have h := L.res hs
    rw [he,map_zero] at h
    exact restrictUnique h ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  have hf' := (map_ne_zero p.pull).mpr hf₀
  have ha' := (map_ne_zero p.pull).mpr ha
  have hr : Reg T.y (p.pull f) := (Primitive.residue p T.base hs).1
  refine ⟨f^d*a^m,⟨fun P hP hP' => ?_,?_,?_⟩,?_⟩
  · have h := sectionAtPrime hf hf₀ P
    rw [Finsupp.smul_apply,nsmul_eq_mul] at h
    have hp := characterOld C v pos P hP hP'
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hf₀) (pow_ne_zero _ ha),Scheme.ord_pow,Scheme.ord_pow]
    have he : 0 ≤ (d:ℝ)*(ord P f:ℝ)+(m:ℝ)*(ord P a:ℝ) := by
      rw [show (ord P a:ℝ) = _ from hp]
      unfold d
      convert mul_nonneg (Nat.cast_nonneg (weight C v) (α := ℝ)) h using 1
      ring
    unfold ord at he
    exact_mod_cast he
  · rw [map_mul,map_pow,map_pow,ord,Scheme.ord_mul (pow_ne_zero _ hf') (pow_ne_zero _ ha'),
      Scheme.ord_pow,Scheme.ord_pow]
    have he : ord (R.E o.castSucc) (p.pull a) = 0 := by rw [characterLabel T,det];ring
    unfold ord at he
    rw [he,mul_zero,add_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (nonnegative hr T.left)
  · rw [map_mul,map_pow,map_pow,ord,Scheme.ord_mul (pow_ne_zero _ hf') (pow_ne_zero _ ha'),
      Scheme.ord_pow,Scheme.ord_pow]
    have he : ord (R.E o.succ) (p.pull a) = C.h := by rw [characterLabel T,F.regular,mul_one]
    unfold ord at he
    rw [he]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (nonnegative hr T.right))
      (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have hu : RestrictsFunction ν.ι (p.pull a) (L.t^C.h * L.ι G.z ^ v.1) := by
    unfold a character
    rw [map_mul,map_pow,map_pow]
    exact restrictMul (restrictPow L.root _) (restrictPow (L.res hg.2.2.2.2.1) _)
  rw [map_mul,map_pow,map_pow]
  have h := restrictMul (restrictPow (L.res hs) d) (restrictPow hu m)
  convert h using 1
  apply L.e.injective
  rw [RingEquiv.apply_symm_apply,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,
    L.coeff,L.var,L.coeff]
  rfl

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
