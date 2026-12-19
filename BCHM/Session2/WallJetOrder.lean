module

public import BCHM.Session2.WallSideSource
public import BCHM.Session2.WallJoint
public import BCHM.Session2.WallPolar
import BCHM.Session2.Primitive
import BCHM.Session2.InitialForm
import BCHM.Session2.WallFirst
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session2.Sections
import BCHM.Session3.SmallModel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Two representatives of one side section agree to the order of
that axis along the interior label. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {J : Prime X} {S : Side C J} {B : View R o Y} (T : Joint C R p o)
include T

theorem atJoint {f : X.F} (hr : Reg C.x f) : Reg T.y (p.pull f) := by
  obtain ⟨u,rfl⟩ := hr
  have hs : Reg (p.f T.y) (algebraMap _ X.S.functionField u) := by
    rw [T.base];exact ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := hs
  exact ⟨_,(p.pull_stalk T.y v).trans (congrArg p.pull hv)⟩

theorem fromOld (A : Polar B C) {m : ℕ} {f : X.F} (hf : f ∈ Sections (m • C.P)) :
    B.move D f ∈ Sections (m • A.P) := by
  by_cases hz : f = 0
  · exact fun y => .inl (by rw [hz,map_zero])
  have hr : Reg C.x f := InitialForm.wtReg (C := C) (i := m) (j := 0)
    (by simpa [Weight] using hf)
  have hu := T.atJoint hr
  intro y
  refine .inr fun Q _ => ?_
  rw [Finsupp.smul_apply]
  by_cases hE : B.E = Q
  · rw [← hE,B.leftValue T.start,(A.avoids T.start).1,smul_zero,add_zero]
    exact_mod_cast nonnegative hu T.left
  by_cases hN : B.N = Q
  · rw [← hN,B.rightValue T.start,(A.avoids T.start).2.2.1,smul_zero,add_zero]
    exact_mod_cast nonnegative hu T.right
  obtain ⟨P,hS,hA,hv⟩ := B.oldValue T.start Q hE hN
  rw [hv,(A.old T.start hE hN hS hA hv).1]
  have h := sectionAtPrime hf hz P
  rwa [Finsupp.smul_apply] at h

theorem divided {u t : X.F} {M : Divisor X} (hm : C.x ∉ support M)
    (ht : Principal (J.divisor-M) t) (hu : Reg C.x u)
    (hu' : 1 ≤ ord J u) (hz : u ≠ 0) :
    ord (R.E o.castSucc) (p.pull t) ≤ ord (R.E o.castSucc) (p.pull u) := by
  have h := D.dlt.1.2.1.1
  have hr : Reg C.x (u/t) := by
    apply regOfLocal h
    refine .inr fun Q hQ => ?_
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_div _ hz ht.1,Int.cast_sub]
    have he := ht.2 Q
    rw [Finsupp.sub_apply,avoidsAt hm hQ,sub_zero] at he
    unfold ord at he
    rw [← he]
    by_cases h : J = Q
    · rw [← h,show J.divisor J = 1 by simp [Prime.divisor]]
      apply sub_nonneg.mpr
      exact_mod_cast hu'
    rw [show J.divisor Q = 0 by simp [Prime.divisor,h],sub_zero]
    exact_mod_cast nonnegative hu hQ
  have hp := nonnegative (T.atJoint hr) T.left
  rw [map_div₀,ord,Scheme.ord_div _ ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr ht.1)] at hp
  exact sub_nonneg.mp hp

theorem difference (A : Polar B C) {m d : ℕ} {t : X.F} {M : Divisor X}
    (hm : C.x ∉ support M) (ht : Principal (J.divisor-M) t)
    (hd : ord (R.E o.castSucc) (p.pull t) = d)
    {a : S.T.F} {f g : X.F} (hf : Represents S a f) (hg : Represents S a g) :
    Local (m • A.P - d • B.E.divisor) B.E.val (B.move D f - B.move D g) := by
  rw [← map_sub]
  by_cases hz : f-g = 0
  · exact .inl (by rw [hz,map_zero])
  obtain ⟨hf,u,hu,h₁⟩ := hf
  obtain ⟨hg,v,hv,h₂⟩ := hg
  have he := S.field.injective (h₁.trans h₂.symm)
  have hs : RestrictsFunction S.ν.ι (f-g) 0 := by
    obtain ⟨x,rfl,rfl⟩ := hu
    obtain ⟨y,rfl,rfl⟩ := hv
    exact ⟨x-y,map_sub _ _ _,(map_sub (S.ν.ι.stalkMap _).hom x y).trans (sub_eq_zero.mpr he)⟩
  have ho := T.divided hm ht ((InitialForm.germs C.x).sub_mem hf hg)
    ((restrictZeroIff D.dlt.1.2.1.1 S.ν hz).mp hs) hz
  rw [hd] at ho
  refine .inr fun Q hQ => ?_
  rw [← Session3.Models.prime_eq hQ,B.leftValue T.start,Finsupp.sub_apply,Finsupp.smul_apply,
    Finsupp.smul_apply,(A.avoids T.start).1,smul_zero,nsmul_eq_mul,
    show B.E.divisor B.E = 1 by simp [Prime.divisor],mul_one,zero_sub,← sub_eq_add_neg]
  apply sub_nonneg.mpr
  exact_mod_cast ho

end BCHM.Comparison.WallChart.Joint
end
