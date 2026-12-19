module
public import BCHM.Session2.FloorInput
public import BCHM.Session2.FloorShift
public import BCHM.Session3.GraphPerturbation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The comparison data over the Stein factor of either prime,
together with its polarization over the original affine base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Graphs
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D} {p : ℕ}

structure Base (C : Crossing D) (L : Prime X) extends Data C L where
  N : PrimeNormalization L
  n : ℕ
  R : Frames toData N n
  U : Variety k
  normal : IsNormal U.S
  g : Modification N.T U
  v : U.S ⟶ W.S
  proj : ProjectiveOver v
  finite : AlgebraicGeometry.IsFinite v
  comm : N.ν ≫ D.f.f = g.f ≫ v

theorem prepare [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : InRange p X) (I : Data C L) : ∃ B : Base C L, B.a = I.a := by
  obtain ⟨N,_⟩ := reducedPrime L
  obtain ⟨n,⟨R⟩⟩ := frames hp hd I N
  obtain ⟨U,g,v,hn,hv,hf,he⟩ := Retention.factor D N.comparison
  exact ⟨⟨I,N,n,R,U,hn,g,v,hv,hf,he.symm⟩,rfl⟩

namespace Base
variable [IsAlgClosed k] (B : Base C L)

theorem relation (H : Divisor X) (q : ℚ)
    (h : QPrincipal (D.K+L.divisor+H-(q:ℝ) • C.P)) :
    QPrincipal (B.R.K.K+L.divisor+H-(q:ℝ) • C.P) := by
  obtain ⟨t,ht⟩ := B.R.lin
  convert qprincipal_sum h (pole ht) using 1
  module

abbrev setup : Setup k B.n where
  X := X
  W := W
  smallMap := D.f
  small := D.small
  normalX := D.dlt.1.2.1.1
  normalW := D.contr.2.1
  affine := D.affine
  L := L
  S := B.N.T
  ν := B.N.comparison
  U := B.U
  normalU := B.normal
  g := B.g
  base := B.v
  finite := B.finite
  comm := B.comm
  K := B.R.K
  R := B.R.R
  P := C.P
  B := B.B
  Pavoids := (avoids C B.floor).1
  integral := integral C.divt
  index := D.factorial _ (integral C.divt)
  ample := qprincipal_ample D.f.f D.f.projective D.dlt.1.2.1.1 D.factorial D.negative
    (by rw [neg_sub_neg]; exact pole C.divt)
  Bq := B.rational
  Bsmall := B.small
  coeff := B.c
  positive := B.pos
  relation := B.relation _ _ B.rel
  Δ := B.R.Δ
  adj := B.R.adj
  klt := B.R.klt

theorem testInput : TestBoundary B.setup D.B B.a :=
  ⟨D.floor.1,B.nonneg,D.rational,B.relation _ _ B.test⟩

def shift : Shift B.setup where
  J := C.Q
  θ := -D.ρ
  integral := integral C.divu
  avoids := (avoids C B.floor).2
  rel := ⟨C.h,C.z,C.positive,by
    change Principal (C.h • (C.Q-((-D.ρ:ℚ):ℝ) • C.P)) C.z
    rw [FloorShift.slopeEquation _ _ _ _ _ C.positive C.slope]
    exact C.divz⟩

theorem ample (T : Target B.setup) : Ample (T.τ.f ≫ B.v) T.H := by
  have hfin := B.finite
  obtain ⟨r,c,A,hA,he⟩ := T.ample
  refine ⟨r,c,A,fun i => ⟨(hA i).1,(hA i).2.1,fun V x hx => ?_⟩,he⟩
  exact (hA i).2.2 ⟨B.v ⁻¹ᵁ V.val,V.property.preimage B.v⟩ x hx

abbrev side (T : Target B.setup) (Q Λ : Divisor T.T) (I : T.T.S.IdealSheafData) :
    Side C L where
  U := B.N.T
  ν := B.N.comparison
  T := T.T
  normal := T.normal
  π := T.τ.f ≫ B.v
  projective := ⟨IsProjectiveMorphism.comp T.τ.projective.1 B.proj.1,by
    rw [Category.assoc,B.proj.2]
    exact T.τ.projective.2⟩
  V := T.V
  normalV := T.normalV
  r := T.r
  s := T.π
  comm := by
    change T.r.f ≫ B.N.ν ≫ D.f.f = T.π.f ≫ T.τ.f ≫ B.v
    rw [B.comm,← Category.assoc,← Category.assoc]
    exact congrArg (fun f : T.V.S ⟶ B.U.S => f ≫ B.v) T.comm
  H := T.H
  Q := Q
  I := I
  Λ := Λ
  K := T.K.K

set_option maxHeartbeats 1400000 in
theorem valid (T : Target B.setup) (hc : FullComparison p T) (Q Λ : Divisor T.T)
    (hq : Shifted T B.shift.J B.shift.θ Q) (hb : ComparedBoundary T D.B B.a Λ)
    (hk : KltPair T.K.K Λ) :
    ∃ I, (B.side T Q Λ I).Valid ∧ (∀ x, Splits p T.K Λ x → x ∉ I.support) := by
  obtain ⟨hfrac,I,N,hi,hs,hm⟩ := FloorShift.allWeights T hc B.shift hq hb
  refine ⟨I,⟨T.index,B.ample T,hq.1,?_,hk,hfrac,hi,N,?_⟩,hs⟩
  · exact FloorShift.zShift D.ρ C.h C.l C.positive C.slope (avoids C B.floor).2 C.divz hq
  intro i j
  refine ⟨(hm i j).1,fun h => (hm i j).2 ?_⟩
  change (N:ℚ) ≤ (i:ℚ) + (j:ℚ)*(-D.ρ)
  rw [mul_neg,mul_comm,← sub_eq_add_neg]
  exact h

end Base
end BCHM.Comparison.FloorInput
end
