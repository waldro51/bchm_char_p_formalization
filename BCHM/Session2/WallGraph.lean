module

public import BCHM.Session2.WallTransit
import BCHM.Session4.ExPullback
import BCHM.Session1.Linear
import BCHM.Session5.Ample

/-! Numerical comparison across one wall. A common model supplies the
small map over the original base, as well as the comparison of pullbacks
over the wall base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallStart
open Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m} {i : Fin m}
  {D : TwoFloors X W} {T U : FanModel F W} {s : Passage T U i}

structure Diagram (s : Passage T U i) where
  Z : Variety k
  a : Modification Z T.Y
  b : Modification Z U.Y
  normal : IsNormal Z.S
  comm : a.f ≫ s.g.f = b.f ≫ s.h.f

namespace Diagram
variable (R : Diagram s)

theorem existsDiagram (s : Passage T U i) : Nonempty (Diagram s) := by
  obtain ⟨Z,a,b,hn,he⟩ := commonModel s.cg.2.1 s.g s.h
  exact ⟨⟨Z,a,b,hn,he⟩⟩

theorem center (E : Prime R.Z) :
    s.g.f (R.a.f E.val) = s.h.f (R.b.f E.val) :=
  congrArg (fun f : R.Z.S ⟶ s.V.S => f E.val) R.comm

theorem forward (E : Prime R.Z) (h : Order.coheight (R.a.f E.val) = 1) :
    Order.coheight (R.b.f E.val) = 1 := by
  apply Resolution.coheight_one s.h s.ch.2.1
  rw [← R.center E]
  exact s.sg ⟨_,h⟩

theorem backward (E : Prime R.Z) (h : Order.coheight (R.b.f E.val) = 1) :
    Order.coheight (R.a.f E.val) = 1 := by
  apply Resolution.coheight_one s.g s.cg.2.1
  rw [R.center E]
  exact s.sh ⟨_,h⟩

theorem overBase : R.a.f ≫ T.f.f = R.b.f ≫ U.f.f := by
  rw [← s.eg,← s.eh,← Category.assoc,← Category.assoc,R.comm]

def fromSource : BirationalContraction T.f.f :=
  ⟨U.Y,s.target,U.f.f,U.f.projective,R.Z,R.normal,R.a,R.b,R.overBase,R.backward⟩

def localMap : BirationalContraction s.g.f :=
  ⟨U.Y,s.target,s.h.f,s.h.projective,R.Z,R.normal,R.a,R.b,R.comm,R.backward⟩

theorem sameCenter (E : Prime R.Z) (P : Prime T.Y) (Q : Prime U.Y)
    (hP : R.a.f E.val = P.val) (hQ : R.b.f E.val = Q.val) : s.g.f P.val = s.h.f Q.val := by
  rw [← hP,← hQ,R.center]

theorem transform {A : Divisor T.Y} {B : Divisor U.Y} (he : s.EqOver A B) :
    TransformsTo R.localMap A B := fun E P Q hp hq => he P Q (R.sameCenter E P Q hp hq)

theorem sourceTransform {A : Divisor T.Y} {B : Divisor U.Y} (he : s.EqOver A B) :
    TransformsTo R.fromSource A B := fun E P Q hp hq => he P Q (R.sameCenter E P Q hp hq)

theorem lift {A : Divisor T.Y} {B : Divisor U.Y} (h : TransformsTo R.localMap A B) :
    s.EqOver A B := by
  intro P Q he
  obtain ⟨E,hE⟩ := (R.a.primeOver s.source P).exists
  let Q' : Prime U.Y := ⟨_,R.forward E (by rw [hE,P.property])⟩
  have he' : Q' = Q := by
    apply (s.h.primeOver s.ch.2.1 ⟨_,s.sh Q⟩).unique _ rfl
    change s.h.f (R.b.f E.val) = s.h.f Q.val
    rw [← R.center,hE,he]
  exact h E P Q hE (congrArg Subtype.val he')

variable [IsAlgClosed k]

include R in
theorem span (st : Frame D T) (G : Divisor U.Y) :
    ∃ (t : ℝ) (b : Fin (m+1) → ℝ),
      NumEq U.f.f G (t • (-U.total) + ∑ j, b j • (U.E j).divisor) := by
  let ψ : BirationalContraction U.f.f :=
    ⟨T.Y,s.source,T.f.f,T.f.projective,R.Z,R.normal,R.b,R.a,R.overBase.symm,R.forward⟩
  obtain ⟨H,hH,_⟩ := transformUnique s.target ψ G
  have ht : TransformsTo R.fromSource H G := fun E P Q hP hQ => (hH E Q P hQ hP).symm
  obtain ⟨t,b,hb⟩ := st.span H
  have he : s.EqOver (t • (-T.total) + ∑ j, b j • (T.E j).divisor)
      (t • (-U.total) + ∑ j, b j • (U.E j).divisor) := by
    intro P Q h
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,s.total P Q h,
      Finsupp.finsetSum_apply,fun j => s.basis j P Q h]
  exact ⟨t,b,(smallNumerical _ T.f.projective s.source R.fromSource R.forward T.fac U.fac
    _ _ _ _ ht (R.sourceTransform he)).1.mp hb⟩

theorem equality {A : Divisor T.Y} {B : Divisor U.Y}
    (ht : s.EqOver A B) (hz : ∀ C : Curve T.Y, C.Vertical s.g.f → degree C A = 0)
    {L H : Divisor R.Z} (hl : PullsTo R.a A L) (hh : PullsTo R.b B H) : L = H := by
  have ha := realCartierOfFactorial T.fac A
  have hb := realCartierOfFactorial U.fac B
  have hL := pullRCartier R.a s.source R.normal ha hl
  have hH := pullRCartier R.b s.target R.normal hb hh
  have hp : PushesTo R.b (L-H) 0 := by
    intro Q E he
    let P : Prime T.Y := ⟨_,R.backward E (by rw [he,Q.property])⟩
    erw [Finsupp.sub_apply,hl.pushesTo s.source R.normal P E rfl,
      hh.pushesTo s.target R.normal Q E he,ht P Q (R.sameCenter E P Q rfl he),sub_self]
    rfl
  have hzp (C : Curve R.Z) (hc : C.Vertical R.b.f) : degree C (L-H) = 0 := by
    have ht' : C.Vertical (R.a.f ≫ s.g.f) := by
      rw [R.comm]
      exact fun x y => congrArg s.h.f (hc x y)
    rw [degreeSub R.normal C hL hH,
      degreePullOfVertical R.a s.source R.normal ha hl (· = 0) rfl hz C ht',
      degreePullConstant R.b s.target R.normal C hc hb hh,sub_self]
  have h₁ : Nef R.b.f (L-H) :=
    (nefCurveCriterion _ R.b.projective R.normal _ (realSub hL hH)).mpr fun C hc => (hzp C hc).ge
  have h₂ : Nef R.b.f (-(L-H)) := by
    have hn := realSmul (realSub hL hH) (-1)
    rw [neg_one_smul] at hn
    apply (nefCurveCriterion _ R.b.projective R.normal _ hn).mpr
    intro C hc
    rw [degreeNeg R.normal C (realSub hL hH),hzp C hc,neg_zero]
  have h₃ : PushesTo R.b (-(L-H)) 0 := by
    intro Q E he
    rw [Finsupp.neg_apply,hp Q E he,Finsupp.zero_apply,neg_zero]
  exact sub_eq_zero.mp (le_antisymm
    (neg_nonneg.mp (negativity R.b s.target R.normal _ _ (by rwa [neg_neg]) h₃ le_rfl))
    (negativity R.b s.target R.normal _ _ h₂ hp le_rfl))

include R in
theorem moveNef {A : Divisor T.Y} {B : Divisor U.Y}
    (ht : s.EqOver A B) (ha : Nef T.f.f A)
    (hz : ∀ C : Curve T.Y, C.Vertical s.g.f → degree C A = 0) : Nef U.f.f B := by
  have hb := realCartierOfFactorial U.fac B
  obtain ⟨L,hL,hl,_⟩ := pullbackExists s.source R.normal R.a A ha.1
  obtain ⟨H,hH,_,_⟩ := pullbackExists s.target R.normal R.b B hb
  rw [← R.equality ht hz hL hH] at hH
  apply (nefCurveCriterion _ U.f.projective s.target _ hb).mpr
  intro C hc
  have hC := curve_mem hc
  unfold Cone at hC
  rw [← Set.range_eq_univ.mpr (Resolution.surjective R.b)] at hC
  obtain ⟨β,hβ,he⟩ := pushClosedCone s.target R.normal U.f.f U.f.projective R.b.f R.b.projective
    C.cls hC
  have h := he B L (restrictsOfPull R.b s.target R.normal hb hH)
  rw [Curve.cls,if_pos hb] at h
  rw [← h]
  rw [← R.overBase] at hβ
  exact cone_nonneg hl (degreePullOfVertical R.a s.source R.normal ha.1 hL
    (fun t => 0 ≤ t) le_rfl ((nefCurveCriterion _ T.f.projective s.source _ ha.1).mp ha)) hβ

end Diagram
end BCHM.Comparison.WallStart
end
