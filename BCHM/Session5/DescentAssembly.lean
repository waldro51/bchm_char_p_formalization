module

public import BCHM.NumericalDescent
public import BCHM.Session5.DesProper
import BCHM.Session4.ExDimension
import BCHM.Session2.DilutionRegular
import BCHM.Session1.BBRestriction
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

/-! Descent of the weighted zero class under proper pullback, and removal
of the divisorial part of the error using the connected fibre matrices. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Z W V : Variety k}

theorem actualRestriction {f : W.S ⟶ V.S} (hs : Function.Surjective f) (hv : IsNormal V.S)
    {B : Divisor V} {L : Divisor W} (hl : ProperRestriction f B L) :
    Restricts f B L := by
  have hsave := hl
  obtain ⟨n,c,A,hA,hB,_⟩ := hsave
  choose D _ hD using fun i => properCartierExists hs hv (hA i)
  refine ⟨n,c,A,D,fun i => properRestricts hs hv (hD i) (hA i),hB,?_⟩
  apply properUnique hs hv hl
  rw [hB]
  exact properSum hD c Finset.univ

theorem fieldTrivialActual {f : W.S ⟶ V.S} (hf : Contraction f)
    {B : Divisor V} {L : Divisor W} (hl : ProperRestriction f B L)
    (hb : FieldTrivial B) : FieldTrivial L := by
  have hs := hf.2.2.1
  have hv := hf.2.1
  obtain ⟨n,c,A,D,hD,_,hL⟩ := actualRestriction hs hv hl
  refine ⟨⟨n,c,D,fun i => (hD i).2.1,hL⟩,fun C => ?_⟩
  obtain ⟨M,hm,h0⟩ : ∃ M : Divisor C.T, Restricts (C.f ≫ f) B M ∧
      M.sum (fun P x => fieldDegree C.T P * x) = 0 := by
    by_cases h : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y
    · exact hb.2 ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ f,by rw [Category.assoc,hf.1.2,C.overK],h⟩
    push Not at h
    exact ⟨0,restrictsConstant h hb.1,by simp⟩
  obtain ⟨m,d,J,N,hJ,hB,hM⟩ := hm
  choose G _ hG using fun i => properCartierExists hs hv (hJ i).1
  refine ⟨M,⟨m,d,G,N,fun i =>
    restrictCartierThrough hv (properRestricts hs hv (hG i) (hJ i).1) (hJ i),?_,hM⟩,h0⟩
  apply properUnique hs hv hl
  rw [hB]
  exact properSum hG d Finset.univ

theorem fieldTrivialSum {A B : Divisor W} (ha : FieldTrivial A) (hb : FieldTrivial B) :
    FieldTrivial (A+B) := by
  refine ⟨realAdd ha.1 hb.1,fun C => ?_⟩
  obtain ⟨G,hG,hg⟩ := ha.2 C
  obtain ⟨H,hH,hh⟩ := hb.2 C
  refine ⟨G+H,by simpa using restrictLinear hG hH 1,?_⟩
  rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),hg,hh,add_zero]

theorem descendProperAverage [Infinite k] {f : X.S ⟶ Z.S} (D : DescentDiagram f)
    (hx : Regular X) (r : ℕ) (hr : 0 < r)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + r)
    (P H : Divisor D.W) (hp : ClosedMovable P) (ht : TrivialOnOpen D.g P) (hh : VeryAmple H) :
    ∃ (B : Divisor D.V) (E L : Divisor D.W), ClosedMovable B ∧ FibreAverage D.g r P H B ∧
      ProperRestriction D.g B L ∧ FieldTrivial (P - (L-E)) ∧ 0 ≤ E ∧
      ∀ F ∈ E.support, Exceptional D.old F ∧ 2 ≤ Order.coheight (D.g F.val) := by
  have hd' : topologicalKrullDim D.W.S = topologicalKrullDim D.V.S + r := by
    rw [Session4.dimensionOfModification D.old,Session4.dimensionOfModification D.base,hd]
  have hs := D.contraction.2.2.1
  have hv := D.contraction.2.1
  obtain ⟨B,hB,havg⟩ := averageMovable D r hr hd' P H hp hh
  obtain ⟨L,_,hL⟩ := properExists hs hv hB.1
  have hl := actualRestriction hs hv hL
  obtain ⟨J,hj,hJ⟩ := traceOfDifference D r hr hd' hx P H L B hp ht hh havg hl
  obtain ⟨R,hR,hexc⟩ := exceptionalDifference D hx _ J hJ hj
  rw [show P - L - R = P - (L+R) by abel] at hR
  have hvertical := fun F hF => D.vertical F (hexc F hF)
  obtain ⟨C,M,hM,hcod⟩ := removeVertical D R hvertical (by
    intro Q
    obtain ⟨G,_,hg⟩ := properExists hs hv (Dilution.realCartierOnRegular hv D.regV Q.divisor)
    obtain ⟨m,T,N,hT,hpos,hsym,hoff,hconn,hker,hge⟩ :=
      fibreMatrix D r hr hd' P R L B hp hl hR hvertical Q G hg
    obtain ⟨c,hc⟩ := fibreRatios N (fun i => G (T i)) (fun i => R (T i))
      hsym hoff hconn hpos hker hge
    refine ⟨G,c,hg,fun F hF => ?_⟩
    obtain ⟨i,rfl⟩ := hT.ge hF
    exact hc i)
  have hm := actualRestriction hs hv (properAdd hL hM)
  have he : FieldTrivial (P - ((L+M)+(R-M))) := by
    rwa [show L + M + (R-M) = L+R by abel]
  have hc := Dilution.realCartierOnRegular hv D.regV C
  have hz := averageCorrection D r hr hd' P H _ _ B C hh havg hc hm he hcod
  have hsign := exceptionalSign D P _ _ _ hp hm he hcod
  refine ⟨B,-(R-M),L,hB,havg,hL,?_,neg_nonneg.mpr hsign,fun F hF => ?_⟩
  · rw [show P - (L - -(R-M)) = (P-(L+R))+M by abel]
    exact fieldTrivialSum hR (fieldTrivialActual D.contraction hM hz)
  · have hh' := hcod F (by simpa only [Finsupp.support_neg] using hF)
    exact ⟨D.exceptional F hh',hh'⟩

theorem descendAverage [Infinite k] {f : X.S ⟶ Z.S} (D : DescentDiagram f)
    (hx : Regular X) (r : ℕ) (hr : 0 < r)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + r)
    (P H : Divisor D.W) (hp : ClosedMovable P) (ht : TrivialOnOpen D.g P) (hh : VeryAmple H) :
    ∃ (B : Divisor D.V) (E L : Divisor D.W), ClosedMovable B ∧ FibreAverage D.g r P H B ∧
      Restricts D.g B L ∧ FieldTrivial (P - (L-E)) ∧ 0 ≤ E ∧
      ∀ F ∈ E.support, Exceptional D.old F ∧ 2 ≤ Order.coheight (D.g F.val) := by
  obtain ⟨B,E,L,hB,havg,hL,hnum,hE,hF⟩ := descendProperAverage D hx r hr hd P H hp ht hh
  exact ⟨B,E,L,hB,havg,actualRestriction D.contraction.2.2.1 D.contraction.2.1 hL,hnum,hE,hF⟩

end BCHM.NV
end
