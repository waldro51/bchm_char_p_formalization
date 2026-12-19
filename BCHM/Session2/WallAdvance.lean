module

public import BCHM.Session2.WallGraph
import BCHM.Session2.Subboundary
import BCHM.Session2.ResolutionFan
import BCHM.Session2.WallContraction
import BCHM.Session4.ExDltComparison
import BCHM.Session4.ExGraph
import BCHM.Session5.Ample
import Mathlib.Tactic.Abel
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Transport of the dlt boundary and of the two families of nef classes
through a prescribed advance. No existence of flips is used here. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallStart
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {m : ℕ} {F : Fan m} {i : Fin m} {D : TwoFloors X W} {T U : FanModel F W}
  {s : Passage T U i}

theorem scale {Z : Variety k} {π : X.S ⟶ Z.S} {A : Divisor X}
    (h : Ample π A) (r : ℝ) (hr : 0 < r) : Ample π (r • A) := by
  obtain ⟨n,c,H,hH,rfl⟩ := h
  exact ⟨n,fun i => r * c i,H,fun i => ⟨mul_pos hr (hH i).1,(hH i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem adjointNegative (s : Passage T U i) (st : Frame D T) :
    Ample s.g.f (-(st.K + ((∑ j, (T.E j).divisor) + st.B))) := by
  let J := st.K + (∑ j, (T.E j).divisor) + st.B - (D.κ : ℝ) • T.total
  have hJ : QPrincipal (-J) := by
    obtain ⟨m,t,hm,ht,he⟩ := st.adjoint
    refine ⟨m,t⁻¹,hm,inv_ne_zero ht,fun P => ?_⟩
    rw [smul_neg,Finsupp.neg_apply,show (m • J) P = _ from he P]
    simp only [ord,Scheme.ord_inv,Int.cast_neg]
  have ha := scale s.old (D.κ:ℝ) (Rat.cast_pos.mpr D.pos)
  convert FanDescent.ampleTranslate s.g s.source _ _ ha hJ using 1
  unfold J
  rw [smul_neg]
  abel

namespace Diagram
variable (R : Diagram s)

include R in
theorem canonical {K : Divisor T.Y} (hk : IsCanonical K) :
    ∃ L : Divisor U.Y, IsCanonical L ∧ s.EqOver K L := by
  obtain ⟨P,⟨hP,hk'⟩,_⟩ := canonicalLift R.a s.source R.normal K hk
  obtain ⟨L,hL,_⟩ := pushforwardUnique R.b s.target R.normal P
  exact ⟨L,canonicalPush R.b R.normal s.target hP hL,
    R.lift fun E A B hA hB => (hL B E hB).symm.trans (hk' A E hA)⟩

include R in
theorem dltWithOrigin (st : Frame D T) {L G : Divisor U.Y}
    (hl : IsCanonical L) (hk : s.EqOver st.K L) (hb : s.EqOver st.B G)
    (ha : QPrincipal (L + (∑ j, (U.E j).divisor) + G - (D.κ:ℝ) • U.total)) :
    Dlt L ((∑ j, (U.E j).divisor) + G) ∧
      (Origin D T st.K st.B → Origin D U L G) := by
  let A := st.K + ((∑ j, (T.E j).divisor) + st.B)
  let B := L + ((∑ j, (U.E j).divisor) + G)
  have hp : Ample s.h.f B := by
    have he := scale s.new (D.κ:ℝ) (Rat.cast_pos.mpr D.pos)
    convert FanDescent.ampleTranslate s.h s.target _ _ he ha using 1
    unfold B
    abel
  have he : s.EqOver A B := by
    intro P Q e
    unfold A
    simp only [B,Finsupp.add_apply,hk P Q e,Finsupp.finsetSum_apply,hb P Q e,
      fun j => s.basis j P Q e]
  obtain ⟨M,hM,_,hm⟩ := pullbackExists s.source R.normal R.a A (realCartierOfFactorial T.fac _)
  obtain ⟨N,hN,_,hn⟩ := pullbackExists s.target R.normal R.b B (ampleReal hp)
  have hle : N ≤ M := by
    apply sub_nonneg.mp
    refine graphEffective s.source T.fac R.localMap U.fac A (M-N)
      ⟨B,M,N,R.transform he,hM,hN,rfl⟩ ⟨B,R.transform he,Session5.nefOfAmple hp⟩ ?_
    intro E hE
    have hh : Order.coheight (R.a.f E.val) = 1 := not_not.mp hE
    let P : Prime T.Y := ⟨_,hh⟩
    let Q : Prime U.Y := ⟨_,R.forward E hh⟩
    change 0 ≤ M E - N E
    rw [hm P E rfl,hn Q E rfl,he P Q (R.center E),sub_self]
  have hd := dltFromAmpleComparison s.g R.localMap s.h rfl s.cg s.ch st.dlt hl
    (ampleReal hp) (R.transform hk) (R.transform (s.boundary hb))
    (adjointNegative s st) hp hM hN hle
  refine ⟨hd,?_⟩
  intro old Y hy g E hz
  obtain ⟨Y',r,t,hy',hcomm,F,_,_,hf,_,_,_,_,hz'⟩ :=
    zeroDiscrepancyGraphLift R.fromSource st.dlt.1.2 hd.1.2.1 (R.sourceTransform hk)
      hM hN hle g hy E hz
  obtain ⟨v,hv,he⟩ := old _ hy' _ F hz'
  refine ⟨v,hv,he.trans ?_⟩
  change T.f.f (R.a.f (r.f F.val)) = U.f.f (g.f E.val)
  change r.f ≫ R.b.f = t.f ≫ g.f at hcomm
  have e₁ : T.f.f (R.a.f (r.f F.val)) = U.f.f (R.b.f (r.f F.val)) :=
    congrArg (fun f : R.Z.S ⟶ W.S => f (r.f F.val)) R.overBase
  have e₂ : R.b.f (r.f F.val) = g.f (t.f F.val) :=
    congrArg (fun f : Y'.S ⟶ U.Y.S => f F.val) hcomm
  exact e₁.trans (congrArg U.f.f (e₂.trans (congrArg g.f hf)))

include R in
theorem advanceFrame (st : Frame D T) :
    ∃ st' : Frame D U, Origin D T st.K st.B → Origin D U st'.K st'.B := by
  obtain ⟨L,hl,hk⟩ := R.canonical st.dlt.1.2.1.2.1
  obtain ⟨G,hb⟩ := s.transfer st.B
  have ha : QPrincipal (L + (∑ j, (U.E j).divisor) + G - (D.κ:ℝ) • U.total) := by
    refine s.principal ?_ st.adjoint
    intro P Q e
    simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,hk P Q e,
      Finsupp.finsetSum_apply,hb P Q e,s.total P Q e,fun j => s.basis j P Q e]
  have hs : QPrincipal (FanBase.second F U.E + (D.ρ:ℝ) • U.total) := by
    refine s.principal ?_ st.second
    intro P Q e
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      s.second P Q e,s.total P Q e]
  obtain ⟨hd,ho⟩ := R.dltWithOrigin st hl hk hb ha
  refine ⟨⟨L,G,?_,hd,s.bounds hb st.small,hs,ha,R.span st,
    s.generic st.generic,s.centers st.centers⟩,ho⟩
  · intro Q
    obtain ⟨P,e⟩ := s.matchPrime Q
    rw [hb P Q e]
    exact st.rat P

include R in
theorem advanceWithOrigin (pos : 0 ≤ D.ρ) (st : State D T i.castSucc)
    (pull : PullsTo s.g s.M (wall F T.E i)) :
    ∃ st' : State D U i.succ, Origin D T st.K st.B → Origin D U st'.K st'.B := by
  obtain ⟨t,ho⟩ := R.advanceFrame st.toFrame
  have hs := t.second
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  have hla : (Fin.last m).val = m := rfl
  let S := WallNumbers.standard (st.stage pos)
  have hz (C : Curve T.Y) (hc : C.Vertical s.g.f) (j : Fin (m+1)) :
      degree C (WallNumbers.term F T.E i j) = 0 := by
    obtain ⟨h,h'⟩ := WallNumbers.face S s.g s.v s.cg.2.1 s.eg s.ample pull (curve_mem hc)
    have ht := WallNumbers.zeros S h h' j
    change C.cls (WallNumbers.term F T.E i j) = 0 at ht
    rwa [Curve.cls,if_pos (realCartierOfFactorial T.fac _)] at ht
  have hleft (j) (hj : j ≠ 0) (hj' : j ≤ i.castSucc) : Nef U.f.f (left F U.E j) := by
    refine R.moveNef (s.weightLeft j) (st.leftNef j hj hj') fun C hc => ?_
    have hlast : j ≠ Fin.last m := by omega
    simpa only [WallNumbers.term,if_neg (not_or.mpr ⟨hj,hlast⟩),if_pos hj'] using hz C hc j
  have hp := passed U s.target D.ρ pos hs (fun hn => hleft _ hn le_rfl) s.current
  refine ⟨⟨t,?_,?_,by intro h; omega,hp⟩,ho⟩
  · intro j hj hj'
    exact leftNef U s.target D.ρ pos hs j (fun l hl => hp l (hl.trans_le hj'))
  · intro j hj hj'
    refine R.moveNef (s.weightRight j) (st.rightNef j hj (by omega)) fun C hc => ?_
    by_cases he : j = Fin.last m
    · have hzero : right F T.E j = 0 := Finset.sum_eq_zero fun l _ =>
        if_neg (not_lt.mpr (by rw [he]; exact Fin.le_last _))
      rw [hzero,degree_zero s.source]
    · have hlt : ¬ j ≤ i.castSucc := by omega
      simpa only [WallNumbers.term,if_neg (not_or.mpr ⟨hj,he⟩),if_neg hlt] using hz C hc j

include R in
theorem advance (pos : 0 ≤ D.ρ) (st : State D T i.castSucc)
    (pull : PullsTo s.g s.M (wall F T.E i)) :
    Nonempty (State D U i.succ) :=
  (R.advanceWithOrigin pos st pull).nonempty

end Diagram
end BCHM.Comparison.WallStart
end
