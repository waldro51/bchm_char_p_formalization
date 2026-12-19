module

public import BCHM.Session2.ResolutionWallPair
public import BCHM.Session2.WallRecords
import BCHM.Session2.WallAffine
import BCHM.Session2.FinalFan
import BCHM.Session2.Shifts
import BCHM.Session2.Uniform
import BCHM.Session2.ResolutionPolar
import BCHM.Session2.ResolutionComposite
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExPullback
import BCHM.Session5.AmpleSums
import BCHM.Divisors
import Mathlib.Tactic.Positivity

/-! On the far side of a wall the framed old weight plus every
sufficiently high multiple of the wall is ample. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Datum.Opposite
open WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {T U : FanModel F W} {A : Datum T i}
  (R : A.Opposite U) {L : Divisor U.Y}

include R in
theorem tracks : Tracks T U := by
  have hx := A.proper.2.1.2.1
  have h (P : Prime T.Y) (Q : Prime U.Y) (he : A.g.f P.val = R.h.f Q.val) :
      Match T U P Q := by
    refine ⟨fun j => ?_,fun f => ?_,?_⟩
    · constructor
      · intro e
        exact (R.h.primeOver hx ⟨_,A.proper.1 P⟩).unique (by rw [← R.same,e]) he.symm
      intro e
      exact (A.g.primeOver hx ⟨_,R.small Q⟩).unique (by rw [R.same,e]) he
    · rw [← Resolution.pull_comp A.v A.g _ A.comm,← Resolution.pull_comp A.v R.h _ R.comm,
        ord,ord,Resolution.ord_pull A.g hx P.val (A.proper.1 P),
        Resolution.ord_pull R.h hx Q.val (R.small Q),he]
    rw [← A.comm,← R.comm,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,he]
  constructor
  · intro P
    obtain ⟨Q,hQ⟩ := (R.h.primeOver hx ⟨_,A.proper.1 P⟩).exists
    exact ⟨Q,h P Q hQ.symm⟩
  intro Q
  obtain ⟨P,hP⟩ := (A.g.primeOver hx ⟨_,R.small Q⟩).exists
  exact ⟨P,h P Q hP⟩

include R in
theorem ampleSystems (ht : IsNormal T.Y.S) (hl : OldFrame C U L) (H : Divisor U.Y)
    (hm : PullsTo R.h A.M H) :
    ∃ N : ℕ, ∀ n ≥ N, QCartier (L+n • H) ∧
      Ample U.f.f (L+n • H) := by
  have hv := A.proper.2.1.2.1
  obtain ⟨r,hr,hr'⟩ := A.ample ht
  obtain ⟨s,hs,hs'⟩ := Session5.ampleMultiple (FinalFan.totalRational U) R.ample
  let d := r*s
  have hd : 0 < d := Nat.mul_pos hr hs
  have hb : AmpleCartier A.v.f (d • A.M) := by
    rw [show d = s*r from Nat.mul_comm _ _,mul_smul]
    exact Session5.natAmpleCartier hr' hs
  have ha : AmpleCartier R.h.f (d • U.total) := by
    rw [show d = r*s from rfl,mul_smul]
    exact Session5.natAmpleCartier hs' hr
  have hp := principalPow (show Principal (U.total-L) _ from hl) d
  have hc : Cartier (d • (U.total-L)) := fun _ => ⟨⊤,_,trivial,hp.1,fun P _ => hp.2 P⟩
  have hL := Resolution.ample_twist R.target R.h _ _ ha hc
    (fun _ => ⟨⊤,_,trivial,hp.1,fun P _ => hp.2 P⟩)
  rw [smul_sub,sub_sub_cancel] at hL
  have hM := Session4.pullsSmul R.h hm (d:ℝ)
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at hM
  have hw := Session4.cartierPull R.h hv R.target hb.1 hM
  obtain ⟨N,hN⟩ := Resolution.ample_composite_tail A.v R.h U.f R.comm hv R.target
    _ _ _ hb hw hL (by
      intro x
      obtain ⟨V,f,hx,hf,he⟩ := hb.1 x
      refine ⟨V,f,hx,hf,he,fun P hP => ?_⟩
      have heq : EquationOn (d • A.M) V f := ⟨hf,he⟩
      exact (hM P).unique (heq.pullCoeff R.h P hP) hv)
  refine ⟨N,fun n hn => ?_⟩
  have h : AmpleCartier U.f.f (d • (L+n • H)) := by
    rw [smul_add,smul_comm d n]
    exact hN n hn
  exact ⟨⟨d,hd,h.1⟩,0,fun _ => (d:ℝ)⁻¹,fun _ => d • (L+n • H),
    fun _ => ⟨inv_pos.mpr (Nat.cast_pos.mpr hd),h⟩,by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ (show (d:ℝ) ≠ 0 from (Nat.cast_pos.mpr hd).ne')]⟩

end BCHM.Comparison.WallChart.Datum.Opposite
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {T U : FanModel F W} {A : WallMap T i}
  (R : WallPair A U) {L : Divisor U.Y}

include R in
theorem tracks : Tracks T U := R.asOpposite.tracks

include R in
theorem ampleSystems (ht : IsNormal T.Y.S) (hl : OldFrame C U L) :
    ∃ N : ℕ, ∀ n ≥ N, QCartier (L+n • wall F U.E i) ∧
      Ample U.f.f (L+n • wall F U.E i) := by
  obtain ⟨r,hr,hr'⟩ := WallChart.ample A ht
  have hv := A.proper.2.1.2.1
  have hm := FinalFan.transport T U i A.g R.h hv ht R.target R.small
    (realOfIndex _ _ hr hr'.1) A.wallClass.2 R.same
  exact R.asOpposite.ampleSystems ht hl _ hm

end BCHM.Comparison.WallPair
end
