module

public import BCHM.Session2.WallValues
public import BCHM.Session2.WallMatch
import BCHM.Session2.ResolutionPencilMorphism
import BCHM.Session2.ResolutionPencilModel
import BCHM.Session2.ResolutionFanBase
import BCHM.Session2.LocalOrders
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The map to the normalized graph survives the small modifications.
The sign of each order is read from the determinant with the central
ray. No point lies on rays of both signs. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session4
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}
  {m : ℕ} {F : Fan m} {o w : Fin m} {R U : FanModel F W} {p : Modification R.Y X}

private theorem pullMu (J : PencilWeights C) (a : InitialMap C R p) :
    Principal (J.l • FanBase.second F R.E - J.m • R.total)
      (R.f.pull (D.f.pull.symm J.μ)) := by
  rw [← Modification.pull_comp D.f p R.f a.comm,D.f.pull.apply_symm_apply]
  have h := PencilBlowup.divisor_mu J
  have h₁ := pullsSub p (pullsSmul p a.second (J.l:ℝ)) (pullsSmul p a.first (J.m:ℝ))
  simp only [Nat.cast_smul_eq_nsmul] at h₁
  have h₂ : EquationOn (J.l • D.A.divisor - J.m • D.S.divisor) ⊤ J.μ :=
    ⟨h.1,fun Q _ => h.2 Q⟩
  exact ⟨(map_ne_zero _).mpr h.1,fun P =>
    (h₁ P).unique (h₂.pullCoeff p P trivial) D.dlt.1.2.1.1⟩

theorem orderMu (ho : F.v o.castSucc = (J.a,J.b)) (a : InitialMap C R p)
    (tr : Tracks R U) (i : Fin (m+1)) :
    ord (U.E i) (U.f.pull (D.f.pull.symm J.μ)) = (J.g:ℤ) * det (F.v o.castSucc) (F.v i) := by
  rw [← (tr.basis i).valuation,ho]
  have h := (pullMu J a).2 (R.E i)
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,FanBase.second,FanModel.total,
    Finsupp.finsetSum_apply,Prime.divisor,Finsupp.single_apply,R.distinct.eq_iff,
    nsmul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have ht : (J.g:ℤ)*J.a = J.l := by
    exact_mod_cast (show J.g*J.a = J.l by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
  have hu : (J.g:ℤ)*J.b = J.m := by
    exact_mod_cast (show J.g*J.b = J.m by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  simp only [det,mul_sub,← mul_assoc,ht,hu]
  exact_mod_cast h.symm

private theorem offMu (J : PencilWeights C) (a : InitialMap C R p) (tr : Tracks R U)
    (P : Prime U.Y) (hp : P ∉ Set.range U.E) : ord P (U.f.pull (D.f.pull.symm J.μ)) = 0 := by
  obtain ⟨Q,hQ⟩ := tr.back P
  rw [← hQ.valuation]
  have hz (j) : R.E j ≠ Q := fun h => hp ⟨_,(hQ.labels j).mp h⟩
  have h := (pullMu J a).2 Q
  apply (Int.cast_eq_zero (α := ℝ)).mp
  rw [← h]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,FanBase.second,FanModel.total,
    Finsupp.finsetSum_apply,Prime.divisor,Finsupp.single_apply,ite_eq_right (hz _),smul_zero,
    Finset.sum_const_zero,sub_zero]

private theorem defined (ho : F.v o.castSucc = (J.a,J.b)) (a : InitialMap C R p)
    (tr : Tracks R U) (hu : IsNormal U.Y.S) (x : U.Y.S) :
    Reg x (U.f.pull (D.f.pull.symm J.μ)) ∨ Reg x (U.f.pull (D.f.pull.symm J.μ))⁻¹ := by
  have hg : (0:ℤ) ≤ J.g := Int.natCast_nonneg _
  by_cases h : ∃ i, i < o.castSucc ∧ (U.E i).val ⤳ x
  · obtain ⟨i,hi,hx⟩ := h
    right
    apply regOfLocal hu
    refine .inr fun P hp => ?_
    rw [Finsupp.zero_apply,add_zero]
    apply Int.cast_nonneg
    rw [ord,Scheme.ord_inv,neg_nonneg]
    change ord P _ ≤ 0
    by_cases hp' : P ∈ Set.range U.E
    · obtain ⟨j,rfl⟩ := hp'
      rw [orderMu ho a tr]
      apply mul_nonpos_of_nonneg_of_nonpos hg
      rcases lt_trichotomy j o.castSucc with hj|hj|hj
      · have h₁ := FanBase.positive F _ _ hj
        unfold det at *
        linarith
      · rw [hj,det,mul_comm,sub_self]
      · exact False.elim (Set.disjoint_left.mp (U.apart i j (by omega))
          (specializes_iff_mem_closure.mp hx) (specializes_iff_mem_closure.mp hp))
    exact (offMu J a tr P hp').le
  left
  apply regOfLocal hu
  refine .inr fun P hp => ?_
  rw [Finsupp.zero_apply,add_zero]
  apply Int.cast_nonneg
  by_cases hp' : P ∈ Set.range U.E
  · obtain ⟨j,rfl⟩ := hp'
    rw [orderMu ho a tr]
    apply mul_nonneg hg
    rcases lt_trichotomy j o.castSucc with hj|hj|hj
    · exact (h ⟨j,hj,hp⟩).elim
    · rw [hj,det,mul_comm,sub_self]
    · exact (FanBase.positive F _ _ hj).le
  exact (offMu J a tr P hp').ge

theorem liftSource (B : Pencil J) (ho : F.v o.castSucc = (J.a,J.b))
    (a : InitialMap C R p) : ∃ g : Modification R.Y B.Y, g.f ≫ B.r.f = p.f := by
  have tr : Tracks R R := by
    have e (P : Prime R.Y) : Match R R P P := ⟨fun _ => Iff.rfl,fun _ => rfl,rfl⟩
    exact ⟨fun P => ⟨P,e P⟩,fun P => ⟨P,e P⟩⟩
  have h := defined ho a tr a.normal
  rw [← Modification.pull_comp D.f p R.f a.comm,D.f.pull.apply_symm_apply] at h
  obtain ⟨j,hj,_⟩ := B.gx.2.2 R.Y a.normal p h
  obtain ⟨g,hg⟩ := PencilBlowup.lift_modification p B.r j hj
  exact ⟨g,by rw [hg,hj]⟩

theorem liftTarget (B : Pencil J) (ho : F.v o.castSucc = (J.a,J.b)) (a : InitialMap C R p)
    (tr : Tracks R U) (hu : IsNormal U.Y.S) :
    ∃ g : Modification U.Y B.V, g.f ≫ B.s.f = U.f.f := by
  obtain ⟨j,hj,_⟩ := B.gw.2.2 U.Y hu U.f (defined ho a tr hu)
  obtain ⟨g,hg⟩ := PencilBlowup.lift_modification U.f B.s j hj
  exact ⟨g,by rw [hg,hj]⟩

theorem noEarly (ho : F.v o.castSucc = (J.a,J.b)) (a : InitialMap C R p)
    (tr : Tracks R U) (hu : IsNormal U.Y.S) {g : Modification U.Y B.V}
    (hg : g.f ≫ B.s.f = U.f.f) {P : Prime U.Y} (hP : g.f P.val ∈ B.regular)
    (j) (hj : j < o.castSucc) : P ≠ U.E j := by
  rintro rfl
  have h : Reg (U.E j).val (U.f.pull (D.f.pull.symm J.μ)) := by
    obtain ⟨s,hs⟩ := hP
    exact ⟨_,(g.pull_stalk _ s).trans (by rw [hs,Modification.pull_comp B.s g U.f hg])⟩
  have := primeDVR hu (U.E j)
  have hnn : 0 ≤ ord (U.E j) (U.f.pull (D.f.pull.symm J.μ)) :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp h
  rw [orderMu ho a tr] at hnn
  have hd := FanBase.positive F j o.castSucc hj
  have hg' : (0:ℤ) < J.g := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left _ J.pos.1)
  have hno := nonneg_of_mul_nonneg_right hnn hg'
  unfold det at *
  linarith

end BCHM.Comparison.Sector
end
