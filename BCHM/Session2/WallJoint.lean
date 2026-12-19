module

public import BCHM.Session2.WallValues
import BCHM.Session2.Primitive
import BCHM.Session3.GStepsSupport
import BCHM.Session5.MovContractions
import BCHM.Session3.GMainConnected
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Consecutive labels meet above the old crossing by connectedness.
At a point of their intersection all other labels are absent. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Primitive
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}

theorem adjacentOfConnected (a : InitialMap C R p) (i : Fin m)
    (hc : _root_.IsPreconnected (p.f ⁻¹' {C.x})) :
    ∃ y : R.Y.S, p.f y = C.x ∧ (R.E i.castSucc).val ⤳ y ∧ (R.E i.succ).val ⤳ y := by
  have := isProper_of_isProjectiveMorphism _ p.projective.1
  have hx := D.dlt.1.2.1.1
  have he (j) : C.x ∈ p.f '' (R.E j).locus := by
    rw [Prime.locus,← p.f.isClosedMap.closure_image_eq_of_continuous p.f.continuous,
      Set.image_singleton]
    exact (a.specializes j).mem_closure
  let A := {j : Fin (m+1) | j ≤ i.castSucc}
  let B := {j : Fin (m+1) | i.castSucc < j}
  let L := ⋃ j ∈ A, (R.E j).locus
  let M := ⋃ j ∈ B, (R.E j).locus
  have hL : IsClosed L := A.toFinite.isClosed_biUnion fun _ _ => isClosed_closure
  have hM : IsClosed M := B.toFinite.isClosed_biUnion fun _ _ => isClosed_closure
  have cover : p.f ⁻¹' {C.x} ⊆ L ∪ M := by
    intro y hy
    have hs : y ∈ support R.total := by
      rw [Graphs.pull_support_eq hx a.normal (D.factorial _ (primeIntegral _))
        (primeEffective _) a.first,Set.mem_preimage,show p.f y = C.x from hy]
      have hc : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
      exact Set.mem_iUnion₂.mpr ⟨D.S,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hc.1⟩
    obtain ⟨P,hP,hp⟩ := Set.mem_iUnion₂.mp hs
    have hP' : P ∈ Set.range R.E := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hP
      rw [FanModel.total,Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j _ => by
        simp [Prime.divisor,show R.E j ≠ P from fun e => hn ⟨j,e⟩]
    obtain ⟨j,rfl⟩ := hP'
    rcases le_or_gt j i.castSucc with hj|hj
    · exact .inl (Set.mem_iUnion₂.mpr ⟨j,hj,hp⟩)
    exact .inr (Set.mem_iUnion₂.mpr ⟨j,hj,hp⟩)
  obtain ⟨x,hx₀,hx'⟩ := he i.castSucc
  obtain ⟨z,hz₀,hz'⟩ := he i.succ
  obtain ⟨y,hy,hL',hM'⟩ := isPreconnected_closed_iff.mp hc L M hL hM cover
    ⟨x,hx',Set.mem_iUnion₂.mpr ⟨i.castSucc,show i.castSucc ≤ i.castSucc from le_rfl,hx₀⟩⟩
    ⟨z,hz',Set.mem_iUnion₂.mpr ⟨i.succ,show i.castSucc < i.succ from Nat.lt_succ_self _,hz₀⟩⟩
  obtain ⟨j,hj,hyj⟩ := Set.mem_iUnion₂.mp hL'
  obtain ⟨l,hl,hyl⟩ := Set.mem_iUnion₂.mp hM'
  change j.val ≤ i.val at hj
  change i.val < l.val at hl
  have hgap : ¬j.val+1 < l.val := fun h => Set.disjoint_left.mp (R.apart _ _ h) hyj hyl
  have hj' : j = i.castSucc := Fin.ext (by change j.val = i.val;omega)
  have hl' : l = i.succ := Fin.ext (by change l.val = i.val+1;omega)
  subst j l
  exact ⟨y,hy,specializes_iff_mem_closure.mpr hyj,specializes_iff_mem_closure.mpr hyl⟩

theorem adjacent [IsAlgClosed k] (a : InitialMap C R p) (i : Fin m) :
    ∃ y : R.Y.S, p.f y = C.x ∧ (R.E i.castSucc).val ⤳ y ∧ (R.E i.succ).val ⤳ y := by
  have := isProper_of_isProjectiveMorphism _ p.projective.1
  exact adjacentOfConnected a i
    (Session3.connected_singleton (NV.contractionOfModification p D.dlt.1.2.1.1) C.x).2

structure Joint (C : Crossing D) (R : FanModel F W) (p : Modification R.Y X) (i : Fin m) where
  start : InitialMap C R p
  interior : 0 < i.val
  y : R.Y.S
  base : p.f y = C.x
  left : (R.E i.castSucc).val ⤳ y
  right : (R.E i.succ).val ⤳ y

namespace Joint
variable (T : Joint C R p i)
include T

theorem pos : 0 < (F.v i.castSucc).1 ∧ 0 < (F.v i.castSucc).2 := by
  constructor
  · simpa [F.last,det] using FanBase.positive F i.castSucc (Fin.last m)
      (Fin.castSucc_lt_last _)
  simpa [F.first,det] using FanBase.positive F 0 i.castSucc T.interior

theorem exc : p.f (R.E i.castSucc).val = C.x :=
  T.start.interior i.castSucc (Fin.ne_of_val_ne T.interior.ne') (Fin.castSucc_lt_last _).ne

theorem only (j) (hj : (R.E j).val ⤳ T.y) : j = i.castSucc ∨ j = i.succ := by
  have hh : ¬ i.castSucc.val+1 < j.val :=
    fun h => Set.disjoint_left.mp (R.apart _ _ h) T.left.mem_closure hj.mem_closure
  have hh' : ¬j.val+1 < i.succ.val :=
    fun h => Set.disjoint_left.mp (R.apart _ _ h) hj.mem_closure T.right.mem_closure
  have hj' : j.val = i.castSucc.val ∨ j.val = i.succ.val := by
    simp only [Fin.val_castSucc,Fin.val_succ] at *
    omega
  exact hj'.imp Fin.ext Fin.ext

theorem orders (Q : Prime R.Y) (hQ : Q.val ⤳ T.y) (he : R.E i.castSucc ≠ Q)
    (hn : R.E i.succ ≠ Q) : ord Q (p.pull C.t) = 0 ∧ ord Q (p.pull C.u) = 0 := by
  have h0 (j) : R.E j ≠ Q := by
    intro e
    rcases T.only j (by rw [e];exact hQ) with rfl|rfl
    · exact he e
    exact hn e
  have hp : p.f Q.val ⤳ C.x := by rw [← T.base]; exact hQ.map p.f.continuous
  have ht := parameterOrder p C.avoids.1 C.divt T.start.first Q hp
  have hu := parameterOrder p C.avoids.2 C.divu T.start.second Q hp
  simp [FanModel.total,FanBase.second,Finsupp.finsetSum_apply,Prime.divisor,h0] at ht hu
  exact ⟨ht,hu⟩

end Joint
end BCHM.Comparison.WallChart
end
