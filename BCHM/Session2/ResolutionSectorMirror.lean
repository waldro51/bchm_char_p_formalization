module

public import BCHM.Session2.ResolutionFanBase
import Mathlib.Tactic.Ring

/-! Reversing a regular subdivision exchanges the two axes and sends
the wall of the left adjacent cone to the right-hand wall. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

variable {m : ℕ} {F : Fan m}

private theorem reversed (L : List Ray) (h : Subdivision L) :
    Subdivision (L.reverse.map Prod.swap) := by
  induction h with
  | endpoints => exact .endpoints
  | insert l r v w _ ih =>
    have h : Subdivision (r.reverse.map Prod.swap ++
        w.swap :: v.swap :: l.reverse.map Prod.swap) := by
      simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using ih
    have he : (v+w).swap = w.swap + v.swap := Prod.ext (add_comm _ _) (add_comm _ _)
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc,he] using
      Subdivision.insert _ _ _ _ h

private theorem det_swap (v w : Ray) : det w.swap v.swap = det v w := by
  simp only [det,Prod.fst_swap,Prod.snd_swap]
  ring

def mirror (F : Fan m) : Fan m where
  v i := (F.v i.rev).swap
  size := F.size
  construction := by
    have he : List.ofFn (fun i : Fin (m+1) => (F.v i.rev).swap) =
        (List.ofFn F.v).reverse.map Prod.swap := by
      apply List.ext_getElem
      · simp
      intro n h h'
      simp only [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,List.length_ofFn]
      congr 2
      ext
      simp [Fin.val_rev]
    rw [he]
    exact reversed _ F.construction
  first := by rw [Fin.rev_zero,F.last];rfl
  last := by rw [Fin.rev_last,F.first];rfl
  regular := fun i => by rw [Fin.rev_castSucc,Fin.rev_succ,det_swap,F.regular]

abbrev reverse (T : FanModel F W) : FanModel (mirror F) W where
  Y := T.Y
  f := T.f
  fac := T.fac
  E j := T.E j.rev
  distinct := T.distinct.comp (fun _ _ h => Fin.rev_inj.mp h)
  apart := by
    intro i j h
    exact (T.apart j.rev i.rev (by simp only [Fin.val_rev];omega)).symm

theorem total_reverse (T : FanModel F W) : (reverse T).total = FanBase.second F T.E := by
  exact Equiv.sum_comp (Fin.revPerm (n := m+1))
    (fun i => (F.v i).2 • (T.E i).divisor)

theorem second_reverse (T : FanModel F W) :
    FanBase.second (mirror F) (reverse T).E = T.total := by
  exact Equiv.sum_comp (Fin.revPerm (n := m+1))
    (fun i => (F.v i).1 • (T.E i).divisor)

theorem left_reverse (T : FanModel F W) (j : Fin (m+1)) :
    left (mirror F) (reverse T).E j.rev = right F T.E j := by
  unfold left right
  rw [← Equiv.sum_comp (Fin.revPerm (n := m+1))
    (fun i => if j < i then det (F.v j) (F.v i) • (T.E i).divisor else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if i < j.rev then det (F.v i.rev).swap (F.v j.rev.rev).swap •
    (T.E i.rev).divisor else 0) = _
  rw [Fin.rev_rev,det_swap]
  have hi : i < j.rev ↔ j < i.rev := by rw [← Fin.rev_lt_rev,Fin.rev_rev]
  simp only [hi,Fin.revPerm_apply]

theorem right_reverse (T : FanModel F W) (j : Fin (m+1)) :
    right (mirror F) (reverse T).E j.rev = left F T.E j := by
  unfold left right
  rw [← Equiv.sum_comp (Fin.revPerm (n := m+1))
    (fun i => if i < j then det (F.v i) (F.v j) • (T.E i).divisor else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if j.rev < i then det (F.v j.rev.rev).swap (F.v i.rev).swap •
    (T.E i.rev).divisor else 0) = _
  rw [Fin.rev_rev,det_swap]
  have hi : j.rev < i ↔ i.rev < j := by rw [← Fin.rev_lt_rev,Fin.rev_rev]
  simp only [hi,Fin.revPerm_apply]

theorem wall_reverse (T : FanModel F W) (w : Fin m) :
    wall (mirror F) (reverse T).E w.rev = wall F T.E w := by
  unfold wall
  rw [← Equiv.sum_comp (Fin.revPerm (n := m+1))
    (fun j => if j = 0 ∨ j = Fin.last m then 0 else if j ≤ w.rev.castSucc then
      left (mirror F) (reverse T).E j else right (mirror F) (reverse T).E j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : i.rev = 0 ∨ i.rev = Fin.last m ↔ i = 0 ∨ i = Fin.last m := by
    have h₁ : i.rev = 0 ↔ i = Fin.last m := by rw [← Fin.rev_last m,Fin.rev_inj]
    have h₂ : i.rev = Fin.last m ↔ i = 0 := by rw [← Fin.rev_zero m,Fin.rev_inj]
    rw [h₁,h₂,or_comm]
  have hi : i.rev ≤ w.rev.castSucc ↔ ¬i ≤ w.castSucc := by
    rw [← Fin.rev_succ,Fin.rev_le_rev]
    change w.val+1 ≤ i.val ↔ ¬ i.val ≤ w.val
    omega
  by_cases hx : i = 0 ∨ i = Fin.last m <;> by_cases hj : i ≤ w.castSucc <;>
    simp only [Fin.revPerm_apply,he,hi,hx,hj,ite_true,ite_false,not_true,not_false_eq_true,
      left_reverse,right_reverse]
  all_goals first | rfl | exact left_reverse T i | exact right_reverse T i

theorem wall_difference (T : FanModel F W) {o w : Fin m} (h : w.succ = o.castSucc) :
    wall F T.E w - wall F T.E o = right F T.E o.castSucc - left F T.E o.castSucc := by
  have hw : w.castSucc.val = w.val := rfl
  have hv : w.succ.val = w.val + 1 := rfl
  have h0 : (0 : Fin (m+1)).val = 0 := rfl
  unfold wall
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem o.castSucc (Finset.mem_univ _)]
  · rw [ite_eq_right (by have := Fin.castSucc_lt_last o;omega),
      ite_eq_right (by omega),ite_eq_right (by have := Fin.castSucc_lt_last o;omega),ite_eq_left le_rfl]
  intro j _ hj
  have he : j ≤ w.castSucc ↔ j ≤ o.castSucc := by omega
  simp only [he,sub_self]

end BCHM.Comparison.Sector
end
