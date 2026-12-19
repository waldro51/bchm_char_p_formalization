module

public import BCHM.Session2.WallJoint
public import BCHM.Session2.Primitive
import BCHM.Session2.PencilExpansion
import BCHM.Session2.LocalOrders
import BCHM.Session2.InitialForm
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At the minimum weight for an interior label, either neighboring label separates the remaining terms strictly by the determinant identity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {f : X.F}

def mon (C : Crossing D) (p : Modification R.Y X) (i j : ℕ) : R.Y.F :=
  p.pull C.t ^ i * p.pull C.u ^ j

theorem mon_ne (C : Crossing D) (p : Modification R.Y X) (i j : ℕ) : mon C p i j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1))

theorem ofLabel (a : InitialMap C R p) (l : Fin (r+1)) (i j : ℕ) :
    ord (R.E l) (mon C p i j) = (((F.v l).1*i + (F.v l).2*j : ℕ) : ℤ) := by
  have ht := a.firstValue l
  have hu := a.secondValue l
  unfold ord at ht hu
  rw [mon,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1)),Scheme.ord_pow,Scheme.ord_pow,ht,hu]
  push_cast
  ring

theorem increasing (i j l m : ℕ)
    (hw : (F.v o.castSucc).1*l + (F.v o.castSucc).2*m =
      (F.v o.castSucc).1*i + (F.v o.castSucc).2*j)
    (ha : 0 < (F.v o.castSucc).1) (h : m < j) :
    (F.v o.succ).1*l + (F.v o.succ).2*m < (F.v o.succ).1*i + (F.v o.succ).2*j := by
  have eq : ((F.v o.castSucc).1:ℤ)*l + (F.v o.castSucc).2*(m:ℤ) =
      ((F.v o.castSucc).1:ℤ)*i + (F.v o.castSucc).2*(j:ℤ) := by exact_mod_cast hw
  have hd := F.regular o
  unfold det at hd
  have he : ((F.v o.castSucc).1:ℤ) *
      (((F.v o.succ).1:ℤ)*i + (F.v o.succ).2*(j:ℤ) -
       (((F.v o.succ).1:ℤ)*l + (F.v o.succ).2*(m:ℤ))) = (j:ℤ)-m := by
    linear_combination -((F.v o.succ).1:ℤ) * eq + ((j:ℤ)-m)*hd
  have hh := pos_of_mul_pos_right (he.symm ▸ (sub_pos.mpr (Int.ofNat_lt.mpr h))) (Int.natCast_nonneg _)
  exact_mod_cast (sub_pos.mp hh)

section
variable (T : Joint C R p o)
include T

theorem ofOther (Q : Prime R.Y) (hq : Q.val ⤳ T.y) (he : R.E o.castSucc ≠ Q)
    (hn : R.E o.succ ≠ Q) (i j : ℕ) : ord Q (mon C p i j) = 0 := by
  obtain ⟨ht,hu⟩ := T.orders Q hq he hn
  unfold ord at ht hu
  rw [mon,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1)),Scheme.ord_pow,Scheme.ord_pow,ht,hu]
  simp

end

structure Neighbor (T : Joint C R p o) (w : Fin (r+1)) where
  y : R.Y.S
  base : p.f y = C.x
  left : (R.E o.castSucc).val ⤳ y
  right : (R.E w).val ⤳ y
  independent : det (F.v o.castSucc) (F.v w) ≠ 0
  off : ∀ Q : Prime R.Y, Q.val ⤳ y → R.E o.castSucc ≠ Q → R.E w ≠ Q →
    ∀ i j, ord Q (mon C p i j) = 0

def after (T : Joint C R p o) : Neighbor T o.succ :=
  ⟨T.y,T.base,T.left,T.right,(F.regular o).trans_ne one_ne_zero,T.ofOther⟩

namespace Neighbor
variable {T : Joint C R p o} {w : Fin (r+1)} (N : Neighbor T w)
include N

theorem separate {i j l m : ℕ}
    (h : (F.v o.castSucc).1*l+(F.v o.castSucc).2*m=(F.v o.castSucc).1*i+(F.v o.castSucc).2*j)
    (h' : (F.v w).1*l+(F.v w).2*m=(F.v w).1*i+(F.v w).2*j) :
    l = i ∧ m = j := by
  have e : ((F.v o.castSucc).1:ℤ)*l+(F.v o.castSucc).2*m =
      ((F.v o.castSucc).1:ℤ)*i+(F.v o.castSucc).2*j := by exact_mod_cast h
  have e' : ((F.v w).1:ℤ)*l+(F.v w).2*m =
      ((F.v w).1:ℤ)*i+(F.v w).2*j := by exact_mod_cast h'
  have eq : det (F.v o.castSucc) (F.v w) * (l-i:ℤ) = 0 := by
    unfold det
    linear_combination ((F.v w).2:ℤ)*e - ((F.v o.castSucc).2:ℤ)*e'
  have eq' : det (F.v o.castSucc) (F.v w) * (m-j:ℤ) = 0 := by
    unfold det
    linear_combination -((F.v w).1:ℤ)*e + ((F.v o.castSucc).1:ℤ)*e'
  have := (mul_eq_zero.mp eq).resolve_left N.independent
  have := (mul_eq_zero.mp eq').resolve_left N.independent
  omega

theorem other (i j l m : ℕ) (hw : (F.v o.castSucc).1*l+(F.v o.castSucc).2*m ≤ (F.v o.castSucc).1*i+(F.v o.castSucc).2*j)
    {s : G.G.F} (hf : G.reduces f s)
    (h : (F.v o.castSucc).1*l+(F.v o.castSucc).2*m = (F.v o.castSucc).1*i+(F.v o.castSucc).2*j → s ≠ 0 → (F.v w).1*l+(F.v w).2*m < (F.v w).1*i+(F.v w).2*j) :
    p.pull f * (mon C p i j / mon C p l m) ∈ van N.y ⊔ van (R.E o.castSucc).val := by
  let v := mon C p i j / mon C p l m
  have hv : v ≠ 0 := div_ne_zero (mon_ne C _ _ _) (mon_ne C _ _ _)
  have he : ord (R.E o.castSucc) v = (((F.v o.castSucc).1*i+(F.v o.castSucc).2*j : ℕ):ℤ) - (((F.v o.castSucc).1*l+(F.v o.castSucc).2*m : ℕ):ℤ) := by
    rw [show ord (R.E o.castSucc) v = ord (R.E o.castSucc) (mon C p i j) -
      ord (R.E o.castSucc) (mon C p l m) from Scheme.ord_div _ (mon_ne C p i j) (mon_ne C p l m),
      ofLabel T.start,ofLabel T.start]
  have hreg := residue p N.base hf
  have hex := residue p T.exc hf
  by_cases hzero : p.pull f = 0
  · rw [hzero,zero_mul]; exact zero_mem _
  have hz := mul_ne_zero hzero hv
  rcases eq_or_ne s 0 with rfl|hs
  · apply (le_sup_right : van (R.E o.castSucc).val ≤ van N.y ⊔ van (R.E o.castSucc).val)
    apply (atPrime T.start.normal hz).mpr
    have hp := (atPrime T.start.normal hzero).mp (hex.2.mpr rfl)
    change 1 ≤ ord (R.E o.castSucc) (p.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hp he; omega
  rcases hw.eq_or_lt with heq|hlt
  · apply (le_sup_left : van N.y ≤ van N.y ⊔ van (R.E o.castSucc).val)
    have hlt := h heq hs
    have hpos : 1 ≤ ord (R.E w) v := by
      rw [show ord (R.E w) v = ord (R.E w) (mon C p i j) -
          ord (R.E w) (mon C p l m) from Scheme.ord_div _ (mon_ne C p i j) (mon_ne C p l m),
        ofLabel T.start,ofLabel T.start]
      omega
    have hv' : Reg N.y v := regOfLocal T.start.normal (.inr fun Q hq => by
      rw [Finsupp.zero_apply,add_zero]
      apply Int.cast_nonneg
      by_cases hE : R.E o.castSucc = Q
      · subst Q;omega
      by_cases hN : R.E w = Q
      · subst Q;omega
      rw [show ord Q v = ord Q (mon C p i j) - ord Q (mon C p l m) from
        Scheme.ord_div _ (mon_ne C p i j) (mon_ne C p l m),N.off Q hq hE hN,
        N.off Q hq hE hN]
      exact sub_nonneg_of_le le_rfl)
    have hr : Reg N.y (p.pull f * v) := by
      obtain ⟨u,hu⟩ := hreg.1
      obtain ⟨t,ht⟩ := hv'
      exact ⟨u*t,by rw [map_mul,hu,ht]⟩
    refine vanOfPrime T.start.normal N.right hr ((atPrime T.start.normal hz).mpr ?_)
    have hnn := nonnegative hreg.1 N.right
    change 1 ≤ ord (R.E w) (p.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hnn hpos; omega
  · apply (le_sup_right : van (R.E o.castSucc).val ≤ van N.y ⊔ van (R.E o.castSucc).val)
    have hp := nonnegative hreg.1 N.left
    apply (atPrime T.start.normal hz).mpr
    change 1 ≤ ord (R.E o.castSucc) (p.pull f * v)
    rw [ord,Scheme.ord_mul hzero hv]
    unfold ord at hp he; omega

theorem isolate {d l m : ℕ} {c : ℕ → ℕ → G.G.F}
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2 d f c)
    (he : (F.v o.castSucc).1*l+(F.v o.castSucc).2*m = d) (hc : c l m ≠ 0)
    (hmin : ∀ i j, (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d → c i j ≠ 0 → (F.v w).1*l+(F.v w).2*m ≤ (F.v w).1*i+(F.v w).2*j) :
    ∃ z, p.pull f = z * mon C p l m ∧ z ≠ 0 ∧ ord (R.E o.castSucc) z = 0 ∧ z ∉ van N.y := by
  obtain ⟨M,w,hd,hw,hf⟩ := h
  obtain ⟨ha,hb'⟩ := T.pos
  have hl : l < M := by have := Nat.le_mul_of_pos_left l ha; omega
  have hm : m < M := by have := Nat.le_mul_of_pos_left m hb'; omega
  let i₀ : Fin M × Fin M := (⟨l,hl⟩,⟨m,hm⟩)
  let z (i j : ℕ) := p.pull (w i j) * (mon C p i j / mon C p l m)
  let q (i : Fin M × Fin M) := z i.1.val i.2.val
  have hq : q i₀ = p.pull (w l m) := by simp [q,i₀,z,div_self (mon_ne C p l m)]
  have hn (i : Fin M × Fin M) (hi : i ≠ i₀) : q i ∈ van N.y ⊔ van (R.E o.castSucc).val := by
    rcases lt_or_ge ((F.v o.castSucc).1*i.1.val + (F.v o.castSucc).2*i.2.val) d with hlt|hge
    · simp [q,z,(hw _ _).2 hlt]
    apply other N _ _ _ _ (he.le.trans hge) (hw _ _).1
    intro heq hs
    have hw' := heq.symm.trans he
    have hlo := hmin _ _ hw' hs
    refine lt_of_le_of_ne hlo fun he' => hi ?_
    obtain ⟨e₁,e₂⟩ := N.separate heq he'
    exact Prod.ext (Fin.ext e₁.symm) (Fin.ext e₂.symm)
  have hreg := residue p N.base (hw l m).1
  have hmin := uniqueMinimum T.start.normal N.left q i₀ (by rw [hq]; exact hreg.1)
    (by rw [hq,hreg.2]; exact hc) hn
  have heq : p.pull f = (∑ i, q i) * mon C p l m := by
    rw [hf,map_sum,Fintype.sum_prod_type,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (p.pull (w i.val j.val) * (mon C p i.val j.val / mon C p l m)) * mon C p l m
    rw [mul_assoc (p.pull (w i.val j.val)),div_mul_cancel₀ _ (mon_ne C p l m)]
    simp only [mon,map_mul,map_pow,mul_assoc]
  refine ⟨_,heq,hmin.1,hmin.2,?_⟩
  intro hv
  have hs : (∑ i, q i) - q i₀ ∈ van N.y ⊔ van (R.E o.castSucc).val := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i₀)]
    exact AddSubgroup.sum_mem _ (fun i hi => hn i (Finset.mem_erase.mp hi).1)
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hs
  have hb' : Reg N.y b := by
    have he' : b = (∑ i, q i) - q i₀ - a := by rw [← he,add_sub_cancel_left]
    rw [he',hq]
    exact (InitialForm.germs N.y).sub_mem
      ((InitialForm.germs N.y).sub_mem (regular hv) hreg.1) (regular ha)
  have hmem := vanOfPrime T.start.normal N.left hb' hb
  have hmem' := add_mem ha hmem
  rw [he] at hmem'
  have hq' := sub_mem hv hmem'
  rw [sub_sub_cancel,hq,hreg.2] at hq'
  exact hc hq'

end Neighbor

variable (T : Joint C R p o)
include T

theorem isolate {d l m : ℕ} {c : ℕ → ℕ → G.G.F}
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2 d f c)
    (he : (F.v o.castSucc).1*l+(F.v o.castSucc).2*m = d) (hc : c l m ≠ 0)
    (hmin : ∀ i j, (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d → c i j ≠ 0 → m ≤ j) :
    ∃ z, p.pull f = z * mon C p l m ∧ z ≠ 0 ∧ ord (R.E o.castSucc) z = 0 ∧ z ∉ van T.y := by
  apply T.after.isolate h he hc
  intro i j h' h''
  rcases (hmin i j h' h'').eq_or_lt with h₁|h₁
  · subst j
    have hh : l = i := Nat.eq_of_mul_eq_mul_left T.pos.1 (Nat.add_right_cancel (he.trans h'.symm))
    rw [hh]
  exact (increasing i j l m (he.trans h'.symm) T.pos.1 h₁).le

theorem order (G : Cut C) (d : ℕ) (c : ℕ → ℕ → G.G.F)
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2 d f c)
    (hne : ∃ i j, (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d ∧ c i j ≠ 0) :
    f ≠ 0 ∧ ord (R.E o.castSucc) (p.pull f) = (d : ℤ) := by
  have hh : ∃ j i, (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d ∧ c i j ≠ 0 := by
    obtain ⟨i,j,h⟩ := hne; exact ⟨j,i,h⟩
  obtain ⟨i,he,hc⟩ := Nat.find_spec hh
  obtain ⟨z,hz,hz',ho,_⟩ := T.isolate h he hc (fun i j h h' => Nat.find_min' hh ⟨i,h,h'⟩)
  have hf' := mul_ne_zero hz' (mon_ne C p i (Nat.find hh))
  refine ⟨fun h => hf' (by rw [← hz,h,map_zero]),?_⟩
  have hm := ofLabel T.start o.castSucc i (Nat.find hh)
  rw [he] at hm
  unfold ord at ho hm ⊢
  rw [hz,Scheme.ord_mul hz' (mon_ne C p _ _),hm,ho,zero_add]

open PencilExpansion in
theorem expand (G : Cut C)
    (hf : Reg C.x f) (d : ℕ) (ho : (d:ℤ) ≤ ord (R.E o.castSucc) (p.pull f)) :
    ∃ c, Initial G (F.v o.castSucc).1 (F.v o.castSucc).2 d f c := by
  obtain ⟨ha,hb'⟩ := T.pos
  change Filtered G (F.v o.castSucc).1 (F.v o.castSucc).2 d f
  induction d with
  | zero => simpa using mono (a := (F.v o.castSucc).1) (b := (F.v o.castSucc).2) (d := 0) G hf 0 0 (by simp)
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    have hzero (i j : ℕ) (h : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d) : c i j = 0 := by
      by_contra hu
      have := (T.order G d c hc ⟨i,j,h,hu⟩).2
      omega
    obtain ⟨M,w,_,hw,he⟩ := hc
    rw [he]
    refine sum _ fun i _ => sum _ fun j _ => ?_
    have hreg : Reg C.x (w i j) := by
      obtain ⟨z,hz,_⟩ := (hw i j).1
      exact ⟨_,hz⟩
    by_cases ht : d < (F.v o.castSucc).1*i+(F.v o.castSucc).2*j
    · exact mono G hreg _ _ ht
    have hz : G.reduces (w i j) 0 := by
      rcases lt_or_eq_of_le (not_lt.mp ht) with h|h
      · rw [(hw i j).2 h];exact ⟨0,map_zero _,map_zero _⟩
      rw [← hzero i j h]; exact (hw i j).1
    obtain ⟨r,s,hr,hs,he'⟩ := split hz
    rw [he',show (r*C.t+s*C.u)*C.t^i*C.u^j =
      r*C.t^(i+1)*C.u^j+s*C.t^i*C.u^(j+1) by ring]
    by_cases hlt : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j < d
    · rw [← (show (r*C.t+s*C.u)*C.t^i*C.u^j =
        r*C.t^(i+1)*C.u^j+s*C.t^i*C.u^(j+1) by ring),← he',(hw i j).2 hlt,zero_mul,zero_mul]
      exact ⟨0,d+2,0,by omega,fun i j => ⟨⟨0,map_zero _,map_zero _⟩,fun _ => rfl⟩,by simp⟩
    exact add (mono G hr _ _ (by rw [Nat.mul_succ];omega))
      (mono G hs _ _ (by rw [Nat.mul_succ];omega))

end BCHM.Comparison.WallChart.Joint
end
