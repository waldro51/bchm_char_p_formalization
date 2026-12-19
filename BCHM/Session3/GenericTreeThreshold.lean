module

public import BCHM.Session3.GenericTree
import Mathlib.Tactic.Linarith

/-! The uniform bound and cofinal tower on the subtree consisting of
pointed charts with a bad character. The interval of rounded floor
tests is used at the supremum of the current subtree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] {T : Variety k} {X Y Z : Chart T} {n : ℕ} {L : Chart T → Prop}

structure Inputs (T : Variety k) (n : ℕ) (L : Chart T → Prop) : Prop where
  restore (Z : Chart T) : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1
  minimum (Z : Chart T) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ r : ℚ, 0 < r ∧ IsLeast (Ratios Z B.val) (r:ℝ)
  mono (Z Y : Chart T) (ha : Descendant Z Y) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    threshold Z B.val ≤ threshold Y B.val
  generators (Z : Chart T) : ∃ I : Finset T.F, I.Nonempty ∧ GeneratesIdeal Z I
  below (Z : Chart T) (B : Marks Z) (hb : Positive Z B.val Z.m 0) (I : Finset T.F)
      (hi : I.Nonempty) (hI : GeneratesIdeal Z I) (t : ℚ) (ht : 0 < t)
      (hle : (t:ℝ) < threshold Z B.val) : Positive Z B.val I t
  step (Z : Chart T) (hf : Live L Z)
      (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
      (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
      (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t) :
      ∃ Y : Chart T, Live L Y ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
        (F : Set T.F) ⊆ Y.A ∧
        0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q
  budget (Z Y : Chart T) (ha : Transition Z Y)
      (B : Marks Z) (I : Finset T.F) (hi : (I : Set T.F) ⊆ Z.m)
      (t : ℚ) (ht : 0 < t) (hm : MarkedPair Y B I t)
      (ho : 0 < idealOrder I Y.v) (hc : B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q) :
      (t:ℝ) ≤ 2*((n:ℝ)-1)
  invert (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
      (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
      (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c) : Inverted Y B.val I c
  round (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
      (hb : Positive Z B.val Z.m 0) (c : ℝ) (hc : 0 < c)
      (h : Inverted Y B.val Z.m c) (ht : threshold Y B.val ≤ c) :
      (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder Z.m Y.v
  order {Z : Chart T} {I : Finset T.F} (hI : GeneratesIdeal Z I)
      (hi : I.Nonempty) {v : T.F → ℝ} (hw : Weight T v) (hv : NonnegativeOn Z.A v) :
      idealOrder Z.m v = idealOrder I v
  fixed (Y : Chart T) : Y.Q Y.v Y.q
  weight {Y : Chart T} {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) : Weight T v
  nonnegative {Y : Chart T} {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) : NonnegativeOn Y.A v

theorem rebase (ha : Descendant Z X) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ M : Marks X, M.val = B.val ∧ Positive X M.val X.m 0 := by
  induction ha with
  | refl => exact ⟨B,rfl,hb⟩
  | @tail W X _ h ih =>
    obtain ⟨M,he,hm⟩ := ih
    obtain ⟨hA,_,_,_,hprime,hQ⟩ := h.1
    let M' : Marks X :=
      ⟨M.count,M.f,fun i => ⟨hA (M.regular i).1,(M.regular i).2⟩,M.e,M.effective⟩
    refine ⟨M',he,fun v hv d hd => ?_⟩
    change M.val v + 0 * idealOrder X.m v < d
    simpa only [zero_mul,add_zero] using hm v (hprime v hv) d (hQ v d hd)

theorem base_positive (H : Inputs T n L) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    0 < threshold Z B.val := by
  obtain ⟨s,hs,h⟩ := H.minimum Z B hb
  rw [threshold,h.csInf_eq]
  exact_mod_cast hs

theorem bound (H : Inputs T n L) (Z : Chart T) (hZ : Live L Z) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) :
    0 < top L Z B.val ∧ top L Z B.val ≤ 2*((n:ℝ)-1) ∧
      ∀ X, Reach L Z X → threshold X B.val ≤ top L Z B.val := by
  let values := {s : ℝ | ∃ X, Reach L Z X ∧ s = threshold X B.val}
  have hm : threshold Z B.val ∈ values := ⟨Z,hZ.refl,rfl⟩
  have hu : ∀ s ∈ values, s ≤ 2*((n:ℝ)-1) := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨M,he,hM⟩ := rebase hX.1 B hb
    rw [← he]
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (max_lt (base_positive H M hM) h)
    obtain ⟨ht0,hlt⟩ := max_lt_iff.mp ht
    have htq := Rat.cast_pos.mp ht0
    obtain ⟨I,hi,hI⟩ := H.generators X
    obtain ⟨Y,_,ha,hp,_,ho,hq⟩ := H.step X hX.2 ∅ (by simp) M I hi
      hI.2.1 hI.1 t htq (H.below X M hM I hi hI t htq ht')
    exact hlt.not_ge (H.budget X Y ha M I hI.1 t htq hp ho hq)
  have hbd : BddAbove values := ⟨_,hu⟩
  exact ⟨(base_positive H B hb).trans_le (le_csSup hbd hm),csSup_le ⟨_,hm⟩ hu,
    fun X hX => le_csSup hbd ⟨X,hX,rfl⟩⟩

theorem select (H : Inputs T n L) (ha : Reach L Z X)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0) {c ρ : ℝ} (hc : ρ < c)
    (h : c-ρ < threshold X B.val) (F : Finset T.F) (hF : (F : Set T.F) ⊆ X.C) :
    ∃ Y I t, Selected B X Y I t c ρ ∧ I.Nonempty ∧ 0 < idealOrder I Y.v ∧
      (F : Set T.F) ⊆ Y.A ∧ Live L Y := by
  obtain ⟨hA,hprime,hQ⟩ : Z.A ⊆ X.A ∧ (∀ v, X.PrimeOrder v → Z.PrimeOrder v) ∧
      ∀ v d, X.Q v d → Z.Q v d := by
    have hx := ha.1
    clear ha h hF
    induction hx with
    | refl => exact ⟨Set.Subset.rfl,fun _ h => h,fun _ _ h => h⟩
    | tail _ e ih =>
      obtain ⟨hi,_,_,_,hp,hq⟩ := e.1
      exact ⟨ih.1.trans hi,fun v hv => ih.2.1 _ (hp v hv),fun v d hv => ih.2.2 _ _ (hq v d hv)⟩
  let M : Marks X :=
    ⟨B.count,B.f,fun i => ⟨hA (B.regular i).1,(B.regular i).2⟩,B.e,B.effective⟩
  have hM : Positive X M.val X.m 0 := by
    intro v hv d hd
    change B.val v + 0 * idealOrder X.m v < d
    simpa only [zero_mul,add_zero] using hb v (hprime v hv) d (hQ v d hd)
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn h
  have htq : 0 < t := Rat.cast_pos.mp ((sub_pos.mpr hc).trans ht)
  obtain ⟨I,hi,hI⟩ := H.generators X
  obtain ⟨Y,hf,e,hp,hreg,ho,hq⟩ := H.step X ha.2 F hF M I hi
    hI.2.1 hI.1 t htq (H.below X M hM I hi hI t htq ht')
  exact ⟨Y,I,t,⟨ha.1,e,hf.1,hI,ht,ht',hp,hq⟩,hi,ho,hreg,hf⟩

end BCHM.Graphs.Generic.Tree
end
