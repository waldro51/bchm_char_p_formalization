module

public import BCHM.Session3.GenericTreeThreshold
import Mathlib.Tactic.Linarith

/-! Iteration with a fixed threshold supremum over a marked subtree.
Only the initial interval of the normalized floor test is used. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] {T : Variety k} {X Y Z W : Chart T} {n : ℕ} {L : Chart T → Prop}

theorem Reach.inclusions (ha : Reach L Z X) :
    Z.A ⊆ X.A ∧ Z.C ⊆ X.C ∧ (∀ v, X.PrimeOrder v → Z.PrimeOrder v) ∧
      ∀ v d, X.Q v d → Z.Q v d := by
  obtain ⟨ha,-⟩ := ha
  induction ha with
  | refl => exact ⟨Set.Subset.rfl,Set.Subset.rfl,fun _ h => h,fun _ _ h => h⟩
  | tail _ e ih =>
    obtain ⟨hi,_,⟨s,_,_,_,_,he⟩,_,hp,hq⟩ := e.1
    refine ⟨ih.1.trans hi,?_,fun v h => ih.2.2.1 _ (hp v h),fun v d h => ih.2.2.2 _ _ (hq v d h)⟩
    rw [he]
    exact fun f hf => ⟨0,by simpa using ih.2.1 hf⟩

theorem Reach.bounds (H : Inputs T n L) (hZ : Live L Z) (ha : Reach L Z X)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    0 < top L X B.val ∧ top L X B.val ≤ top L Z B.val ∧
      ∀ W, Reach L X W → threshold W B.val ≤ top L X B.val := by
  obtain ⟨M,he,hM⟩ := rebase ha.1 B hb
  obtain ⟨hpos,-,hmax⟩ := bound H X ha.2 M hM
  rw [he] at hpos hmax
  refine ⟨hpos,csSup_le ⟨_,X,ha.2.refl,rfl⟩ ?_,hmax⟩
  rintro _ ⟨W,hw,rfl⟩
  exact (bound H Z hZ B hb).2.2 _ (ha.trans hw)

private theorem row_upper (H : Inputs T n L) (hZ : Live L Z) (ha : Reach L Z X)
    (hw : Reach L X W) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    {I : Finset T.F} (hI : GeneratesIdeal W I) (hi : I.Nonempty)
    (e : Transition W Y) (hy : Live L Y) (htest : FloorTest Y B I (top L X B.val)) :
    (Y.q:ℝ) ≤ B.val Y.v + top L X B.val * idealOrder W.m Y.v := by
  obtain ⟨hpos,-,hmax⟩ := Reach.bounds H hZ ha B hb
  obtain ⟨hA,_,hprime,hQ⟩ := (ha.trans hw).inclusions
  let M : Marks W :=
    ⟨B.count,B.f,fun i => ⟨hA (B.regular i).1,(B.regular i).2⟩,B.e,B.effective⟩
  have hM : Positive W M.val W.m 0 := by
    intro v hv d hd
    change B.val v + 0 * idealOrder W.m v < d
    simpa only [zero_mul,add_zero] using hb v (hprime v hv) d (hQ v d hd)
  have h := H.invert W Y e M I hi hI.2.1 hI.1 _ hpos htest
  refine H.round W Y e M hM _ hpos ?_ (hmax _ (hw.step e hy))
  intro v d s hq hp hv
  have eq (u : T.F → ℝ) (h : ∃ d, Y.Q u d) : idealOrder W.m u = idealOrder I u := by
    obtain ⟨d,h⟩ := h
    exact H.order hI hi (H.weight h) (fun f hf => H.nonnegative h _ (e.1 hf))
  rw [eq v ⟨_,hq⟩,eq Y.v ⟨_,H.fixed Y⟩]
  exact h v d s hq hp hv

theorem cofinal
    (H : Inputs T n L) (Z : Chart T) (hZ : Live L Z) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0)
    (floor : ∀ c > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      ∀ d, 0 < d → d ≤ c → FloorTest Y B I d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ X : Chart T, Reach L Z X →
      top L Z B.val - ρ < threshold X B.val →
      ∃ R : Tower B X (top L X B.val), ∀ i, Live L (R.Y i) := by
  let c := top L Z B.val
  obtain ⟨ρ,hρ,hρc,hfloor⟩ := floor c (bound H Z hZ B hb).1
  refine ⟨ρ,hρ,fun X hX ht => ?_⟩
  obtain ⟨M,he,hM⟩ := rebase hX.1 B hb
  obtain ⟨hpos,hsub,-⟩ := Reach.bounds H hZ hX B hb
  let S := {W : Chart T // Reach L X W}
  have next (i : ℕ) (W : S) :
      ∃ Y : S, Transition W.val Y.val ∧
        (∀ f ∈ X.C, -((i:ℝ)+1) ≤ X.v f → f ∈ Y.val.A) ∧
        (Y.val.q:ℝ) ≤ B.val Y.val.v + top L X B.val * idealOrder W.val.m Y.val.v := by
    obtain ⟨F,hF,hgen⟩ := pole_generators X (H.restore X) (i+1)
    have hmon := H.mono X W.val W.property.1 M hM
    rw [he] at hmon
    obtain ⟨Y,I,t,hs,hi,_,hreg,hy⟩ := select H (hX.trans W.property) B hb hρc
      (ht.trans_le hmon) F (hF.trans W.property.inclusions.2.1)
    have htest := hfloor _ _ _ _ hs _ hpos hsub
    obtain ⟨-,e,-,hI,-⟩ := hs
    refine ⟨⟨Y,W.property.step e hy⟩,e,fun f hf hv => ?_,
      row_upper H hZ hX W.property B hb hI hi e hy htest⟩
    exact hgen Y (W.property.inclusions.1.trans e.1) hreg f hf (by simpa using hv)
  choose g hg using next
  let W : ℕ → S := Nat.rec (motive := fun _ => S) ⟨X,hX.2.refl⟩ g
  exact ⟨⟨fun i => (W i).val,rfl,fun i => (hg i (W i)).1,fun i => (W i).property.2.1,
    fun i => (hg i (W i)).2.1,fun i => (hg i (W i)).2.2⟩,fun i => (W i).property.2⟩

end BCHM.Graphs.Generic.Tree

namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k}

theorem equalitySupport (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F)
    (c : ℝ) (h : Inverted Y B I c) (he : (Y.q:ℝ) = B Y.v + c*idealOrder I Y.v) :
    Supports Y B I c := by
  intro v d hq hp _
  have hq' := hq
  obtain ⟨a, s, _, hs, _⟩ := hq
  have hi := h v d s hq' hp hs
  rw [he, add_sub_cancel_left, sub_self, zero_mul] at hi
  linarith

end BCHM.Graphs.Generic
end
