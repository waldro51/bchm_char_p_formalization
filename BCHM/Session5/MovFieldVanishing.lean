module

public import BCHM.Session5.MovFieldGrowth
import BCHM.Session5.DesGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vanishing of mixed degrees for a sequence whose null curves
join very general pairs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.FieldJet
variable {k : Type u} [Field k] [IsAlgClosed k] {X F U : Variety k}
variable {π : X.S ⟶ U.S} {q : F.S ⟶ X.S} {hq : q ≫ X.toSpec = F.toSpec}
variable {H : Divisor F} {δ : ℝ} {r n : ℕ} {G : ℕ → Polarized π}

omit [IsAlgClosed k] in
lemma eventuallySmall {C : Curve F} (hc : NullImage G hq C) (r : ℕ) :
    ∀ᶠ i in atTop, ∃ (hn : ∃ x y, (C.f ≫ q) x ≠ (C.f ≫ q) y) (d : ℝ),
      GraphDegree (G i) (imageCurve hq C hn) d ∧ (r : ℝ)*d < 1 := by
  obtain ⟨hn,-,d,hd,ht⟩ := hc
  have h : Tendsto (fun i => (r : ℝ)*d i) atTop (𝓝 0) := by
    simpa using ht.const_mul (r : ℝ)
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun i hi => ⟨hn,d i,hd i,hi⟩

lemma incompatible {a n r B h : ℕ} (ha : 0 < a)
    (hr : 2*(n.factorial : ℝ)*B < r*δ)
    (hl : (a : ℝ)^n * r * δ ≤ 2*(n.factorial : ℝ)*h)
    (hu : h ≤ a^n*B) : False := by
  have hh : (h : ℝ) ≤ (a : ℝ)^n * B := by exact_mod_cast hu
  have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(n.factorial : ℝ) by positivity)
  have h'' := mul_lt_mul_of_pos_left hr (show (0 : ℝ) < (a : ℝ)^n by positivity)
  linarith only [h'',hl,h']

theorem vanishing (hπ : ProjectiveOver π) (G : ℕ → Polarized π)
    (hq : q ≫ X.toSpec = F.toSpec) (hv : ∀ x y, π (q x) = π (q y))
    (hf : IsNormal F.S) (hp : IsHProjective F.toSpec) (hr : Reach (NullImage G hq))
    (hh : AbsAmple H) {d : ℕ → ℝ}
    (hm : ∀ i, MixedDegree (G i) q H (d i)) (hd : ∀ i, 0 ≤ d i) :
    Tendsto d atTop (𝓝 0) := by
  have hdim : ∃ n : ℕ, topologicalKrullDim F.S = n := by
    obtain ⟨T,a,_,_,_,n,I,-⟩ := hm 0
    exact ⟨_,(modelDimension a).symm.trans I.dimension⟩
  obtain ⟨n,hn⟩ := hdim
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun i => hx.trans_le (hd i),?_⟩
  intro δ hδ
  by_contra he
  let I := {i : ℕ // δ ≤ d i}
  have : Nonempty I := by
    by_contra hi
    exact he (Eventually.of_forall fun i => lt_of_not_ge fun h => hi ⟨⟨i,h⟩⟩)
  let R := {r : ℕ // 0 < r}
  have : Nonempty R := ⟨⟨1,one_pos⟩⟩
  let A (i : I) (r : R) := Classical.choice
    (growth hπ (G i.val) hq hv hf hp hn hh hδ i.property (hm i.val) r.property)
  let S (j : I × R × ℕ) := (A j.1 j.2.1).series j.2.2
  obtain ⟨t,C,b,B,hC,hB⟩ := seriesBound hp _ hr hn H S
  obtain ⟨r,hr⟩ := exists_nat_gt (2 * (n.factorial : ℝ) * B / δ)
  have hr' := (div_lt_iff₀ hδ).mp hr
  have hr₀ : 0 < r := by
    exact Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hr)
  let s : R := ⟨r,hr₀⟩
  apply he
  filter_upwards [eventually_all.mpr fun j => eventuallySmall (hC j).1 r] with i hi
  by_contra! h
  let i' : I := ⟨i,h⟩
  let D := A i' s
  obtain ⟨m,hlo,hm⟩ := (D.lower.and (eventually_gt_atTop 0)).exists
  have hmul := Nat.mul_pos hm D.hl
  rw [← Nat.cast_mul] at hlo
  refine incompatible hmul hr' hlo (hB ⟨i',s,m⟩ _ hmul ?_)
  intro j
  obtain ⟨hj,d',hg,hg'⟩ := hi j
  exact D.low m hm (hC j).2 hg' hj hg

end BCHM.NV.FieldJet
end
