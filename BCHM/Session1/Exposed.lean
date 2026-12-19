module

import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-dimensional exposed-point approximation. Use finite unions of
compact convex pieces to separate a small neighborhood of an extreme point,
then maximize a strictly convex perturbation of the separating functional. -/

@[expose] public noncomputable section
open scoped Classical
open Set
namespace BCHM.Session1
variable {n : ℕ} {K T : Set (Fin n → ℝ)} {x : Fin n → ℝ}

private theorem join_compact (hK : IsCompact K) (hT : IsCompact T) :
    IsCompact (convexJoin ℝ K T) := by
  let F (z : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) := (1-z.2.2) • z.1 + z.2.2 • z.2.1
  have hF : Continuous F :=
    ((continuous_const.sub continuous_snd.snd).smul continuous_fst).add
      (continuous_snd.snd.smul continuous_snd.fst)
  have he : convexJoin ℝ K T = F '' (K ×ˢ (T ×ˢ Icc (0 : ℝ) 1)) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨a,ha,b,hb,hz⟩
      rw [segment_eq_image] at hz
      obtain ⟨t,ht,he⟩ := hz
      exact ⟨(a,b,t),⟨ha,hb,ht⟩,he⟩
    · rintro ⟨⟨a,b,t⟩,⟨ha,hb,ht⟩,rfl⟩
      exact ⟨a,ha,b,hb,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [he]
  exact (hK.prod (hT.prod isCompact_Icc)).image hF

private theorem finite_convex_cover {ι : Type*} (S : ι → Set (Fin n → ℝ))
    (hc : ∀ i, IsCompact (S i)) (hv : ∀ i, Convex ℝ (S i))
    (ht : Convex ℝ T) (hs : ∀ i, S i ⊆ T) (s : Finset ι) :
    ∃ B : Set (Fin n → ℝ), IsCompact B ∧ Convex ℝ B ∧ B ⊆ T ∧ ∀ i ∈ s, S i ⊆ B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,isCompact_empty,convex_empty,empty_subset _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,hB,hvB,htB,hsB⟩ := ih
    rcases B.eq_empty_or_nonempty with hb | hb
    · refine ⟨S i,hc i,hv i,hs i,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Subset.rfl
      exact (hsB j hj).trans (by rw [hb]; exact empty_subset _)
    rcases (S i).eq_empty_or_nonempty with hi | hi
    · refine ⟨B,hB,hvB,htB,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hi]; exact empty_subset _
      exact hsB j hj
    refine ⟨convexJoin ℝ B (S i),join_compact hB (hc i),hvB.convexJoin (hv i),
      convexJoin_subset htB (hs i) ht,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact subset_convexJoin_right hb
    exact (hsB j hj).trans (subset_convexJoin_left hi)

/-- Separate an extreme point from a compact part of the convex body that omits it. -/
private theorem separate_extreme (hc : IsCompact K) (hv : Convex ℝ K)
    (hx : x ∈ K.extremePoints ℝ) (ht : IsCompact T) (hs : T ⊆ K) (hn : x ∉ T) :
    ∃ (l : StrongDual ℝ (Fin n → ℝ)) (u : ℝ), (∀ z ∈ T, l z < u) ∧ u < l x := by
  have sep (y : T) : ∃ (l : StrongDual ℝ (Fin n → ℝ)) (r : ℝ), l x < r ∧ r < l y := by
    obtain ⟨l,h⟩ := geometric_hahn_banach_point_point
      (show x ≠ y.val from fun e => hn (e.symm ▸ y.property))
    exact ⟨l,exists_between h⟩
  choose l r hx' hy using sep
  let S (y : T) := K ∩ {w | r y ≤ l y w}
  obtain ⟨s,h⟩ := ht.elim_finite_subcover (fun y : T => {z | r y < l y z})
    (fun y => isOpen_lt continuous_const (l y).continuous)
    (fun y hyT => mem_iUnion.mpr ⟨⟨y,hyT⟩,hy ⟨y,hyT⟩⟩)
  have hS (y) : S y ⊆ K \ {x} := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hz,fun e => ?_⟩
    change z = x at e
    subst z
    exact (hx' y).not_ge hz'
  obtain ⟨B,hB,hvB,htB,hsB⟩ := finite_convex_cover S
    (fun y => hc.inter_right (isClosed_le continuous_const (l y).continuous))
    (fun y => hv.inter (convex_halfSpace_ge (l y).isLinear (r y)))
    ((hv.mem_extremePoints_iff_convex_sdiff.mp hx).2) hS s
  obtain ⟨L,u,hL,hxL⟩ := geometric_hahn_banach_closed_point hvB hB.isClosed
    (show x ∉ B from fun e => (htB e).2 rfl)
  refine ⟨L,u,fun y hyt => hL y ?_,hxL⟩
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (h hyt)
  change r i < l i y at hiy
  exact hsB i hi ⟨hs hyt,hiy.le⟩

private def sqSum (x : Fin n → ℝ) := ∑ i, x i ^ 2

private theorem tangent_lt {y z : Fin n → ℝ} (h : z ≠ y) :
    (∑ i, 2 * y i * z i) - (∑ i, 2 * y i * y i) < sqSum z - sqSum y := by
  unfold sqSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.sum_lt_sum
  · intro j _
    linarith [sq_nonneg (z j - y j)]
  exact ⟨i, Finset.mem_univ _, by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hi)]⟩

private theorem expand_dual (l : StrongDual ℝ (Fin n → ℝ)) (z : Fin n → ℝ) :
    (∑ i, l (Pi.single i 1) * z i) = l z := by
  have h : ∑ i, z i • (Pi.single i 1 : Fin n → ℝ) = z := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = l (∑ i, z i • (Pi.single i 1 : Fin n → ℝ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg l h

theorem exposed_near (hc : IsCompact K) (hv : Convex ℝ K)
    (hx : x ∈ K.extremePoints ℝ) (ht : IsCompact T) (hs : T ⊆ K) (hn : x ∉ T) :
    ∃ y ∈ K, y ∉ T ∧ ∃ c : Fin n → ℝ, ∀ z ∈ K, z ≠ y →
      (∑ i, c i * z i) < ∑ i, c i * y i := by
  obtain ⟨l,u,hl,hx'⟩ := separate_extreme hc hv hx ht hs hn
  have hq : Continuous (sqSum (n := n)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨M,hM⟩ := hc.bddAbove_image hq.continuousOn
  have h0 : 0 ≤ sqSum x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm := h0.trans (show sqSum x ≤ M from hM ⟨x,hx.1,rfl⟩)
  let b := (M+1)/(l x - u)
  have hb : 0 < b := div_pos (by linarith) (sub_pos.mpr hx')
  let f (z : Fin n → ℝ) := b * l z + sqSum z
  have hf : Continuous f := (continuous_const.mul l.continuous).add hq
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨x,hx.1⟩ hf.continuousOn
  have hy' : y ∉ T := by
    intro h
    have h₁ : f x ≤ f y := hmax hx.1
    have h₂ := mul_lt_mul_of_pos_left (hl y h) hb
    have h₃ : b * (l x - u) = M+1 := div_mul_cancel₀ _ (sub_pos.mpr hx').ne'
    have h₄ : sqSum y ≤ M := hM ⟨y,hy,rfl⟩
    unfold f at h₁
    linarith
  refine ⟨y,hy,hy',fun i => b * l (Pi.single i 1) + 2 * y i,fun z hz hne => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc b, ← Finset.mul_sum, expand_dual]
  have h₁ : f z ≤ f y := hmax hz
  unfold f at h₁
  linarith [tangent_lt hne]

end BCHM.Session1
end

