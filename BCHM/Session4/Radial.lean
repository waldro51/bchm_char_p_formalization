module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace BCHM.Session4.Radial
variable {ι : Type*}
local notation "V" => ι →₀ ℝ

/-- Eliminate one coefficient of a dependent nonnegative expression, keeping
its value and never introducing a new vector. -/
private theorem thin (P : Finset V) (B D : V) (w : V → ℝ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (he : ∑ i ∈ P, w i • (i - B) = D) :
    ∃ S ⊆ P, LinearIndepOn ℝ (fun i => i - B) (S : Set V) ∧
      ∃ c : V → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ ∑ i ∈ S, c i • (i - B) = D := by
  induction P using Finset.strongInduction generalizing w with
  | H P ih =>
    by_cases hi : LinearIndepOn ℝ (fun i => i - B) (P : Set V)
    · exact ⟨P, Finset.Subset.refl _, hi, w, hw, he⟩
    obtain ⟨f, hf, j, hj, hj'⟩ := not_linearIndepOn_finset_iff.mp hi
    have rel : ∃ g : V → ℝ, ∑ i ∈ P, g i • (i-B) = 0 ∧ ∃ i ∈ P, 0 < g i := by
      rcases hj'.lt_or_gt with h | h
      · exact ⟨fun i => -f i, by simp only [neg_smul, Finset.sum_neg_distrib, hf, neg_zero],
          j, hj, neg_pos.mpr h⟩
      · exact ⟨f, hf, j, hj, h⟩
    obtain ⟨g, hg, i, hi, hp⟩ := rel
    obtain ⟨a, ha, hm⟩ := (P.filter fun j => 0 < g j).exists_min_image
      (fun j => w j / g j) ⟨i, Finset.mem_filter.mpr ⟨hi, hp⟩⟩
    obtain ⟨haP, ha'⟩ := Finset.mem_filter.mp ha
    let r := w a / g a
    let c := fun j => w j - r * g j
    have hc : ∀ j ∈ P.erase a, 0 ≤ c j := by
      intro j hj
      have hj' := Finset.mem_of_mem_erase hj
      apply sub_nonneg.mpr
      by_cases h : 0 < g j
      · exact (le_div_iff₀ h).mp (hm j (Finset.mem_filter.mpr ⟨hj', h⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw a haP) ha'.le)
          (not_lt.mp h)).trans (hw j hj')
    have hca : c a = 0 := by simp [c, r, ha'.ne']
    have he' : ∑ j ∈ P.erase a, c j • (j - B) = D := by
      rw [Finset.sum_erase _ (by rw [hca, zero_smul])]
      simp only [c, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg,
        smul_zero, sub_zero, he]
    obtain ⟨S, hs, hli, hrep⟩ := ih _ (Finset.erase_ssubset haP) c hc he'
    exact ⟨S, hs.trans (Finset.erase_subset _ _), hli, hrep⟩

private theorem size (P S : Finset V) (B : V)
    (hb : B ∈ convexHull ℝ (P : Set V)) (hs : S ⊆ P)
    (hli : LinearIndepOn ℝ (fun i => i - B) (S : Set V)) :
    S.card ≤ Module.finrank ℝ (vectorSpan ℝ (P : Set V)) := by
  have : Module.Finite ℝ (vectorSpan ℝ (P : Set V)) :=
    finite_vectorSpan_of_finite ℝ P.finite_toSet
  let v (i : S) := i.val - B
  have hi : LinearIndependent ℝ v := hli
  have hle : Submodule.span ℝ (Set.range v) ≤ vectorSpan ℝ (P : Set V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (subset_affineSpan ℝ _ (show i.val ∈ (P : Set V) from hs i.property))
      (convexHull_subset_affineSpan _ hb)
  simpa only [finrank_span_eq_card hi, Fintype.card_coe] using Submodule.finrank_mono hle

/-- A compact simplex of independent directions is uniformly separated from
zero, measured by a coordinate that can depend on the point of the simplex. -/
private theorem separated (S : Finset V) (B : V)
    (hli : LinearIndepOn ℝ (fun i => i - B) (S : Set V)) :
    ∃ a : ℝ, 0 < a ∧ ∀ w : stdSimplex ℝ S, ∃ j : ι,
      a ≤ |(∑ i : S, w.val i • (i.val - B)) j| := by
  let W := stdSimplex ℝ S
  let f (w : W) := ∑ i : S, w.val i • (i.val - B)
  have hn (w : W) : ∃ j, 0 < |f w j| := by
    by_contra! h
    have hz : f w = 0 := Finsupp.ext fun j => abs_nonpos_iff.mp (h j)
    have hli' : LinearIndependent ℝ (fun i : S => i.val - B) := hli
    have hw := Fintype.linearIndependent_iff.mp hli' w.val hz
    have := w.property.2
    simp [hw] at this
  choose j hj using hn
  let U (w : W) := {v : W | |f w (j w)| / 2 < |f v (j w)|}
  have hU (w : W) : U w ∈ 𝓝 w := by
    have hc : Continuous (fun v : W => |f v (j w)|) := by
      simp only [f, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      exact (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const).abs
    exact hc.continuousAt (lt_mem_nhds (half_lt_self (hj w)))
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover U hU
  by_cases ht : T.Nonempty
  · refine ⟨T.inf' ht (fun w => |f w (j w)| / 2),
      (Finset.lt_inf'_iff ht).mpr fun w _ => half_pos (hj w), fun v => ?_⟩
    have hv : v ∈ ⋃ w ∈ T, U w := by rw [hT]; trivial
    obtain ⟨w, hw, h⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨j w, (Finset.inf'_le _ hw).trans (le_of_lt h)⟩
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v ∈ ⋃ w ∈ T, U w := by rw [hT]; trivial
    obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.mp hv
    exact (ht ⟨w, hw⟩).elim

private theorem shrink (P : Finset V) (B : V) (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ i ∈ P, ∀ j, |B j - ((1-r) • B + r • i) j| < ε := by
  have evt : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ P, ∀ j ∈ (B-i).support,
      |r * (B-i) j| < ε := by
    refine (eventually_all_finset P).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j hj => ?_
    have h : Continuous (fun r : ℝ => |r * (B-i) j|) := (continuous_id.mul continuous_const).abs
    exact (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show |(0 : ℝ) * (B-i) j| < ε by simpa))
  obtain ⟨r, hr, h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT one_pos).and evt).exists
  refine ⟨r, hr.1, hr.2.le, fun i hi j => ?_⟩
  have hj : |r * (B-i) j| < ε := by
    by_cases hmem : j ∈ (B-i).support
    · exact h i hi j hmem
    simpa only [Finsupp.notMem_support_iff.mp hmem, mul_zero, abs_zero] using he
  rw [show B j - ((1-r) • B + r • i) j = r * (B-i) j by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]; ring]
  exact hj

/-- Intersect each independent cone of directions with the simplex of
vectors whose coefficient sum is a fixed small number. The resulting
polytopes have codimension at least one in the original affine span. -/
theorem cover (P : Finset V) (B : V) (hb : B ∈ convexHull ℝ (P : Set V))
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset (Finset V), (∀ Q ∈ F,
      Module.finrank ℝ (vectorSpan ℝ (Q : Set V)) < Module.finrank ℝ (vectorSpan ℝ (P : Set V)) ∧
      ∀ G ∈ Q, G ∈ convexHull ℝ (P : Set V) ∧ ∀ j, |B j - G j| < ε) ∧
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
        ∀ D ∈ convexHull ℝ (P : Set V), D ≠ B → (∀ j, |B j - D j| < η) →
        ∃ Q ∈ F, ∃ G ∈ convexHull ℝ (Q : Set V),
          ∃ t : ℝ, 0 < t ∧ t < δ ∧ D = (1-t) • B + t • G := by
  obtain ⟨r, hr, hr', hsmall⟩ := shrink P B ε he
  let f := fun i : V => (1-r) • B + r • i
  let T := P.powerset.filter (fun S : Finset V => S.Nonempty ∧
    LinearIndepOn ℝ (fun i => i - B) (S : Set V))
  refine ⟨T.image (fun S => S.image f), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hsub, hne, hli⟩ := Finset.mem_filter.mp hS
    have hs := Finset.mem_powerset.mp hsub
    constructor
    · have hcard := size P S B hb hs hli
      have hc := finrank_vectorSpan_image_finset_le ℝ f S
        (show S.card = (S.card - 1) + 1 by have := hne.card_pos; omega)
      have := hne.card_pos
      omega
    · intro G hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      exact ⟨(convex_convexHull ℝ _ ) hb (subset_convexHull ℝ _ (hs hi))
        (sub_nonneg.mpr hr') hr.le (sub_add_cancel 1 r), hsmall i (hs hi)⟩
  · intro δ hδ
    have evt : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ S ∈ T, ∀ w : stdSimplex ℝ S, ∃ j : ι,
        η < δ * r * |(∑ i : S, w.val i • (i.val - B)) j| := by
      refine (eventually_all_finset T).mpr fun S hS => ?_
      obtain ⟨a, ha, hsep⟩ := separated S B (Finset.mem_filter.mp hS).2.2
      have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, η < δ * r * a :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT (mul_pos (mul_pos hδ hr) ha)) fun _ hi => hi.2
      filter_upwards [hη] with η hη w
      obtain ⟨j, hj⟩ := hsep w
      exact ⟨j, hη.trans_le (mul_le_mul_of_nonneg_left hj (mul_pos hδ hr).le)⟩
    have pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    obtain ⟨η, hη, hsep⟩ := (pos.and evt).exists
    refine ⟨η, hη, ?_⟩
    intro D hd hne hnear
    obtain ⟨w, hw, hw', hwd⟩ := Finset.mem_convexHull'.mp hd
    have hv : ∑ i ∈ P, w i • (i-B) = D - B := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwd, hw', one_smul]
    obtain ⟨S, hs, hli, c, hc, hc'⟩ := thin P B (D-B) w hw hv
    let m := ∑ i ∈ S, c i
    have hm : 0 < m := by
      refine lt_of_le_of_ne (Finset.sum_nonneg hc) ?_
      intro h
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hc).mp h.symm
      exact hne (sub_eq_zero.mp (hc'.symm.trans (Finset.sum_eq_zero fun i hi =>
        by rw [hz i hi, zero_smul])))
    have hS : S ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
      Finset.ne_empty_iff_nonempty.mp (fun h => by simp [m, h] at hm), hli⟩
    let x : stdSimplex ℝ S := ⟨fun i => c i.val / m,
      fun i => div_nonneg (hc _ i.property) hm.le, by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        rw [show ∑ i : S, c i.val = m from S.sum_attach c, mul_inv_cancel₀ hm.ne']⟩
    let Z := ∑ i : S, x.val i • (i.val - B)
    have hZ : m • Z = D - B := by
      dsimp only [Z, x]
      simp only [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hm.ne']
      exact (S.sum_attach (fun i => c i • (i-B))).trans hc'
    let G := ∑ i : S, x.val i • f i.val
    have hG : G ∈ convexHull ℝ ((S.image f : Finset V) : Set V) :=
      mem_convexHull_of_exists_fintype x.val (fun i : S => f i.val) x.property.1
        x.property.2 (fun i => Finset.mem_image_of_mem _ i.property) rfl
    have hf (i : V) : f i = B + r • (i-B) := by dsimp [f]; module
    have hG' : G = B + r • Z := by
      dsimp only [G, Z]
      simp only [hf, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, x.property.2, one_smul]
      rw [Finset.smul_sum]
      exact congrArg (B + ·) (Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
    refine ⟨S.image f, Finset.mem_image_of_mem _ hS, G, hG, m/r, div_pos hm hr, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hsep S hS x
      change η < δ * r * |Z j| at hj
      have hz : m * |Z j| < η := by
        rw [← abs_of_pos hm, ← abs_mul, ← smul_eq_mul, ← Finsupp.smul_apply, hZ,
          Finsupp.sub_apply, abs_sub_comm]
        exact hnear j
      exact (div_lt_iff₀ hr).mpr (lt_of_not_ge fun h =>
        (not_lt_of_ge (mul_le_mul_of_nonneg_right h (abs_nonneg (Z j)))) (hz.trans hj))
    · rw [hG', smul_add, smul_smul, div_mul_cancel₀ _ hr.ne', hZ]
      module

end BCHM.Session4.Radial
end
end
