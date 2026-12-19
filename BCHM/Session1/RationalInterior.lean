module

public import BCHM.Session1.RealDegree
public import BCHM.Session1.Linear
public import BCHM.Session5.Rational
import BCHM.Session2.Sections
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction of an open positivity test to integral Cartier classes.
The test set may be empty and the ambient space of tests need not have
finite dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} (π : X.S ⟶ U.S)

theorem scale_ample {A : Divisor X} (ha : Ample π A) {t : ℝ} (ht : 0 < t) :
    Ample π (t • A) := by
  obtain ⟨n,c,B,hB,rfl⟩ := ha
  exact ⟨n,fun i => t*c i,B,fun i => ⟨mul_pos ht (hB i).1,(hB i).2⟩,
    by simp only [Finset.smul_sum,mul_smul]⟩

theorem ample_sum {A B : Divisor X} (ha : Ample π A) (hb : Ample π B) :
    Ample π (A+B) := by
  obtain ⟨m,c,F,hF,rfl⟩ := ha
  obtain ⟨n,d,G,hG,rfl⟩ := hb
  refine ⟨m+1+n,Fin.append (m := m+1) (n := n+1) c d,
    Fin.append (m := m+1) (n := n+1) F G,?_,?_⟩
  · intro i
    induction i using Fin.addCases (m := m+1) (n := n+1) with
    | left j => simpa only [Fin.append_left] using hF j
    | right j => simpa only [Fin.append_right] using hG j
  · erw [Fin.sum_univ_add (a := m+1) (b := n+1)]
    simp only [Fin.append_left,Fin.append_right]


lemma commonMultiple {r : ℕ} (x : Fin r → ℝ) (hx : ∀ i, ∃ q : ℚ, x i = q) :
    ∃ (N : ℕ) (m : Fin r → ℤ), 0 < N ∧ ∀ i, (N : ℝ) * x i = m i := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  obtain ⟨N,m,hN,hm⟩ := clear_values x l
  refine ⟨N,m,Nat.pos_of_ne_zero hN,fun i => ?_⟩
  obtain ⟨q,hq⟩ := hx i
  have hq' : l (x i) = q := by simpa [Rat.smul_def,hl,← hq] using l.map_smul q (1 : ℝ)
  have hh := hm i
  rw [hq'] at hh
  rw [hq]
  exact_mod_cast hh

private lemma nearby_rational {n : ℕ} (c : Fin n → ℝ) {V : Set (Fin n → ℝ)}
    (hv : V ∈ 𝓝 c) (P : Set (Fin n → ℝ))
    (h : ∀ b ∈ V, (∀ i, ∃ q : ℚ, b i = q) → b ∈ P) :
    c ∈ convexHull ℝ P := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hv
  choose a ha ga using fun i => exists_rat_btwn (sub_lt_self (c i) hε)
  choose b hb gb using fun i => exists_rat_btwn (lt_add_of_pos_right (c i) hε)
  let S := (Finset.univ.image fun i => c i - a i) ∪ (Finset.univ.image fun i => b i - c i)
  apply Session5.rationalHull c S
  intro f hf hs hr
  refine h _ (hsub ?_) hr
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  intro i
  have ha' := hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j => c j - a j)
    (Finset.mem_univ i))) (sub_pos.mpr (ga i))
  have hb' := hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => b j - c j)
    (Finset.mem_univ i))) (sub_pos.mpr (hb i))
  rw [map_sub,Session5.linear_rat f hf] at ha' hb'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ha i,gb i]

private lemma ampleConvex {n : ℕ} (A : Fin n → Divisor X) :
    Convex ℝ {x : Fin n → ℝ | Ample π (∑ i, x i • A i)} := by
  intro x hx y hy a b ha hb h
  rcases eq_or_lt_of_le ha with rfl|ha'
  · rw [zero_add] at h
    simpa [h] using hy
  rcases eq_or_lt_of_le hb with rfl|hb'
  · rw [add_zero] at h
    simpa [h] using hx
  change Ample π (∑ i, (a*x i + b*y i) • A i)
  simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum]
  exact ample_sum π (scale_ample π hx ha') (scale_ample π hy hb')

theorem ampleInterior {n : ℕ} (c : Fin n → ℝ) (A : Fin n → Divisor X)
    (ha : ∀ i, Cartier (A i)) {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsCompact s)
    (v : T → Fin n → ℝ) (hv : ∀ i, Continuous fun t => v t i)
    (hp : ∀ t ∈ s, 0 < ∑ i, c i * v t i)
    (hi : ∀ b : Fin n → ℝ, Cartier (∑ i, b i • A i) →
      (∀ t ∈ s, 0 < ∑ i, b i * v t i) → Ample π (∑ i, b i • A i)) :
    Ample π (∑ i, c i • A i) := by
  let M : Set ((Fin n → ℝ) × T) := {p | 0 < ∑ i, p.1 i * v p.2 i}
  have ho : IsOpen M := isOpen_lt continuous_const (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((hv i).comp continuous_snd)))
  have hsub : ({c} : Set (Fin n → ℝ)) ×ˢ s ⊆ M := by
    rintro ⟨b,t⟩ ⟨rfl : b = c,ht⟩
    exact hp t ht
  obtain ⟨V,W,hV,_,hc,hw,hvw⟩ := generalized_tube_lemma isCompact_singleton hs ho hsub
  have hmem : V ∈ 𝓝 c := hV.mem_nhds (hc (Set.mem_singleton _))
  let P := {x : Fin n → ℝ | Ample π (∑ i, x i • A i)}
  change c ∈ P
  rw [← (show Convex ℝ P from ampleConvex π A).convexHull_eq]
  apply nearby_rational c hmem
  intro x hx hr
  obtain ⟨m,z,hm,hz⟩ := commonMultiple x hr
  have hpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := hi (fun i => m*x i) (Comparison.cartierSum _ _ fun i => by
    rw [hz,Int.cast_smul_eq_zsmul]; exact Comparison.cartierInt (ha i) _) (by
      intro t ht
      simp only [mul_assoc,← Finset.mul_sum]
      exact mul_pos hpos (hvw (show (x,t) ∈ V ×ˢ W from ⟨hx,hw ht⟩)))
  simp only [← smul_smul,← Finset.smul_sum] at h
  have h' := scale_ample π h (inv_pos.mpr hpos)
  rw [inv_smul_smul₀ hpos.ne'] at h'
  exact h'

end BCHM.Session1
end
