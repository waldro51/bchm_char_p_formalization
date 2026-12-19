module
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Coordinates on a finite-rank space spanned by integer-valued
functions. A basis of evaluations over the rationals permits a single
denominator on the whole integral subgroup. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Classical
namespace BCHM.Session1.Lattice

variable {T I : Type*} {d : ℕ}

theorem chooseBasis (v : I → T → ℝ) {n : ℕ}
    (h : ∀ a : Fin n → I, ¬ LinearIndependent ℝ (v ∘ a)) :
    ∃ (r : ℕ) (a : Fin r → I), LinearIndependent ℝ (v ∘ a) ∧
      span ℝ (Set.range (v ∘ a)) = span ℝ (Set.range v) := by
  obtain ⟨κ,a,_,he,hi⟩ := exists_linearIndependent' ℝ v
  have : Finite κ := by
    by_contra hne
    have : Infinite κ := ⟨hne⟩
    let e : Fin n ↪ κ := Fin.valEmbedding.trans (Infinite.natEmbedding κ)
    exact h (a ∘ e) (hi.comp e e.injective)
  let := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨_,a ∘ e,hi.comp e e.injective,?_⟩
  rw [← he,← Function.comp_assoc,Set.range_comp,e.surjective.range_eq,Set.image_univ]

private lemma dualTests (v : Fin d → T → ℝ) (hi : LinearIndependent ℝ v)
    (hz : ∀ i t, ∃ z : ℤ, v i t = z) :
    ∃ (t : Fin d → T) (c : Fin d → Fin d → ℚ),
      ∀ i j : Fin d, ∑ l, (c j l : ℝ) * v i (t l) = if i = j then 1 else 0 := by
  choose z hz using hz
  let col (t : T) (i : Fin d) : ℚ := z i t
  have hspan : span ℚ (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let b := Pi.basisFun ℚ (Fin d)
    apply hf
    apply b.ext
    have h (i : Fin d) : (f (b i) : ℝ) = 0 := by
      apply Fintype.linearIndependent_iff.mp hi (fun i => (f (b i) : ℝ)) _ i
      ext t
      have ht : f (col t) = 0 := hker (Submodule.subset_span (Set.mem_range_self t))
      rw [← b.sum_repr (col t), map_sum] at ht
      have ht' := congrArg (fun q : ℚ => (q : ℝ)) ht
      simpa [b,col,Finset.sum_apply,mul_comm,hz] using ht'
    exact fun i => by simpa using h i
  have h := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range col)
  rw [hspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  obtain ⟨w,hw,hw',_⟩ := h
  choose t ht using hw
  have hc (j : Fin d) : (fun i : Fin d => if i = j then (1 : ℚ) else 0) ∈
      span ℚ (Set.range w) := by rw [hw']; exact mem_top
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hc j)
  refine ⟨t,c,fun i j => ?_⟩
  have he := congrArg (fun f : Fin d → ℚ => (f i : ℝ)) (hc j)
  simpa [Finset.sum_apply,← ht,col,hz,apply_ite] using he

def fromTests (t : Fin d → T) (c : Fin d → Fin d → ℚ) :
    (T → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun f j := ∑ l, (c j l : ℝ) * f (t l)
  map_add' f g := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a f := by ext; simp [Finset.mul_sum,mul_left_comm]

theorem coordinates (v : Fin d → T → ℝ) (hi : LinearIndependent ℝ v)
    (hz : ∀ i t, ∃ z : ℤ, v i t = z) :
    ∃ p : (T → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      (∀ i j, p (v i) j = if i = j then 1 else 0) ∧
      (∀ f ∈ span ℝ (Set.range v), f = ∑ i, p f i • v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ f : T → ℝ, (∀ t, ∃ z : ℤ, f t = z) →
        ∀ j, ∃ a : ℤ, (m : ℝ) * p f j = a := by
  obtain ⟨t,c,hc⟩ := dualTests v hi hz
  let p := fromTests t c
  have hp (i j) : p (v i) j = if i = j then 1 else 0 := hc i j
  refine ⟨p,hp,?_,?_⟩
  · intro f hf
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    apply Finset.sum_congr rfl
    intro i _
    simp [map_sum,Finset.sum_apply,hp]
  let m := ∏ j, ∏ i, (c j i).den
  have hm (j i) : ∃ z : ℤ, (m : ℝ) * c j i = z := by
    have h : (c j i).den ∣ m := (Finset.dvd_prod_of_mem (fun i => (c j i).den)
      (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    obtain ⟨u,hu⟩ := h
    refine ⟨(u : ℤ) * (c j i).num,?_⟩
    have he : (m : ℚ) * c j i = ((u : ℤ) * (c j i).num : ℤ) := by
      rw [hu,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (u : ℚ),
        mul_assoc,Rat.den_mul_eq_num]
    exact_mod_cast he
  choose a ha using hm
  refine ⟨m,Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _,fun f hf j => ?_⟩
  choose z hz using hf
  refine ⟨∑ i, a j i * z (t i),?_⟩
  change (m:ℝ) * ∑ i, (c j i : ℝ) * f (t i) = _
  simp only [Finset.mul_sum,← mul_assoc,ha,hz,Int.cast_sum,Int.cast_mul]

end BCHM.Session1.Lattice
end
