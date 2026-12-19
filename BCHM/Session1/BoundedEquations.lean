module

import BCHM.Session3.Frames
public import BCHM.Session1.BoundedHilbert
public import BCHM.Session1.BoundedUltra
import BCHM.Session1.BoundedLoss
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To bound a chart ideal, project to each remaining coordinate together
with a fixed independent tuple. The chart ideal is minimal over the ideal
of the projected equations: any smaller prime gives a domain algebraic
over the same polynomial ring, and therefore cannot specialize further. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.Bounded.EquationsBound
variable {k F A : Type u} [Field k] [Field F] [Algebra k F] [CommRing A] [IsDomain A] [Algebra k A]
  {n m : ℕ}

def added (t : Fin m → Fin n) (j : Fin n) : Fin (m+1) → Fin n := Fin.cons j t

theorem added_algebraic (y : Fin n → A) (t : Fin m → Fin n) (ht : AlgebraicIndependent k (y ∘ t))
    (j : Fin n) (hj : ¬AlgebraicIndependent k (y ∘ added t j)) :
    IsAlgebraic (Algebra.adjoin k (Set.range (y ∘ t))) (y j) := by
  by_contra h
  have ha := (ht.option_iff_transcendental (y j)).mpr h
  let e : Fin (m+1) → Option (Fin m) := Fin.cases none some
  have he : Function.Injective e := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [e]
  apply hj
  convert ha.comp e he using 1
  funext i
  cases i using Fin.cases <;> simp [e,added]

theorem injective (v : A →ₐ[k] F) (y : Fin n → A) (hy : Function.Surjective (aeval (R := k) y))
    (t : Fin m → Fin n) (ht : AlgebraicIndependent k (v ∘ y ∘ t))
    (h : ∀ j, ¬AlgebraicIndependent k (y ∘ added t j)) :
    Function.Injective v := by
  let R := Algebra.adjoin k (Set.range (y ∘ t))
  have ht' := ht.of_comp v
  have hx : ∀ i, IsAlgebraic R (y i) := fun i => added_algebraic y t ht' i (h i)
  have halg : Algebra.IsAlgebraic R A := by
    constructor
    intro a
    apply (Algebra.isAlgebraic_adjoin_iff (R := R) (s := Set.range y)).mpr (by
      rintro _ ⟨i,rfl⟩; exact hx i)
    have hle : Algebra.adjoin k (Set.range y) ≤
        (Algebra.adjoin R (Set.range y)).restrictScalars k := Algebra.adjoin_le
          (fun _ h => Algebra.subset_adjoin h)
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact hy a)
  have hin (x : R) (h : v x = 0) : x = 0 := by
    obtain ⟨p,hp⟩ : x.val ∈ (aeval (R := k) (y ∘ t)).range := by
      rw [aeval_range]; exact x.property
    change aeval (R := k) (y ∘ t) p = x.val at hp
    have hp' : aeval (R := k) (v ∘ y ∘ t) p = 0 := by
      change aeval (R := k) (fun j => v ((y ∘ t) j)) p = 0
      rw [← comp_aeval_apply,hp,h]
    apply Subtype.ext
    rw [← hp,algebraicIndependent_iff.mp ht p hp',map_zero]
    rfl
  refine (injective_iff_map_eq_zero v).mpr fun a ha => ?_
  by_contra hn
  obtain ⟨b,hb,hd⟩ := (halg.isAlgebraic a).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  apply hb
  apply hin
  exact zero_dvd_iff.mp (ha ▸ map_dvd v hd)

theorem minimal (x : Fin n → F) (t : Fin m → Fin n)
    (ht : AlgebraicIndependent k (x ∘ t))
    (g : Fin n → Poly (m+1) k) (hg : ∀ j, g j ≠ 0)
    (he : ∀ j, aeval (x ∘ added t j) (g j) = 0) :
    RingHom.ker (aeval (R := k) x).toRingHom ∈
      (Ideal.span (Set.range (fun j => rename (added t j) (g j)))).minimalPrimes := by
  let T := aeval (R := k) x
  refine ⟨⟨RingHom.ker_isPrime _,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    change aeval x (rename _ _) = 0
    exact (aeval_rename ..).trans (he _)
  intro P hp hP
  have := hp.1
  let A := Poly n k ⧸ P
  let q := Ideal.Quotient.mkₐ k P
  let y : Fin n → A := q ∘ MvPolynomial.X
  have hq : aeval (R := k) y = q := by ext; simp [y]
  let v : A →ₐ[k] F := Ideal.Quotient.liftₐ P T (fun _ h => hP h)
  have hx : v ∘ y = x := funext fun i => aeval_X x i
  have hty : AlgebraicIndependent k (v ∘ y ∘ t) := by rwa [← Function.comp_assoc,hx]
  have hv : Function.Injective v := by
    refine injective v y (by rw [hq]; exact Ideal.Quotient.mk_surjective) t hty ?_
    intro j hj
    apply hg j
    apply algebraicIndependent_iff.mp hj
    rw [← aeval_rename,hq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hp.2 (Ideal.subset_span (Set.mem_range_self j)))
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hv (by rw [map_zero]; exact ha))

end BCHM.Bounded.EquationsBound
end

/-! A hypersurface projection of a projective series has degree at most
the normalized leading coefficient of its space of products. -/

@[expose] public noncomputable section
open MvPolynomial Module Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Bounded.EquationsBound
open GrowthBound
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n m f : ℕ}

theorem evaluated (s : Fin n → F) (i : Fin n) (hi : s i ≠ 0) (t : Fin f → Fin n)
    (m : ℕ) (q : Poly f k) (hq : q ∈ restrictTotalDegree (Fin f) k m) :
    (s i)^m * aeval (fun j => s (t j) / s i) q ∈
      Submodule.span k (products (Set.range s) m) := by
  rw [Loss.products_pow]
  have hprod (e : Fin f →₀ ℕ) (T : Finset (Fin f)) :
      (∏ j ∈ T, (s (t j))^(e j)) ∈ Set.range s ^ (∑ j ∈ T, e j) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Set.finsetProd_mem_finsetProd _ _ _ fun j _ => Set.pow_mem_pow (Set.mem_range_self _)
  rw [restrictTotalDegree,restrictSupport_eq_span] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨e,he',rfl⟩ := hq
    have he'' : (∑ j, e j) ≤ m := by
      change e.sum (fun _ i => i) ≤ m at he'
      rwa [Finsupp.sum_fintype _ _ (by simp)] at he'
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he''
    rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
    rw [ha,pow_add (s i),mul_comm ((s i)^_),mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hi),
      pow_add (Set.range s),mul_comm (Set.range s ^ _)]
    exact Submodule.subset_span (Set.mul_mem_mul (Set.pow_mem_pow (Set.mem_range_self _)) (hprod e _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul,mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem image_rank (s : Fin n → F) (i : Fin n) (hi : s i ≠ 0) (t : Fin f → Fin n)
    (m : ℕ) :
    finrank k ((restrictTotalDegree (Fin f) k m).map
      (aeval (fun j => s (t j) / s i)).toLinearMap) ≤
    finrank k (Submodule.span k (products (Set.range s) m)) := by
  let W := Submodule.span k (products (Set.range s) m)
  have hs : Module.Finite k (Submodule.span k (Set.range s)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Module.Finite k W := by
    unfold W
    rw [Loss.products_pow,← Submodule.span_pow]
    exact Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hs).pow m)
  let V := (restrictTotalDegree (Fin f) k m).map (aeval (fun j => s (t j) / s i)).toLinearMap
  let e := shift k ((s i)^m) (pow_ne_zero _ hi)
  have hle : V.map e.toLinearMap ≤ W := by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact evaluated s i hi t m q hq
  exact (e.finrank_map_eq V).symm.le.trans
    (Submodule.finrank_mono hle)

theorem projection_limit (h : ℕ → ℕ) {v : ℝ} (hg : Growth h f v)
    (e : ℕ) (he : ∀ m, e * Fintype.card (Sym (Fin (f+1)) m) ≤ h (m+e)) :
    (e : ℝ) ≤ v := by
  have hu : Tendsto (fun m : ℕ => ((m+e : ℕ) : ℝ) * (m : ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hu' := (tendsto_const_nhds (x := (1:ℝ))).add (h0.const_mul (e : ℝ))
    rw [mul_zero,add_zero] at hu'
    refine hu'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [Nat.cast_add,add_mul,mul_inv_cancel₀ (by positivity)]
  have ht := hg.comp (tendsto_atTop_mono (fun m => Nat.le_add_right m e) tendsto_id)
  have ht' := ht.mul (hu.pow f)
  rw [one_pow,mul_one] at ht'
  apply ge_of_tendsto ht'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn : (0 : ℝ) < ((m+e : ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply,id_eq,mul_pow,inv_pow]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos hn f).ne',← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hm' f)).mpr
  have he' : (e : ℝ) * (Fintype.card (Sym (Fin (f+1)) m) : ℝ) ≤ h (m+e) := by exact_mod_cast he m
  exact (mul_le_mul_of_nonneg_left (size f m) (Nat.cast_nonneg e)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)))

theorem projection_bound (s : Fin n → F) (i : Fin n) (hi : s i ≠ 0) (t : Fin (f+1) → Fin n)
    {v : ℝ} (hv : Growth (fun m => finrank k (Submodule.span k (products (Set.range s) m))) f v)
    (g : Poly (f+1) k) (hg : g ≠ 0)
    (he : RingHom.ker (aeval (fun j => s (t j) / s i)).toRingHom = Ideal.span {g}) :
    (g.totalDegree : ℝ) ≤ v :=
  projection_limit _ hv g.totalDegree (fun m => (polynomial_bound g hg _ he m).trans
    (image_rank s i hi t _))

end BCHM.Bounded.EquationsBound
end

@[expose] public noncomputable section
open MvPolynomial Module Filter AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Bounded.EquationsBound
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {n m f : ℕ}
attribute [local instance] Variety.scalars

theorem chart_of_growth (d : ℕ) (s : Fin n → X.F) (hn : n ≤ d)
    (i : Fin n) (hi : s i ≠ 0) (hd : topologicalKrullDim X.S = f)
    {v : ℝ} (hv : MovingDegree X (Set.range s) f v) (hvd : v ≤ d)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun j => s j / s i)) X.F) :
    ∃ a : Fin d → Poly n k, (∀ j, (a j).totalDegree ≤ d) ∧
    RingHom.ker (aeval (R := k) (fun j => s j / s i)).toRingHom ∈
      (Ideal.span (Set.range a)).minimalPrimes := by
  let x := fun j => s j / s i
  obtain ⟨B,hB,h'⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  letI := ((Set.finite_range x).subset hB).fintype
  have hc : Fintype.card B = f := by
    have h := X.genericDimension.2.symm.trans hd
    rw [← h'.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toNat_natCast] at h
    exact_mod_cast h
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose t ht using fun j => hB (e j).property
  have ht' : AlgebraicIndependent k (x ∘ t) := by
    convert h'.1.comp e e.injective using 1
    exact funext ht
  have hrel (j : Fin n) : ∃ g : Poly (f+1) k, g ≠ 0 ∧
      RingHom.ker (aeval (x ∘ added t j)).toRingHom = Ideal.span {g} := by
    apply one_relation
    · simpa only [Function.comp_def,added,Fin.cons_succ] using ht'
    intro h
    have hc' := h.lift_cardinalMk_le_trdeg
    rw [← h'.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.mk_fintype,
      hc,Fintype.card_fin] at hc'
    simpa using hc'
  choose g hg hg' using hrel
  have hle (j) : (rename (added t j) (g j)).totalDegree ≤ d := by
    apply (totalDegree_rename_le _ _).trans
    have h := projection_bound s i hi (added t j) hv _ (hg j) (hg' j)
    exact_mod_cast h.trans hvd
  have hmin := minimal x t ht' g hg (fun j => by
    change g j ∈ RingHom.ker (aeval (x ∘ added t j)).toRingHom
    rw [hg']; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha,ha'⟩ := Ultra.pad (fun j => rename (added t j) (g j)) hle hn
  exact ⟨a,ha,ha' ▸ hmin⟩

theorem chart (d : ℕ) (H : Divisor X) (s : Fin n → X.F) (hn : n ≤ d)
    (he : EmbeddedDegree H s d) (i : Fin n) :
    ∃ a : Fin d → Poly n k, (∀ j, (a j).totalDegree ≤ d) ∧
    RingHom.ker (aeval (R := k) (fun j => s j / s i)).toRingHom ∈
      (Ideal.span (Set.range a)).minimalPrimes := by
  obtain ⟨he,f,v,hd,hv,hvd⟩ := he
  exact chart_of_growth d s hn i (he.2.1 i).1 hd hv hvd (algebraic he i _ Set.Subset.rfl)

theorem all_charts_of_growth (d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (X : Variety k)
      (n : ℕ) (s : Fin n → X.F), n ≤ d → ∀ i, s i ≠ 0 →
      ∀ (f : ℕ) (v : ℝ), topologicalKrullDim X.S = f → MovingDegree X (Set.range s) f v →
      v ≤ d → Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun j => s j / s i)) X.F →
      Equations (RingHom.ker (aeval (R := k) (fun j => s j / s i)).toRingHom) B := by
  choose N hN using fun n => Ultra.uniform.{u} n d (fun U k _ => Ultra.transfer U k n)
  let B := (Finset.range (d+1)).sup N
  refine ⟨B,fun k _ X n s hn i hi f v hd hv hvd halg => ?_⟩
  obtain ⟨a,ha,h⟩ := chart_of_growth d s hn i hi hd hv hvd halg
  obtain ⟨w,hw,hw'⟩ := (hN n k a ha).1 _ h
  rw [hw']
  have hl : N n ≤ B := Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact Ultra.pad w (fun i => (hw i).trans hl) hl

theorem all_charts (d : ℕ) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (X : Variety k)
      (n : ℕ) (H : Divisor X) (s : Fin n → X.F), n ≤ d → EmbeddedDegree H s d →
      ∀ i, Equations (RingHom.ker (aeval (R := k) (fun j => s j / s i)).toRingHom) B := by
  obtain ⟨B,hB⟩ := all_charts_of_growth.{u} d
  refine ⟨B,fun k _ X n H s hn he i => ?_⟩
  obtain ⟨he,f,v,hd,hv,hvd⟩ := he
  exact hB k X n s hn i (he.2.1 i).1 f v hd hv hvd (algebraic he i _ Set.Subset.rfl)

end BCHM.Bounded.EquationsBound
end
