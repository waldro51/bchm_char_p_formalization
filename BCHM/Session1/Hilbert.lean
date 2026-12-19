module

public import StacksFrontier.RingTheory.HilbertFunction.DegreeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A graded ideal in the algebra of powers of a finite dimensional space.
The two polynomial quotients below account for relations among the products
and for the prescribed subspaces of the products. -/
@[expose] public noncomputable section
open Filter Stacks.HilbertFunction.PolynomialQuotient
open scoped Classical
namespace BCHM.Session1
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

open Polynomial in
private theorem quotient_polynomial (I : Ideal (MvPolynomial (Fin d) k))
    (hi : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    ∃ P : Polynomial ℚ, ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (hilbertFunction I n : ℚ) := by
  obtain ⟨r, a, ha⟩ := isNumericalPolynomial_hilbertFunction I hi
  let P : Polynomial ℚ := ∑ i : Fin (r+1), C (a i : ℚ) * binomialPoly i
  refine ⟨P, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha
  filter_upwards [eventually_ge_atTop N.toNat] with n hn
  have h := hN (n : ℤ) (by omega)
  simp only [Nat.cast_nonneg, if_true, Int.toNat_natCast] at h
  have hh := congrArg (Int.cast : ℤ → ℚ) h
  symm
  unfold P
  rw [show (hilbertFunction I n : ℚ) = ((hilbertFunction I n : ℤ) : ℚ) by simp,
    hh, eval_finsetSum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, binomialPoly_eval, zsmul_eq_mul]
  push_cast
  rw [mul_comm]
  congr 1
  simpa using Ring.map_choose (Int.castRingHom ℚ) (n : ℤ) i

open MvPolynomial

private lemma power_image (s : Fin d → F) (n : ℕ) :
    (gradedPieceS k d n).map (aeval s).toLinearMap =
      (Submodule.span k (Set.range s)) ^ n := by
  rw [gradedPieceS, ← homogeneousSubmodule_one_pow, Submodule.map_pow]
  simp [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp,
    Function.comp_def]

private lemma times_power {A : Submodule k F} {B : ℕ → Submodule k F}
    (hm : ∀ n, A * B n ≤ B (n+1)) (i j : ℕ) : A ^ i * B j ≤ B (i+j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add]
    exact le_trans (Submodule.smul_mono le_rfl ih) (hm _)

private def pullGradedIdeal (s : Fin d → F) (B : ℕ → Submodule k F)
    (hm : ∀ n, Submodule.span k (Set.range s) * B n ≤ B (n+1)) :
    Ideal (MvPolynomial (Fin d) k) where
  carrier := {p | ∀ i, aeval s (homogeneousComponent i p) ∈ B i}
  zero_mem' i := by simp
  add_mem' := by
    intro p q hp hq i
    rw [map_add, map_add]
    exact (B i).add_mem (hp i) (hq i)
  smul_mem' := by
    intro p q hq n
    change aeval s (homogeneousComponent n (p * q)) ∈ B n
    rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => ?_
    rw [homogeneousComponent_of_mem
      (homogeneousSubmodule_mul i j (Submodule.mul_mem_mul
        (homogeneousComponent_mem i p) (homogeneousComponent_mem j q)))]
    split
    · subst n
      rw [map_mul]
      apply times_power hm i j
      apply Submodule.mul_mem_mul _ (hq j)
      rw [← power_image]
      exact ⟨_, homogeneousComponent_mem i p, rfl⟩
    · simp

private lemma pull_homogeneous (s : Fin d → F) (B : ℕ → Submodule k F)
    (hm : ∀ n, Submodule.span k (Set.range s) * B n ≤ B (n+1)) :
    Ideal.IsHomogeneous (homogeneousSubmodule (Fin d) k) (pullGradedIdeal s B hm) := by
  intro i p hp
  change GradedRing.proj (homogeneousSubmodule (Fin d) k) i p ∈ pullGradedIdeal s B hm
  rw [← sum_homogeneousComponent p,map_sum]
  apply Ideal.sum_mem
  intro j _
  rw [GradedRing.proj_apply]
  by_cases he : j = i
  · subst j
    rw [DirectSum.decompose_of_mem_same _ (homogeneousComponent_mem i p)]
    intro n
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem i p)]
    split
    · subst n
      exact hp i
    · simp
  rw [DirectSum.decompose_of_mem_ne _ (homogeneousComponent_mem j p) he]
  exact Ideal.zero_mem _

private lemma piece_mem (s : Fin d → F) (B : ℕ → Submodule k F)
    (hm : ∀ n, Submodule.span k (Set.range s) * B n ≤ B (n+1))
    {n : ℕ} {p : MvPolynomial (Fin d) k} (hp : p ∈ gradedPieceS k d n) :
    p ∈ gradedPieceI (pullGradedIdeal s B hm) n ↔ aeval s p ∈ B n := by
  constructor
  · intro h
    simpa only [homogeneousComponent_of_mem hp, if_true] using h.1 n
  · intro h
    refine ⟨?_, hp⟩
    intro i
    rw [homogeneousComponent_of_mem hp]
    split
    · subst i
      exact h
    · simp

private lemma piece_dim (s : Fin d → F) (B : ℕ → Submodule k F)
    (hm : ∀ n, Submodule.span k (Set.range s) * B n ≤ B (n+1))
    (hle : ∀ n, B n ≤ (Submodule.span k (Set.range s)) ^ n) (n : ℕ) :
    hilbertFunction (pullGradedIdeal s B hm) n + Module.finrank k (B n) =
      Module.finrank k ((Submodule.span k (Set.range s)) ^ n : Submodule k F) := by
  let S := gradedPieceS k d n
  let T := gradedPieceI (pullGradedIdeal s B hm) n
  have hTS : T ≤ S := inf_le_right
  haveI : Module.Finite k S := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  haveI : Module.Finite k T := Module.Finite.of_injective (Submodule.inclusion hTS)
    (Submodule.inclusion_injective hTS)
  let f : MvPolynomial (Fin d) k →ₗ[k] F := (aeval s).toLinearMap
  let g := f.comp S.subtype
  let l := f.comp T.subtype
  have hr : LinearMap.range g = (Submodule.span k (Set.range s)) ^ n := by
    rw [LinearMap.range_comp, Submodule.range_subtype, power_image]
  have hr' : LinearMap.range l = B n := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (piece_mem s B hm (hTS hp)).mp hp
    · intro h
      have hx := hle n h
      rw [← power_image] at hx
      obtain ⟨p,hp,rfl⟩ := hx
      exact ⟨p, (piece_mem s B hm hp).mpr h, rfl⟩
  let Z := (LinearMap.ker f) ⊓ S
  have hz : Z ≤ T := by
    rintro p ⟨hp,hs⟩
    apply (piece_mem s B hm hs).mpr
    change aeval s p = 0 at hp
    rw [hp]
    exact (B n).zero_mem
  have hg : LinearMap.ker g = Z.comap S.subtype := by
    ext p
    exact ⟨fun h => ⟨h, p.2⟩, fun h => h.1⟩
  have hl : LinearMap.ker l = Z.comap T.subtype := by
    ext p
    exact ⟨fun h => ⟨h, hTS p.2⟩, fun h => h.1⟩
  have h := g.finrank_range_add_finrank_ker
  have h' := l.finrank_range_add_finrank_ker
  have hzs : Z ≤ S := inf_le_right
  rw [hr, hg, (Submodule.comapSubtypeEquivOfLe hzs).finrank_eq] at h
  rw [hr', hl, (Submodule.comapSubtypeEquivOfLe hz).finrank_eq] at h'
  change Module.finrank k S - Module.finrank k T + _ = _
  have ht := Submodule.finrank_mono hTS
  omega

theorem hilbert_submodule {A : Submodule k F} (hA : A.FG)
    (B : ℕ → Submodule k F) (hle : ∀ n, B n ≤ A ^ n)
    (hm : ∀ n, A * B n ≤ B (n+1)) :
    ∃ P : Polynomial ℚ, ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = Module.finrank k (B n) := by
  obtain ⟨d, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hA
  let Z : ℕ → Submodule k F := fun _ => ⊥
  have hZ : ∀ n, Submodule.span k (Set.range s) * Z n ≤ Z (n+1) := by simp [Z]
  obtain ⟨P, hp⟩ := quotient_polynomial _ (pull_homogeneous s Z hZ)
  obtain ⟨Q, hq⟩ := quotient_polynomial _ (pull_homogeneous s B hm)
  refine ⟨P-Q, ?_⟩
  filter_upwards [hp, hq] with n hn hn'
  have he := (piece_dim s Z hZ (fun _ => bot_le) n).trans (piece_dim s B hm hle n).symm
  simp only [Z, finrank_bot, add_zero] at he
  rw [Polynomial.eval_sub, hn, hn', he]
  push_cast
  ring

end BCHM.Session1
