module

public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- A basic open in the base pulls back to the complement of the zeros
of a single rational function on the inverse image of the affine chart. -/
private theorem clearing_function (hn : IsNormal X.S) (V : U.S.affineOpens) (W : U.S.Opens)
    (x : X.S) (hx : π x ∈ V.1) (hy : π x ∈ W) :
    ∃ (A : X.S.Opens) (g : X.F), x ∈ A ∧ A ≤ π ⁻¹ᵁ W ∧ g ≠ 0 ∧
      (∀ P : Prime X, P.val ∈ A → ord P g = 0) ∧
      ∀ P : Prime X, P.val ∈ π ⁻¹ᵁ V.1 → P.val ∉ A → 1 ≤ ord P g := by
  obtain ⟨s, hs, hx'⟩ := V.property.exists_basicOpen_le (V := W) ⟨π x, hy⟩ hx
  let B := π ⁻¹ᵁ V.1
  let t : Γ(X.S, B) := π.app V.1 s
  have hne : Nonempty B := ⟨⟨x, hx⟩⟩
  let g : X.F := X.S.germToFunctionField B t
  have he : π ⁻¹ᵁ U.S.basicOpen s = X.S.basicOpen t := Scheme.preimage_basicOpen π s
  have hxA : x ∈ X.S.basicOpen t := he ▸ (show x ∈ π ⁻¹ᵁ U.S.basicOpen s from hx')
  have h₁ : g ≠ 0 := by
    dsimp [g]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ B from hx)]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen t x hx).mp hxA).ne_zero
  refine ⟨X.S.basicOpen t, g, hxA, he ▸ π.preimage_mono hs, h₁, ?_, ?_⟩
  · intro P hp
    have hB := X.S.basicOpen_le t hp
    dsimp [ord, g]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hB]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen t P.val hB).mp hp)
  · intro P hp hP
    have := primeStalkDVR hn P
    have hB : P.val ∈ B := hp
    have hg : X.S.presheaf.germ B P.val hB t ≠ 0 := by
      intro e
      apply h₁
      dsimp [g]
      rw [← X.S.algebraMap_germ_eq_germToFunctionField hB, e, map_zero]
    dsimp [ord, g]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hB]
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord hg).mp
      (fun hu => hP ((X.S.mem_basicOpen t P.val hp).mpr hu))

private theorem pole_bound (D : Divisor X) (f : X.F) (hf : f ≠ 0) :
    ∃ n : ℕ, ∀ P : Prime X, -((ord P f : ℝ) + D P) ≤ n := by
  obtain ⟨L, hl, _⟩ := principalExists f hf
  let T := L.support ∪ D.support
  let b (P : Prime X) := ⌈-(L P + D P)⌉₊
  obtain ⟨n, hn⟩ := (T.finite_toSet.image b).exists_le
  refine ⟨n, fun P => ?_⟩
  rw [← hl.2 P]
  by_cases hP : P ∈ T
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hn _ ⟨P, hP, rfl⟩))
  · simp [T] at hP
    simp [hP.1, hP.2]

/-- Clear all remaining poles on the requested chart, without changing any
order near the chosen point. -/
theorem extend_generator (hn : IsNormal X.S) (V : U.S.affineOpens) (W : U.S.Opens)
    (x : X.S) (hx : π x ∈ V.1) (hy : π x ∈ W)
    (D : Divisor X) (f : X.F) (hs : IsSection D (π ⁻¹ᵁ W) 1 f)
    (hf : GeneratesAt D 1 f x) :
    ∃ g, IsSection D (π ⁻¹ᵁ V.1) 1 g ∧ GeneratesAt D 1 g x := by
  obtain ⟨A, g, hA, haw, hg, hz, hp⟩ := clearing_function hn V W x hx hy
  obtain ⟨hf, O, hxO, ho⟩ := hf
  obtain ⟨n, hb⟩ := pole_bound D f hf
  have hnz := mul_ne_zero hf (pow_ne_zero n hg)
  refine ⟨f * g ^ n, (unroundedSectionTest _ _ _ _ hnz).mpr ?_, hnz,
    O ⊓ A, ⟨hxO, hA⟩, ?_⟩
  · intro P hP
    simp only [ord, Scheme.ord_mul hf (pow_ne_zero n hg), Scheme.ord_pow,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one, one_mul]
    by_cases hm : P.val ∈ A
    · have ht := (unroundedSectionTest _ _ _ _ hf).mp hs P (haw hm)
      simpa [ord, show X.S.ord g P.val = 0 from hz P hm] using ht
    · have he : (1 : ℝ) ≤ X.S.ord g P.val := by exact_mod_cast hp P hP hm
      have hb' := hb P
      unfold ord at hb'
      linarith only [hb', mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  · intro P hP
    simpa [ord, Scheme.ord_mul hf (pow_ne_zero n hg), show X.S.ord g P.val = 0 from hz P hP.2]
      using ho P hP.1

theorem raise_generator (D : Divisor X) (W : X.S.Opens) (x : X.S)
    (m d : ℕ) (hd : m ∣ d) (f : X.F) (hs : IsSection D W m f) (hf : GeneratesAt D m f x) :
    ∃ g, IsSection (d • D) W 1 g ∧ GeneratesAt (d • D) 1 g x := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨hf, O, hx, hO⟩ := hf
  have hnz := pow_ne_zero a hf
  refine ⟨f ^ a, (unroundedSectionTest _ _ _ _ hnz).mpr ?_, hnz, O, hx, ?_⟩
  · intro P hP
    have hnon := (unroundedSectionTest _ _ _ _ hf).mp hs P hP
    simp only [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_one, one_mul, Int.cast_mul, Int.cast_natCast]
    unfold ord at hnon
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hnon]
  · intro P hP
    have he := hO P hP
    simp only [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_one, one_mul, Int.cast_mul, Int.cast_natCast]
    unfold ord at he
    linarith only [congrArg (fun t : ℝ => (a : ℝ) * t) he]

theorem ample_multiple (hn : IsNormal X.S) (D : Divisor X) (ha : AmpleCartier π D) :
    SemiampleQ π D := by
  have hloc (x : X.S) : ∃ (V : U.S.affineOpens) (m : ℕ) (f : X.F) (A : X.S.Opens),
      0 < m ∧ IsSection D (π ⁻¹ᵁ V.1) m f ∧ x ∈ A ∧
        ∀ y ∈ A, π y ∈ V.1 ∧ GeneratesAt D m f y := by
    obtain ⟨V, hv, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (show π x ∈ (⊤ : U.S.Opens) from trivial)
    obtain ⟨m, f, A, hm, hf, hxA, _, hA⟩ := ha.2 ⟨V, hv⟩ x hx
    exact ⟨⟨V, hv⟩, m, f, A, hm, hf, hxA, fun y => (hA y).mp⟩
  choose V m f A hm hf hx hA using hloc
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let d := ∏ x ∈ S, m x
  refine ⟨d, Finset.prod_pos fun x _ => hm x, ?_, ?_⟩
  · intro x
    obtain ⟨W, u, hW, hu, he⟩ := ha.1 x
    refine ⟨W, u ^ d, hW, pow_ne_zero _ hu, fun P hP => ?_⟩
    simp [ord, he P hP, nsmul_eq_mul]
  · intro T x hT
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    obtain ⟨hxV, hgen⟩ := hA y x hxy
    have hd : m y ∣ d := Finset.dvd_prod_of_mem m hy
    obtain ⟨g, hs, hg⟩ := raise_generator D _ x _ d hd (f y) (hf y) hgen
    exact extend_generator hn T _ x hT hxV _ g hs hg

theorem semiample_of_ample (hn : IsNormal X.S) (D : Divisor X) (ha : Ample π D) :
    Semiample π D := by
  obtain ⟨n, c, L, hl, rfl⟩ := ha
  exact ⟨n+1, c, L, fun i => ⟨(hl i).1, ample_multiple hn _ (hl i).2⟩,
    0, 0, 0, fun i => Fin.elim0 i, by simp⟩

end BCHM.Directed
end
end
