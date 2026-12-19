module

public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Relative local generators, including base twists of either sign. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D H : Divisor X}

lemma generatedZero (π : X.S ⟶ U.S) : Generated π 0 := by
  refine ⟨fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun _ _ => by simp [ord]⟩, fun V x hx => ?_⟩
  exact ⟨1, (unroundedSectionTest _ _ _ _ one_ne_zero).mpr (fun P _ => by simp [ord]),
    one_ne_zero, ⊤, trivial, fun P _ => by simp [ord]⟩

lemma generatedAdd (hD : Generated π D) (hH : Generated π H) : Generated π (D + H) := by
  refine ⟨Session1.cartier_add hD.1 hH.1, fun V x hx => ?_⟩
  obtain ⟨s, hs, hs0, A, hxA, hA⟩ := hD.2 V x hx
  obtain ⟨t, ht, ht0, B, hxB, hB⟩ := hH.2 V x hx
  refine ⟨s*t, (unroundedSectionTest _ _ _ _ (mul_ne_zero hs0 ht0)).mpr ?_,
    mul_ne_zero hs0 ht0, A ⊓ B, ⟨hxA, hxB⟩, ?_⟩
  · intro P hp
    have h₁ := (unroundedSectionTest _ _ _ _ hs0).mp hs P hp
    have h₂ := (unroundedSectionTest _ _ _ _ ht0).mp ht P hp
    rw [Finsupp.add_apply, ord, Scheme.ord_mul hs0 ht0, Int.cast_add, mul_add]
    unfold ord at h₁ h₂
    linarith
  intro P hp
  have h₁ := hA P hp.1
  have h₂ := hB P hp.2
  rw [Finsupp.add_apply, ord, Scheme.ord_mul hs0 ht0, Int.cast_add, mul_add]
  unfold ord at h₁ h₂
  linarith

lemma generatedNat (hD : Generated π D) (m : ℕ) : Generated π (m • D) := by
  induction m with
  | zero => simpa using generatedZero π
  | succ m ih => rw [succ_nsmul]; exact generatedAdd ih hD

lemma generatedSum {ι : Type*} {A : ι → Divisor X}
    (h : ∀ i, Generated π (A i)) (s : Finset ι) : Generated π (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using generatedZero π
  | @insert i t hi ih => rw [Finset.sum_insert hi]; exact generatedAdd (h i) ih

lemma cartierNat (hD : Cartier D) (m : ℕ) : Cartier (m • D) := by
  induction m with
  | zero => simpa using (generatedZero (X := X) (U := X) (𝟙 X.S)).1
  | succ m ih => rw [succ_nsmul]; exact Session1.cartier_add ih hD

private lemma clearOnOpen (hn : IsNormal X.S) (V : U.S.affineOpens) (x : X.S)
    (hx : π x ∈ V.val) (O : U.S.Opens) (ho : π x ∈ O) (s : X.F)
    (hs : EquationOn D (π ⁻¹ᵁ O) s) :
    ∃ t, IsSection D (π ⁻¹ᵁ V.val) 1 t ∧ GeneratesAt D 1 t x := by
  obtain ⟨r, hr, hx'⟩ := V.property.exists_basicOpen_le (V := O) ⟨π x, ho⟩ hx
  let W := π ⁻¹ᵁ V.val
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  let u : Γ(X.S, W) := π.app V.val r
  have he : X.S.basicOpen u = π ⁻¹ᵁ U.S.basicOpen r := (π.preimage_basicOpen r).symm
  have hxu : x ∈ X.S.basicOpen u := he.symm ▸ (show x ∈ π ⁻¹ᵁ U.S.basicOpen r from hx')
  have hu : u ≠ 0 := fun h => by rw [h, Scheme.basicOpen_zero] at hxu; exact hxu
  let f := algebraMap Γ(X.S, W) X.S.functionField u
  have hf : f ≠ 0 := (map_ne_zero_iff _ (X.S.germToFunctionField_injective W)).mpr hu
  let J := (D.support : Set (Prime X)) ∪ Function.support (fun P => ord P s)
  have hj : J.Finite := D.support.finite_toSet.union (finiteOrderSupport s)
  obtain ⟨b, hb⟩ := (hj.image (fun P => (ord P s : ℝ) - D P)).bddAbove
  obtain ⟨N, hn'⟩ := exists_nat_gt b
  have hN (P : Prime X) : (ord P s : ℝ) - D P ≤ N := by
    by_cases h : P ∈ J
    · exact (hb (Set.mem_image_of_mem _ h)).trans hn'.le
    have h0 : D P = 0 := Finsupp.notMem_support_iff.mp (fun h' => h (.inl h'))
    have h1 : ord P s = 0 := by_contra (fun h' => h (.inr h'))
    simp [h0, h1]
  have hz := div_ne_zero (pow_ne_zero N hf) hs.1
  have heq (P : Prime X) (hp : P.val ∈ X.S.basicOpen u) :
      (ord P (f^N/s) : ℝ) + (↑(1 : ℕ) : ℝ) * D P = 0 := by
    have hP : P.val ∈ W := X.S.basicOpen_le u hp
    have hm : P.val ∈ π ⁻¹ᵁ O := hr (show P.val ∈ π ⁻¹ᵁ U.S.basicOpen r from he ▸ hp)
    have h0 : Scheme.ord f P.val = 0 := Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val, hP⟩ hp
    rw [ord, Scheme.ord_div _ (pow_ne_zero N hf) hs.1, Scheme.ord_pow, h0, hs.2 P hm]
    simp [ord]
  refine ⟨f^N/s, (unroundedSectionTest _ _ _ _ hz).mpr ?_, hz, X.S.basicOpen u, hxu, heq⟩
  intro P hp
  by_cases h : P.val ∈ X.S.basicOpen u
  · exact (heq P h).ge
  have := primeStalkDVR hn P
  have h1 : 1 ≤ Scheme.ord f P.val :=
    (Scheme.one_le_ord_iff_notMem_basicOpen (U := W) ⟨P.val, hp⟩ hu).mpr h
  have h2 : (N : ℝ) ≤ (N : ℝ) * (Scheme.ord f P.val : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast h1)
  have h3 := hN P
  rw [ord, Scheme.ord_div _ (pow_ne_zero N hf) hs.1, Scheme.ord_pow, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast, Nat.cast_one, one_mul]
  unfold ord at h3
  linarith

lemma generatedTwist (hn : IsNormal X.S) (h : BaseTwist π D) :
    Generated π D ∧ Generated π (-D) := by
  obtain ⟨hd, I, O, t, hO, he, _⟩ := h
  have hc (x : X.S) : ∃ i, π x ∈ O i :=
    Opens.mem_iSup.mp (show π x ∈ iSup O by rw [hO]; trivial)
  refine ⟨⟨hd, fun V x hx => ?_⟩, ⟨Session1.cartier_neg hd, fun V x hx => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hc x
    exact clearOnOpen hn V x hx (O i) hi (t i) (he i)
  · obtain ⟨i, hi⟩ := hc x
    apply clearOnOpen hn V x hx (O i) hi (t i)⁻¹
    exact ⟨inv_ne_zero (he i).1, fun P hp => by simp [(he i).2 P hp, ord]⟩

lemma generatedPresentation (hn : IsNormal X.S) (h : Semiample π D) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (A : Fin n → Divisor X),
      (∀ i, 0 ≤ r i ∧ Generated π (A i)) ∧ D = ∑ i, r i • A i := by
  obtain ⟨m, c, B, hc, n, d, F, hd, h⟩ := h
  choose k hk hB using fun i => (hc i).2
  let A := fun i => k i • B i
  let G := fun i => if 0 ≤ d i then F i else -F i
  refine ⟨n+m, Fin.append (fun i => |d i|) (fun i => c i / k i), Fin.append G A, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      refine ⟨abs_nonneg _, ?_⟩
      unfold G
      split
      · exact (generatedTwist hn (hd j)).1
      · exact (generatedTwist hn (hd j)).2
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact ⟨div_nonneg (hc j).1.le (Nat.cast_nonneg _), hB j⟩
  rw [sub_eq_iff_eq_add.mp h, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ d i
    · simp [G, hi, abs_of_nonneg hi]
    · simp [G, hi, abs_of_neg (lt_of_not_ge hi)]
  · apply Finset.sum_congr rfl
    intro i _
    have hki : (k i : ℝ) ≠ 0 := by exact_mod_cast (hk i).ne'
    unfold A
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, div_mul_cancel₀ _ hki]

end BCHM.NV
end
end
