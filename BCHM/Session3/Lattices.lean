module
public import BCHM.Session3.Exterior

/-! Local lattices of top differentials and clearing denominators on an affine chart. -/
@[expose] public noncomputable section
open scoped Classical nonZeroDivisors
open KaehlerDifferential
universe u
namespace BCHM
variable {k K A S : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing A] [CommRing S] {n : ℕ}

theorem span_fraction_derivatives [Algebra S K] [IsFractionRing S K] :
    Submodule.span K (Set.range fun t : S => D k K (algebraMap S K t)) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation k K, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective S f
  rw [Derivation.leibniz_div]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)))

section
variable [Algebra A K] [Algebra S K] [Algebra A S] [IsScalarTower A S K]

/-- Differentiating a fraction introduces only denominators already inverted
in the localization. -/
theorem localization_derivative (M : Submonoid A) [IsLocalization M S]
    (V : Submodule S (KaehlerDifferential k K))
    (h : ∀ x : A, D k K (algebraMap A K x) ∈ V) (x : S) :
    D k K (algebraMap S K x) ∈ V := by
  obtain ⟨⟨a,b⟩, hb⟩ := IsLocalization.surj M x
  have hu := IsLocalization.map_units S b
  let u := hu.unit
  have he : algebraMap S K x * algebraMap A K b.val = algebraMap A K a := by
    rw [IsScalarTower.algebraMap_apply A S K, IsScalarTower.algebraMap_apply A S K,
      ← map_mul, hb]
  have hv : algebraMap A K b.val • D k K (algebraMap S K x) ∈ V := by
    have hm := h a
    rw [← he, Derivation.leibniz] at hm
    exact (V.add_mem_iff_right (by rw [IsScalarTower.algebraMap_smul]; exact V.smul_mem x (h _))).mp hm
  have hmul : algebraMap S K (↑u⁻¹) * algebraMap A K b.val = 1 := by
    rw [IsScalarTower.algebraMap_apply A S K, ← map_mul]
    change algebraMap S K (↑u⁻¹ * ↑u) = 1
    simp
  have hf := V.smul_mem (↑u⁻¹ : S) hv
  rwa [← IsScalarTower.algebraMap_smul K, smul_smul, hmul, one_smul] at hf

variable [Algebra k A] [IsScalarTower k A K]

theorem localized_generators (M : Submonoid A) [IsLocalization M S]
    {r : ℕ} {g : Fin r → KaehlerDifferential k A}
    (hg : Submodule.span A (Set.range g) = ⊤) (x : S) :
    D k K (algebraMap S K x) ∈
      Submodule.span S (Set.range fun i => KaehlerDifferential.map k k A K (g i)) := by
  refine localization_derivative M _ (fun a => ?_) x
  rw [← KaehlerDifferential.map_D k k A K]
  have hm : D k A a ∈ Submodule.span A (Set.range g) := by rw [hg]; trivial
  generalize D k A a = y at hm ⊢
  induction hm using Submodule.span_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul K, IsScalarTower.algebraMap_apply A S K,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ h
end

section
variable [Algebra S K] {M : Type u} [AddCommGroup M] [Module K M] [Module S M]
  [IsScalarTower S K M] {ι : Type u}

/-- If a common denominator works on determinants of a generating family,
the same denominator works on its span over a smaller ring. -/
theorem integral_determinants {α : Type*} (g : α → M)
    (b : K) (ω : ⋀[K]^n M)
    (h : ∀ s : Fin n → α, ∃ c : S,
      b • exteriorPower.ιMulti K n (g ∘ s) = algebraMap S K c • ω)
    (v : Fin n → M) (hv : ∀ i, v i ∈ Submodule.span S (Set.range g)) :
    ∃ c : S, b • exteriorPower.ιMulti K n v = algebraMap S K c • ω := by
  suffices h' : ∀ F : Finset (Fin n), ∀ w : Fin n → M,
      (∀ i ∈ F, w i ∈ Submodule.span S (Set.range g)) →
      (∀ i ∉ F, w i ∈ Set.range g) →
      ∃ c : S, b • exteriorPower.ιMulti K n w = algebraMap S K c • ω from
    h' Finset.univ v (fun i _ => hv i) (by simp)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro w _ hw
    choose s hs using fun i => hw i (by simp)
    rw [show w = g ∘ s from (funext hs).symm]
    exact h s
  | @insert j F hj ih =>
    intro w h₁ h₂
    have hh := h₁ j (Finset.mem_insert_self ..)
    suffices H : ∃ c : S, b • exteriorPower.ιMulti K n (Function.update w j (w j)) =
        algebraMap S K c • ω by simpa using H
    generalize w j = y at hh ⊢
    induction hh using Submodule.span_induction with
    | mem x hx =>
      apply ih
      · intro i hi
        have hij : i ≠ j := by rintro rfl; contradiction
        rw [Function.update_of_ne hij]
        exact h₁ i (Finset.mem_insert_of_mem hi)
      · intro i hi
        by_cases he : i = j
        · simpa [he] using hx
        rw [Function.update_of_ne he]
        exact h₂ i (by simp [he, hi])
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c,hc⟩ := hx
      obtain ⟨d,hd⟩ := hy
      exact ⟨c+d, by rw [AlternatingMap.map_update_add, smul_add, hc, hd, map_add, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c,hc⟩ := hx
      refine ⟨a*c, ?_⟩
      rw [← IsScalarTower.algebraMap_smul K a x, AlternatingMap.map_update_smul,
        smul_comm b, hc, map_mul, mul_smul]
end

end BCHM
end
