module

public import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Change of rational frame, and the kernel of evaluation at a prime. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X} {ν : Normalization L Y}
    {D G : Divisor X} {f t : X.F} {s : Y.F} {x : X.S}

theorem principalLocal (h : Principal D t) (x : X.S) : Local D x t⁻¹ :=
  .inr fun P _ => by simp [h.2, ord]

theorem negativeLocal (h : Principal D t) (x : X.S) : Local (-D) x t :=
  .inr fun P _ => by simp [h.2]

theorem principalTransfer (h : Principal (D-G) t) (hf : Local D x f) : Local G x (f*t) := by
  simpa only [← sub_eq_add_neg, sub_sub_cancel] using localMul hf (negativeLocal h x)

theorem principalReturn (h : Principal (D-G) t) (hf : Local G x f) : Local D x (f/t) := by
  simpa only [div_eq_mul_inv, add_sub_cancel] using localMul hf (principalLocal h x)

theorem restrictOfReg (ν : Normalization L Y) (h : Reg L.val f) :
    ∃ s, RestrictsFunction ν.ι f s := by
  rw [← ν.generic] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨_, a, ha, rfl⟩

theorem restrictInvOfOrdZero (hx : IsNormal X.S) (hf : f ≠ 0) (h : ord L f = 0)
    (hs : RestrictsFunction ν.ι f s) : s ≠ 0 ∧ RestrictsFunction ν.ι f⁻¹ s⁻¹ := by
  have := primeDVR hx L
  obtain ⟨b, hb⟩ := restrictOfReg ν (show Reg L.val f⁻¹ from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (by unfold ord at h; rw [Scheme.ord_inv, h]; simp))
  have hh := restrictMul hs hb
  rw [mul_inv_cancel₀ hf] at hh
  have he := restrictUnique hh (show RestrictsFunction ν.ι 1 1 from
    ⟨1, map_one _, map_one (ν.ι.stalkMap _).hom⟩)
  exact ⟨left_ne_zero_of_mul_eq_one he, (inv_eq_of_mul_eq_one_right he).symm ▸ hb⟩

theorem restrictZeroAt (hx : IsNormal X.S) (ι : Y.S ⟶ X.S)
    (hι : ι (genericPoint Y.S) = L.val) (hf : f ≠ 0) :
    RestrictsFunction ι f 0 ↔ 1 ≤ ord L f := by
  have := primeDVR hx L
  have prime : IsDiscreteValuationRing (X.S.presheaf.stalk (ι (genericPoint Y.S))) := by
    rw [hι]
    assumption
  unfold ord
  rw [← hι]
  let φ := (ι.stalkMap (genericPoint Y.S)).hom
  have test (a : X.S.presheaf.stalk (ι (genericPoint Y.S)))
      (ha : algebraMap _ X.S.functionField a = f) : φ a = 0 ↔
        1 ≤ Scheme.ord f (ι (genericPoint Y.S)) := by
    have hne : a ≠ 0 := fun h => hf (by rw [← ha, h, map_zero])
    rw [← ha, ← Scheme.mem_maximalIdeal_iff_one_le_ord hne, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, ← isUnit_map_iff φ]
    change φ a = 0 ↔ ¬ IsUnit (show Y.F from φ a)
    simp
  constructor
  · rintro ⟨a, ha, hz⟩
    exact (test a ha).mp hz
  · intro h
    obtain ⟨a, ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg
      (x := ι (genericPoint Y.S)) f).mpr (by omega)
    exact ⟨a, ha, (test a ha).mpr h⟩

theorem restrictZeroIff (hx : IsNormal X.S) (ν : Normalization L Y) (hf : f ≠ 0) :
    RestrictsFunction ν.ι f 0 ↔ 1 ≤ ord L f :=
  restrictZeroAt hx ν.ι ν.generic hf

theorem restrictAdd {ι : Y.S ⟶ X.S} {b : Y.F}
    (hf : RestrictsFunction ι f s) (ht : RestrictsFunction ι t b) :
    RestrictsFunction ι (f+t) (s+b) := by
  obtain ⟨a, rfl, rfl⟩ := hf
  obtain ⟨c, rfl, rfl⟩ := ht
  exact ⟨a+c, map_add _ _ _, map_add (ι.stalkMap _).hom _ _⟩

theorem kernelAtPrime (hx : IsNormal X.S) (ν : Normalization L Y)
    (h : D L = 0) (hf : f ∈ Sections D) :
    RestrictsFunction ν.ι f 0 ↔ f ∈ Sections (D - L.divisor) := by
  rcases eq_or_ne f 0 with rfl | h0
  · exact iff_of_true ⟨0, map_zero _, map_zero (ν.ι.stalkMap _).hom⟩ (fun _ => .inl rfl)
  rw [restrictZeroIff hx ν h0]
  constructor
  · intro ht x
    refine .inr fun Q _ => ?_
    by_cases he : L = Q
    · subst Q
      simpa [Prime.divisor, h] using sub_nonneg.mpr (show (1 : ℝ) ≤ ord L f by exact_mod_cast ht)
    · simpa [Prime.divisor, he] using sectionAtPrime hf h0 Q
  · intro hh
    have ht := sectionAtPrime hh h0 L
    simp [Prime.divisor, h] at ht
    exact_mod_cast (show (1 : ℝ) ≤ ord L f by linarith)

end BCHM.Comparison
end
end
