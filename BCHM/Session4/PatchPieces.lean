module

public import BCHM.Session4.PatchScale
public import BCHM.Session4.PatchField

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {X Y Z S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]

theorem value_congr {x : X} {s : X.functionField} {p q : Prop} (h : p ↔ q) :
    Value x s p ↔ Value x s q := by rw [propext h]

/-- Choose the frame from the old chart wherever possible. On the new
fibre use the new chart. The compatibility of a finite system of
sections will suffice to establish openness of the resulting tests. -/
theorem chooseWeights (hc : Set.range i ∪ Set.range j = Set.univ)
    (u : X → X.functionField) (v : Y → Y.functionField) :
    ∃ w : Z → Z.functionField, (∀ x, fieldPull i (w (i x)) = u x) ∧
      ∀ y, j y ∉ Set.range i → fieldPull j (w (j y)) = v y := by
  have h (z : Z) : ∃ a : Z.functionField,
      (∀ x, i x = z → fieldPull i a = u x) ∧
      (∀ y, j y = z → z ∉ Set.range i → fieldPull j a = v y) := by
    by_cases hz : z ∈ Set.range i
    · obtain ⟨x,rfl⟩ := hz
      refine ⟨(fieldPull i).symm (u x),fun t ht => ?_,fun y _ hn => (hn ⟨x,rfl⟩).elim⟩
      rw [i.isOpenEmbedding.injective ht,RingEquiv.apply_symm_apply]
    obtain ⟨y,rfl⟩ := Or.resolve_left (show z ∈ Set.range i ∪ Set.range j from hc.symm ▸ Set.mem_univ z) hz
    refine ⟨(fieldPull j).symm (v y),fun x hx => (hz ⟨x,hx⟩).elim,fun t ht _ => ?_⟩
    rw [j.isOpenEmbedding.injective ht,RingEquiv.apply_symm_apply]
  choose w hw hw' using h
  exact ⟨w,fun x => hw _ x rfl,fun y => hw' _ y rfl⟩

variable {u : X → X.functionField} {v : Y → Y.functionField}
    {w : Z → Z.functionField}

/-- Values on the two disjoint strata detect global rational sections.
No choice of a frame outside the new fibre is needed from the new chart. -/
theorem measureOnPieces (hc : Set.range i ∪ Set.range j = Set.univ)
    (hu : ∀ x, fieldPull i (w (i x)) = u x)
    (hv : ∀ y, j y ∉ Set.range i → fieldPull j (w (j y)) = v y)
    {d : ℕ} (hd : 0 < d) {s : Z.functionField} (hs : s ≠ 0)
    {U : Set Z}
    (ho : ∀ x, Value x (fieldPull i s * (u x)^d) (i x ∈ U))
    (hi : ∀ y, j y ∉ Set.range i → Value y (fieldPull j s * (v y)^d) (j y ∈ U)) :
    Measured w U := by
  refine ⟨d,s,hd,hs,fun z => ?_⟩
  by_cases hz : z ∈ Set.range i
  · obtain ⟨x,rfl⟩ := hz
    apply (value_open i x (s * (w (i x))^d) _).mpr
    rw [map_mul,map_pow,hu]
    exact ho x
  obtain ⟨y,rfl⟩ := Or.resolve_left (show z ∈ Set.range i ∪ Set.range j from hc.symm ▸ Set.mem_univ z) hz
  apply (value_open j y (s * (w (j y))^d) _).mpr
  rw [map_mul,map_pow,hv y hz]
  exact hi y hz

theorem projectiveOnPieces [NoetherianSpace Z] [IsAffine S]
    (π : Z ⟶ S) [IsProper π] (hc : Set.range i ∪ Set.range j = Set.univ)
    (u : X → X.functionField) (v : Y → Y.functionField)
    (ho : ∀ x : X, ∃ (V : X.Opens) (d : ℕ) (s : Z.functionField),
      x ∈ V ∧ IsAffineOpen V ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ t, Value t (fieldPull i s * (u t)^d) (t ∈ V)) ∧
      ∀ y, j y ∉ Set.range i → Value y (fieldPull j s * (v y)^d) False)
    (hi : ∀ y : Y, j y ∉ Set.range i → ∃ (W : Y.Opens) (d : ℕ) (s : Z.functionField),
      y ∈ W ∧ IsAffineOpen W ∧ 0 < d ∧ s ≠ 0 ∧
      (∀ t, ∃ b : X.presheaf.stalk t, algebraMap _ X.functionField b = fieldPull i s * (u t)^d) ∧
      ∀ z, j z ∉ Set.range i → Value z (fieldPull j s * (v z)^d) (z ∈ W)) :
    IsHProjective π := by
  obtain ⟨w,hu,hv⟩ := chooseWeights i j hc u v
  apply projectiveOfMeasurements π w (Set.range i)ᶜ
  · intro z hz
    obtain ⟨x,rfl⟩ := not_not.mp hz
    obtain ⟨V,d,s,hx,ha,hd,hs,h₁,h₂⟩ := ho x
    refine ⟨i ''ᵁ V,⟨x,hx,rfl⟩,?_,i.isAffineOpen_iff_of_isOpenImmersion.mpr ha,?_⟩
    · apply measureOnPieces i j hc hu hv hd hs
      · intro t
        exact (value_congr (i.isOpenEmbedding.injective.mem_set_image)).mpr (h₁ t)
      intro y hy
      have hn : j y ∉ i ''ᵁ V := fun h => hy (Set.image_subset_range i _ h)
      exact (value_congr (iff_false_intro hn)).mpr (h₂ y hy)
    · rintro _ ⟨t,_,rfl⟩ h
      exact h (Set.mem_range_self t)
  intro z hz
  obtain ⟨y,rfl⟩ := Or.resolve_left (show z ∈ Set.range i ∪ Set.range j from hc.symm ▸ Set.mem_univ z) hz
  obtain ⟨W,d,s,hy,ha,hd,hs,h₁,h₂⟩ := hi y hz
  choose b hb using h₁
  let U : Set Z := i '' {x | IsUnit (b x)} ∪ ((Set.range i)ᶜ ∩ (j '' (W : Set Y)))
  have hu' (z : Z) (h : z ∉ Set.range i) : z ∈ U ↔ z ∈ j ''ᵁ W := by
    have h' : z ∉ i '' {x | IsUnit (b x)} := fun hz => h (Set.image_subset_range i _ hz)
    exact or_iff_right h' |>.trans (and_iff_right h)
  refine ⟨U,j ''ᵁ W,?_,j.isAffineOpen_iff_of_isOpenImmersion.mpr ha,⟨y,hy,rfl⟩,hu'⟩
  apply measureOnPieces i j hc hu hv hd hs
  · intro t
    refine ⟨b t,hb t,?_⟩
    have hh : i t ∉ (Set.range i)ᶜ := fun h => h (Set.mem_range_self _)
    exact (or_iff_left (fun h => hh h.1)).trans i.isOpenEmbedding.injective.mem_set_image
  intro t ht
  exact (value_congr ((hu' _ ht).trans j.isOpenEmbedding.injective.mem_set_image)).mpr (h₂ t ht)

end BCHM.BPF.Patch
end
