module

public import BCHM.Session2.ResolutionFanGenerators
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Separate the two monomial parameters from the remaining
parameters of the base. Their replacements generate the maximal
ideal together with at most one residue field relation. -/

@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {R S T : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [CommRing T] [IsLocalRing T] {f : R →+* S} [IsLocalHom f] {u v : S} {w : Set R}

def Axes (f : R →+* S) (u v : S) (w : Set R) : Prop :=
  w ⊆ maximalIdeal R ∧
    maximalIdeal R ≤ Ideal.span (w ∪ {z : R | z ∈ maximalIdeal R ∧ ∃ i j : ℕ, f z = u^i*v^j})

omit [IsLocalRing S] [IsLocalRing T] [IsLocalHom f] in
theorem Axes.descend {g : R →+* T} (h : Axes f u v w)
    (k : T →+* S) (hk : Function.Injective k) (hg : k.comp g = f)
    {a b : T} (ha : k a = u) (hb : k b = v) : Axes g a b w := by
  refine ⟨h.1,h.2.trans (Ideal.span_mono (Set.union_subset_union_right _ ?_))⟩
  rintro z ⟨hz,i,j,he⟩
  refine ⟨hz,i,j,hk ?_⟩
  rw [map_mul,map_pow,map_pow,ha,hb,← RingHom.comp_apply,hg,he]

def Free (f : R →+* S) [IsLocalHom f] (v : S) : Prop :=
  letI := (ResidueField.map f).toAlgebra
  Transcendental (ResidueField R) (residue S v)

theorem Free.descend {g : R →+* T} [IsLocalHom g] (h : Free f v)
    (k : T →+* S) [IsLocalHom k] (hg : k.comp g = f)
    {b : T} (hb : k b = v) : Free g b := by
  let := (ResidueField.map g).toAlgebra
  let := (ResidueField.map f).toAlgebra
  apply transcendental_iff_injective.mpr
  intro P Q he
  apply transcendental_iff_injective.mp h
  simp only [Polynomial.aeval_def] at he ⊢
  have e : (ResidueField.map k).comp (ResidueField.map g) = ResidueField.map f := by
    ext z
    obtain ⟨a,rfl⟩ := residue_surjective z
    rw [RingHom.comp_apply,ResidueField.map_residue,ResidueField.map_residue,
      ResidueField.map_residue,← RingHom.comp_apply k g,hg]
  have he' := congrArg (ResidueField.map k) he
  change (ResidueField.map k) (P.eval₂ (ResidueField.map g) (residue T b)) =
    (ResidueField.map k) (Q.eval₂ (ResidueField.map g) (residue T b)) at he'
  rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,e,ResidueField.map_residue,hb] at he'
  exact he'

theorem Free.unit (h : Free f v) : IsUnit v := by
  let := (ResidueField.map f).toAlgebra
  by_contra hn
  have hv := (residue_eq_zero_iff v).mpr hn
  exact h (hv.symm ▸ isAlgebraic_zero)

theorem Axes.parameters (h : Axes f u v w) (hf : w.Finite) (hu : u ∈ maximalIdeal S)
    (hc : generated f u v) (r : ℕ) (hr : r = 1 ∨ r = 0 ∧ Free f v) :
    ∃ Z : Set S, Z.Finite ∧ Z.ncard ≤ w.ncard + 1 + r ∧
      u ∈ Z ∧ (v ∈ maximalIdeal S → v ∈ Z) ∧ f '' w ⊆ Z ∧
      Ideal.span Z = maximalIdeal S := by
  have ht : ∃ Y : Set S, Y.Finite ∧ Y.ncard ≤ r ∧ Y ⊆ maximalIdeal S ∧
      (v ∈ maximalIdeal S → v ∈ Y) ∧ ∃ x, x ∈ Ideal.span Y ∧ Relation f v x := by
    rcases hr with rfl | ⟨rfl,hv⟩
    · by_cases hv : v ∈ maximalIdeal S
      · exact ⟨{v},Set.finite_singleton _,by simp,Set.singleton_subset_iff.mpr hv,fun _ => rfl,
          v,Ideal.mem_span_singleton_self _,relation_self f v hv⟩
      obtain ⟨x,hx⟩ := relation f v
      exact ⟨{x},Set.finite_singleton _,by simp,Set.singleton_subset_iff.mpr hx.1,
        fun h => (hv h).elim,x,Ideal.mem_span_singleton_self _,hx⟩
    · exact ⟨∅,Set.finite_empty,by simp,Set.empty_subset _,fun h => (h hv.unit).elim,
        0,Ideal.zero_mem _,relation_zero f v hv⟩
  obtain ⟨Y,hY,hy,hym,hyv,x,hx,hx'⟩ := ht
  let Z := insert u (f '' w) ∪ Y
  have hz : f '' w ⊆ Z := Set.Subset.trans (Set.subset_insert _ _) Set.subset_union_left
  have hzu : u ∈ Z := Or.inl (Set.mem_insert _ _)
  have hzv : v ∈ maximalIdeal S → v ∈ Z := fun h => Or.inr (hyv h)
  refine ⟨Z,((hf.image f).insert _).union hY,?_,hzu,hzv,hz,?_⟩
  · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_image_le hf) 1)) hy)
  refine hc.span f (Ideal.span Z) (Ideal.span_le.mpr ?_) ?_ (Ideal.subset_span hzu)
    (Ideal.span_mono (Set.subset_union_right (s := insert u (f '' w))) hx) hx'
  · rintro _ ((rfl | ⟨a,ha,rfl⟩) | hb)
    · exact hu
    · exact fun ht => h.1 ha ((isUnit_map_iff f a).mp ht)
    · exact hym hb
  refine Ideal.map_le_iff_le_comap.mpr (h.2.trans (Ideal.span_le.mpr ?_))
  rintro a (ha | ⟨ha,i,j,he⟩)
  · exact Ideal.subset_span (hz ⟨a,ha,rfl⟩)
  change f a ∈ Ideal.span Z
  rw [he]
  by_cases hi : 0 < i
  · exact Ideal.mul_mem_right _ _ ((Ideal.span Z).pow_mem_of_mem (Ideal.subset_span hzu) _ hi)
  have hne : ¬ IsUnit (u^i*v^j) := by rw [← he,isUnit_map_iff];exact ha
  rw [Nat.eq_zero_of_not_pos hi,pow_zero,one_mul] at hne ⊢
  have hj : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [h,pow_zero] at hne;exact hne isUnit_one)
  exact (Ideal.span Z).pow_mem_of_mem (Ideal.subset_span (hzv (fun hv => hne (hv.pow _)))) j hj

end BCHM.Comparison.FanBlowup
end
end

