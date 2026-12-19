module

public import BCHM.Session5.MovConcavity
public import BCHM.Session5.MovPoint
public import BCHM.Session5.MovTransport
import Mathlib.Topology.NoetherianSpace

/-! Uniformity of the slope bound over very general points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem twistPointOrder {σ : Spec (.of k) ⟶ Spec (.of k)} [IsIso σ]
    {f : X.S ⟶ X.S} [IsIso f] (hf : f ≫ X.toSpec = X.toSpec ≫ σ)
    {C : Curve X} {x : X.S} {m : ℕ} (h : pointOrder C x m) :
    pointOrder (twistCurve hf C) (f x) m := by
  obtain ⟨w,rfl,h⟩ := h
  refine ⟨w,rfl,fun E => ⟨fun hne => (h E).1 (fun he => hne (congrArg f he)),?_⟩⟩
  intro he
  have hh := (h E).2 (f.homeomorph.injective he)
  let j := f.stalkMap (C.f E.val)
  have hu (t) : j t ∈ IsLocalRing.maximalIdeal _ ↔ t ∈ IsLocalRing.maximalIdeal _ := by
    simp only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    exact not_congr (isUnit_map_iff j.hom _)
  have hs : Function.Surjective j := (ConcreteCategory.bijective_of_isIso j).surjective
  apply Eq.mp _ hh
  congr 1
  ext i
  refine ⟨fun hi t ht => ?_,fun hi t ht => ?_⟩
  · change (C.f ≫ f).stalkMap E.val t ∈ _
    erw [Scheme.Hom.stalkMap_comp C.f f E.val,CommRingCat.comp_apply]
    exact hi (j t) ((hu t).mpr ht)
  · obtain ⟨t,rfl⟩ := hs t
    have h' := hi t ((hu t).mp ht)
    change (C.f ≫ f).stalkMap E.val t ∈ _ at h'
    erw [Scheme.Hom.stalkMap_comp C.f f E.val,CommRingCat.comp_apply] at h'
    exact h'

attribute [local instance] Variety.scalars Coordinates.scalars

/-- A bound expressed only using the order of the point and the graph degrees
can use one common choice at very general points. -/
theorem uniformChoices {ι : Type*} [IsAlgClosed k] [Uncountable k] (hp : ProjectiveOver π)
    (G : ℕ → Polarized π) (P : ι → ℕ → (ℕ → ℝ) → Prop)
    (h : VeryGeneral X fun x => ∃ i, ∀ C : Curve X, C.Vertical π → Meets C x →
      ∀ m, pointOrder C x m → ∀ d, (∀ j, GraphDegree (G j) C (d j)) → P i m d) :
    ∃ i, VeryGeneral X fun x => ∀ C : Curve X, C.Vertical π → Meets C x →
      ∀ m, pointOrder C x m → ∀ d, (∀ j, GraphDegree (G j) C (d j)) → P i m d := by
  obtain ⟨D,-⟩ := coordinatesAtPoint (X := X) (genericPoint X.S)
  let Y (i) : Set (G i).Y.S := (fun E : Prime (G i).Y => E.val) '' ((G i).L.support : Set (Prime (G i).Y))
  choose V H M hV hH hM hh using fun i =>
    markGraph hp (G i).toMapGraph (Y i) ((G i).L.support.countable_toSet.image _)
  obtain ⟨L,N,hL,hN,hπ⟩ := markMorphism π hp.2
  obtain ⟨a,ha,ha'⟩ := actionWithMarks U N hN
  obtain ⟨b,hb,hb'⟩ := actionWithMarks X (D.functions ∪ L ∪ ⋃ i, H i)
    (((D.S.countable_toSet.image _).union hL).union (Set.countable_iUnion hH))
  obtain ⟨K,hK,hc⟩ := countableFieldOfDefinition (a ∪ b ∪ ⋃ i, M i)
    ((ha.union hb).union (Set.countable_iUnion hM))
  obtain ⟨y,hy⟩ := ((D.genericCoordinates K).inter h).dense.nonempty
  obtain ⟨⟨e',rfl,he'⟩,i,hi⟩ := hy
  refine ⟨i,((D.genericCoordinates K).inter (VeryGeneral.forallNat _ (fun j => VeryGeneral.ofOpen (V j) (hV j)))).imp ?_⟩
  rintro _ ⟨⟨e,rfl,he⟩,hx⟩ C hv hm m ho d hd
  obtain ⟨σ,hσ⟩ := tupleOrbit (e ∘ D.generators) (e' ∘ D.generators)
    (K := K) fun p => (he p).trans (he' p).symm
  have hfix (z) (hz : z ∈ a ∪ b ∪ ⋃ i, M i) : σ.symm.toRingEquiv z = z :=
    σ.symm.commutes (⟨z,hK hz⟩ : K)
  obtain ⟨A,hA⟩ := hb' _ fun z hz => hfix z (.inl (.inr hz))
  obtain ⟨B,hB⟩ := ha' _ fun z hz => hfix z (.inl (.inl hz))
  have eq := hπ _ A B (fun z hz => hA z (.inl (.inr hz))) hB
  have heq := D.transportedPoint (σ := σ) A (fun z hz => hA z (.inl (.inl hz))) e e' hσ
  have hiso : IsIso (CommRingCat.ofHom σ.symm.toRingEquiv.toRingHom) :=
    σ.symm.toRingEquiv.toCommRingCatIso.isIso_hom
  have : IsIso (Spec.map (CommRingCat.ofHom σ.symm.toRingEquiv.toRingHom)) :=
    (Scheme.Spec.mapIso (asIso (CommRingCat.ofHom σ.symm.toRingEquiv.toRingHom)).op).isIso_hom
  rw [← heq] at hi
  refine hi (twistCurve A.base C) ?_ ?_ m (twistPointOrder A.base ho) d ?_
  · intro r s
    change (A.f ≫ π) (C.f r) = (A.f ≫ π) (C.f s)
    rw [eq]
    exact congrArg B.f (hv r s)
  · obtain ⟨z,hz⟩ := hm
    exact ⟨z,congrArg A.f hz⟩

  intro j
  obtain ⟨v,hv',hfix'⟩ := hh j _ A
    (fun z hz => hA z (.inr (Set.mem_iUnion.mpr ⟨j,hz⟩)))
    (fun z hz => hfix z (.inr (Set.mem_iUnion.mpr ⟨j,hz⟩)))
  exact v.degree A.base (fun E hE => hfix' _ ⟨E,hE,rfl⟩) (hv'.symm ▸ hx j) hm (hd j)

end BCHM.NV
end
