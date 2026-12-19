module

public import BCHM.Session5.DesDominant
public import BCHM.Session5.MovLifts
public import BCHM.Session5.MovContractions
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Cancelling a modification of the base in a contraction. Descend sections
as rational functions first, then test regularity using the local homomorphism
from each height-one valuation ring, without any flatness assumption. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W V U : Variety k}

private lemma singletonGenericFibre (b : Modification V U)
    (x : V.S) (hx : b.f x = genericPoint U.S) : x = genericPoint V.S := by
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  obtain ⟨O, ⟨u, hu⟩, hi⟩ := isoOpenOfBirational b.f b.birational
  have hx' : b.f x ∈ O := hx.symm ▸ (genericPoint_specializes u).mem_open O.isOpen hu
  have hη : b.f (genericPoint V.S) = b.f x := by
    refine (Specializes.antisymm ?_ ?_).eq
    · exact (genericPoint_specializes x).map b.f.continuous
    · rw [hx]
      exact genericPoint_specializes _
  let y : (b.f ⁻¹ᵁ O).toScheme := ⟨x, hx'⟩
  let z : (b.f ⁻¹ᵁ O).toScheme := ⟨genericPoint V.S, show b.f (genericPoint V.S) ∈ O from hη.symm ▸ hx'⟩
  suffices y = z from congrArg Subtype.val this
  apply (b.f ∣_ O).homeomorph.injective
  apply O.ι.isOpenEmbedding.injective
  change O.ι ((b.f ∣_ O) y) = O.ι ((b.f ∣_ O) z)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  exact hη.symm

lemma compatibleOpen (b : Modification V U) (O : V.S.Opens) [Nonempty O] :
    ∃ A : U.S.Opens, Nonempty A ∧ b.f ⁻¹ᵁ A ≤ O := by
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  let E := b.f '' (O : Set V.S)ᶜ
  have hE : IsClosed E := b.f.isClosedMap _ O.isOpen.isClosed_compl
  refine ⟨⟨Eᶜ, hE.isOpen_compl⟩, ⟨⟨genericPoint U.S, ?_⟩⟩, ?_⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy⟩ := Classical.choice (show Nonempty O from inferInstance)
    exact hx (show x ∈ O by
      rw [singletonGenericFibre b x h]
      exact (genericPoint_specializes y).mem_open O.isOpen hy)
  exact fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩

lemma regularDescent {g : W.S ⟶ V.S} (hs : Function.Surjective g)
    (hn : IsNormal V.S) (φ : V.F →+* W.F)
    (hc : ∀ (x : W.S) (a : V.S.presheaf.stalk (g x)),
        φ (algebraMap (V.S.presheaf.stalk (g x)) V.S.functionField a) =
          algebraMap (W.S.presheaf.stalk x) W.S.functionField (g.stalkMap x a))
    (O : V.S.Opens) [Nonempty (g ⁻¹ᵁ O)] (t : Γ(W.S, g ⁻¹ᵁ O))
    (u : V.F) (hu : W.S.germToFunctionField (g ⁻¹ᵁ O) t = φ u) :
    ∀ P : Prime V, P.val ∈ O → 0 ≤ ord P u := by
  rintro ⟨v, hv⟩ h
  obtain ⟨x, rfl⟩ := hs v
  change 0 ≤ Scheme.ord u (g x)
  by_contra! hneg
  have : IsDiscreteValuationRing (V.S.presheaf.stalk (g x)) := primeStalkDVR hn ⟨_, hv⟩
  have huz : u ≠ 0 := fun he => by simp [he] at hneg
  obtain ⟨a, ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := g x) u⁻¹).mpr
    (by rw [Scheme.ord_inv]; exact neg_nonneg.mpr hneg.le)
  have hunit : IsUnit a := by
    apply (isUnit_map_iff (g.stalkMap x).hom _).mp
    refine isUnit_iff_exists_inv.mpr ⟨W.S.presheaf.germ _ x h t, ?_⟩
    apply FaithfulSMul.algebraMap_injective _ W.S.functionField
    rw [map_mul, W.S.algebraMap_germ_eq_germToFunctionField (U := g ⁻¹ᵁ O) h, hu, map_one,
      ← hc, ha, ← map_mul, inv_mul_cancel₀ huz, map_one]
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit hunit
  rw [ha, Scheme.ord_inv, neg_eq_zero] at h0
  exact hneg.ne h0

lemma cancelBaseModification (b : Modification V U) (g : W.S ⟶ V.S)
    (hp : ProjectiveOver g) (hn : IsNormal V.S) (h : Contraction (g ≫ b.f)) :
    Contraction g := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have hs : Function.Surjective g := by
    obtain ⟨x, hx⟩ := h.2.2.1 (genericPoint U.S)
    have hc := g.isClosedMap _ isClosed_univ
    rw [Set.image_univ] at hc
    exact fun y => (genericPoint_specializes y).mem_closed hc ⟨x, singletonGenericFibre b _ hx⟩
  obtain ⟨φ, _, hc⟩ := inducedFieldMap hs
  have hφ (O : V.S.Opens) [Nonempty O] [Nonempty (g ⁻¹ᵁ O)] (s : Γ(V.S,O)) :
      W.S.germToFunctionField _ (g.app O s) = φ (V.S.germToFunctionField O s) := by
    obtain ⟨x,hx⟩ := Classical.choice (show Nonempty (g ⁻¹ᵁ O) from inferInstance)
    rw [← W.S.algebraMap_germ_eq_germToFunctionField hx,
      ← Scheme.Hom.germ_stalkMap_apply g O x hx, ← hc,
      V.S.algebraMap_germ_eq_germToFunctionField (U := O) (x := g x) hx]
  have hpre (O : V.S.Opens) [Nonempty O] : Nonempty (g ⁻¹ᵁ O) := by
    obtain ⟨v,hv⟩ := Classical.choice (show Nonempty O from inferInstance)
    obtain ⟨x,rfl⟩ := hs v
    exact ⟨⟨x,hv⟩⟩
  refine ⟨hp, hn, hs, fun O => ?_⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  by_cases he : O = ⊥
  · subst O
    have : Subsingleton Γ(W.S, g ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have : Nonempty O := (Set.ne_empty_iff_nonempty.mp
    (show (O : Set V.S) ≠ ∅ from fun h => he (Opens.ext h))).to_subtype
  have := hpre O
  constructor
  · intro s t e
    apply V.S.germToFunctionField_injective O
    apply φ.injective
    rw [← hφ O, ← hφ O, e]
  intro t
  obtain ⟨A, hA, hle⟩ := compatibleOpen b O
  let B := b.f ⁻¹ᵁ A
  have : Nonempty B := by
    obtain ⟨u, hu⟩ := Classical.choice hA
    obtain ⟨v,rfl⟩ := Resolution.surjective b u
    exact ⟨⟨v,hu⟩⟩
  have := hpre B
  let t' : Γ(W.S, g ⁻¹ᵁ B) := W.S.presheaf.map (homOfLE (g.preimage_mono hle)).op t
  obtain ⟨v, hv⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (h.2.2.2 A)).surjective t'
  have ht : g.app B (b.f.app A v) = t' := by rw [Scheme.Hom.comp_app] at hv; exact hv
  let u := V.S.germToFunctionField B (b.f.app A v)
  have hu : W.S.germToFunctionField (g ⁻¹ᵁ O) t = φ u := by
    unfold u
    rw [← hφ B, ht]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  obtain ⟨s, es, _⟩ := regularInCodimensionOne hn O u (regularDescent hs hn φ hc O t u hu)
  refine ⟨s, W.S.germToFunctionField_injective _ ?_⟩
  rw [hφ, es, hu]

end BCHM.NV
end
end
