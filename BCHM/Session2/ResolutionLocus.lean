module

public import BCHM.Session2.ResolutionOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! The open set over which further modifications preserve all markings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y T : Variety k}

theorem normal_of_regular (h : ∀ x, IsRegularLocalRing (X.S.presheaf.stalk x)) : IsNormal X.S := by
  apply (isNormal_iff_stalk_normal X.S).mpr
  intro x
  have := h x
  exact ⟨inferInstance, isIntegrallyClosed_of_isRegularLocalRing _⟩

theorem invertible_pull (a : Modification T X) (I : X.S.IdealSheafData)
    (hI : ∀ x : X.S, ∃ A : X.S.affineOpens, x ∈ A.1 ∧ ∃ t : Γ(X.S, A.1),
      t ∈ nonZeroDivisors _ ∧ I.ideal A = Ideal.span {t}) :
    ∀ y : T.S, ∃ A : T.S.affineOpens, y ∈ A.1 ∧ ∃ t : Γ(T.S, A.1),
      t ∈ nonZeroDivisors _ ∧ (I.comap a.f).ideal A = Ideal.span {t} := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have := (isSchemeTheoreticallyDominant_iff_isDominant a.f).mpr (birational a).isDominant
  intro y
  obtain ⟨A, hA, t, ht, hgen⟩ := hI (a.f y)
  obtain ⟨V, hV, hy, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ a.f ⁻¹ᵁ A.val from hA)
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  have : Nonempty A.val := ⟨⟨a.f y, hA⟩⟩
  have h : V ≤ a.f ⁻¹ᵁ A.val := hsub
  let φ := a.f.appLE A.val V h
  have hi : Function.Injective φ.hom :=
    (map_injective_of_isIntegral T.S (homOfLE h)).comp (a.f.app_injective A.val)
  refine ⟨⟨V, hV⟩, hy, φ.hom t, mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero ht)), ?_⟩
  rw [Stacks.IdealSheaf.ideal_comap_appLE I a.f A ⟨V, hV⟩ h, hgen,
    Ideal.map_span, Set.image_singleton]

theorem iso_generic (a : Modification T X) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ IsIso (a.f ∣_ V) := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have : Finite (irreducibleComponents T.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents X.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V, hd, hv⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational a.f (birational a)
    (Or.inl inferInstance) (Or.inl ⟨inferInstance, inferInstance⟩)
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨V, ((genericPoint_spec X.S).specializes (Set.mem_univ x)).mem_open V.isOpen hx, hv⟩

theorem iso_of_local {S T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens)
    (h : ∀ x ∈ V, ∃ U : S.Opens, x ∈ U ∧ IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro x
  obtain ⟨U, hx, hi⟩ := h x.val x.property
  refine ⟨V.ι ⁻¹ᵁ U, hx, ?_⟩
  have h' : IsIso ((f ∣_ U) ∣_ U.ι ⁻¹ᵁ V) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hi _
  apply (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)).hom).mpr
  have h'' := (Arrow.isIso_iff_isIso_of_isIso
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V)).hom).mp h'
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at h''
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact h''

theorem regular_iff_iso {S T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens)
    (hi : IsIso (f ∣_ V)) (x : T) (hx : f x ∈ V) :
    IsRegularLocalRing (S.presheaf.stalk (f x)) ↔ IsRegularLocalRing (T.presheaf.stalk x) := by
  let j := (f ⁻¹ᵁ V).ι
  let y : (f ⁻¹ᵁ V).toScheme := ⟨x, hx⟩
  have hq : IsOpenImmersion (j ≫ f) := by
    rw [show j ≫ f = (f ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ f).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  have : IsIso (f.stalkMap x) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (j y)) (j.stalkMap y) inferInstance hjq
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

end BCHM.Resolution
end
end
