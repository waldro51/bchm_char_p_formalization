module

public import BCHM.Session2.ResolutionOpen
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Product
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.CartierCentre
public import StacksFrontier.AlgebraicGeometry.Blowup.BlowUpIsProjective
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Summands


/-! Blow up the product of the marked ideals after dominating the models. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y W T : Variety k}

theorem projective_of_quasiProjective {S : Scheme.{u}} (f : S ⟶ X.S) [IsProper f]
    (h : AlgebraicGeometry.IsQuasiProjective f) : IsProjectiveMorphism f := by
  have hX := (isQuasiProjective_iff_hProjectiveIsQuasiProjective X.toSpec).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective)
  obtain ⟨_, L, hL, hA⟩ := (isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mp
    (IsQuasiProjective.comp _ _ h hX)
  have hamp := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine (f ≫ X.toSpec) L hA
  obtain ⟨d₀, -, hd⟩ :=
    Stacks.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple f L hamp
  obtain ⟨n, i, hi, hif, -⟩ := hd d₀ le_rfl
  rw [← Stacks.HProjective.over_projectiveSpaceOver] at hif
  have hhp := Stacks.HProjective.isHQuasiProjective_of_hasHProjectiveImmersion (f := f)
    (by infer_instance) ⟨projectiveSpaceOver n X.S, projectiveSpaceOver n X.S ↘ X.S, i, hi, hif,
      Stacks.HProjective.isHProjective_over n X.S⟩
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨hhp, inferInstance⟩

theorem projective_blowUp (I : X.S.IdealSheafData) :
    IsProjectiveMorphism (blowUpToBase I) := by
  have hi : I.IsFiniteType := by
    intro A
    have : IsNoetherianRing Γ(X.S, A.val) := IsLocallyNoetherian.component_noetherian A
    exact IsNoetherian.noetherian (I.ideal A)
  have hp := Stacks.Blowup.isProjective_blowUpToBase I hi
  have := hp.isProper
  exact projective_of_quasiProjective (X := X) _ hp.isQuasiProjective

open Stacks.Divisors

theorem blowUp_open (I : X.S.IdealSheafData) (hn : I ≠ ⊥) (V : X.S.Opens)
    (hv : IsEffectiveCartierDivisor (I.comap V.ι)) :
    ∃ (T : Variety k) (a : Modification T X),
      IsIso (a.f ∣_ V) ∧ IsEffectiveCartierDivisor (I.comap a.f) := by
  have := isIntegral_blowUp I hn
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I, blowUpToBase I ≫ X.toSpec, quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨a, ha⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp, rfl⟩ (isBirational_blowUpToBase I hn)
  refine ⟨T, a, ?_⟩
  rw [ha]
  refine ⟨?_, Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I⟩
  obtain ⟨e, he, _⟩ := exists_iso_blowUp_comap_opens_exceptionalIdeal I V
  have : IsIso (e.hom ≫ blowUpToBase I ∣_ V) := he.symm ▸
    isIso_blowUpToBase_of_isEffectiveCartierDivisor _ hv
  exact IsIso.of_isIso_comp_left e.hom _


theorem invertible_open {S R : Scheme.{u}} (I : S.IdealSheafData) (q : R ⟶ S)
    [IsOpenImmersion q] (hI : ∀ x : R, ∃ A : S.affineOpens, q x ∈ A.1 ∧
      ∃ t : Γ(S, A.1), t ∈ nonZeroDivisors _ ∧ I.ideal A = Ideal.span {t}) :
    IsEffectiveCartierDivisor (I.comap q) := by
  refine isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x => ?_
  obtain ⟨U, hx, g, hg, hgen⟩ := hI x
  obtain ⟨-, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    R.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ q ⁻¹ᵁ U.val from hx)
      (q ⁻¹ᵁ U.val).isOpen
  have hWU : q ''ᵁ W ≤ U.val := by rintro _ ⟨z, hz, rfl⟩; exact hsub hz
  let e := (q.appIso W).commRingCatIsoToRingEquiv
  refine ⟨W, hW, hxW, (q.appIso W).hom.hom ((S.presheaf.map (homOfLE hWU).op).hom g), ?_, ?_⟩
  · have hr := isRegular_res_of_isAffineOpen U.property (isRegular_iff_mem_nonZeroDivisors.mpr hg) hWU
    refine isRegular_iff_mem_nonZeroDivisors.mpr ?_
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨_, isRegular_iff_mem_nonZeroDivisors.mp hr, rfl⟩
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      ← Stacks.IdealSheaf.ideal_map_hom_eq_comap_inv,
      ← I.map_ideal (U := ⟨q ''ᵁ W, hW.image_of_isOpenImmersion q⟩)
        (V := U) hWU, hgen, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton]
    rfl

theorem generic_not_mem (Z : Closeds X.S) (hz : Z ≠ ⊤) : genericPoint X.S ∉ Z := by
  intro h
  apply hz
  exact top_unique fun y _ => ((genericPoint_spec X.S).specializes trivial).mem_closed Z.isClosed h

theorem product_ne_bot (a : Modification T X) (F : Finset X.S.IdealSheafData)
    (hF : ∀ I ∈ F, I.support ≠ ⊤) : (∏ I ∈ F, I).comap a.f ≠ ⊥ := by
  have hg : genericPoint X.S ∉ (∏ I ∈ F, I).support := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact fun h => h.elim
    | @insert I F hIF ih =>
      rw [Finset.prod_insert hIF, Scheme.IdealSheafData.support_mul]
      exact fun h => h.elim (generic_not_mem (X := X) _ (hF _ (Finset.mem_insert_self _ _)))
        (ih fun J hJ => hF J (Finset.mem_insert_of_mem hJ))
  obtain ⟨t, ht⟩ := surjective a (genericPoint X.S)
  intro h
  apply hg
  rw [← ht]
  have hm : t ∈ ((∏ I ∈ F, I).comap a.f).support := by
    rw [h, Scheme.IdealSheafData.support_bot]
    exact trivial
  rw [Scheme.IdealSheafData.support_comap] at hm
  exact hm


theorem product_cartier {S R : Scheme.{u}} (q : R ⟶ S) (F : Finset S.IdealSheafData)
    (hF : ∀ I ∈ F, IsEffectiveCartierDivisor (I.comap q)) :
    IsEffectiveCartierDivisor ((∏ I ∈ F, I).comap q) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    change IsEffectiveCartierDivisor ((⊤ : S.IdealSheafData).comap q)
    rw [Scheme.IdealSheafData.comap_top]
    exact isEffectiveCartierDivisor_top
  | @insert I F hIF ih =>
    rw [Finset.prod_insert hIF, comap_mul]
    exact isEffectiveCartierDivisor_mul _ _ (hF _ (Finset.mem_insert_self _ _))
      (ih fun J hJ => hF J (Finset.mem_insert_of_mem hJ))

theorem blowUp_family (a : Modification T X) (F : Finset X.S.IdealSheafData)
    (V : X.S.Opens) (ha : IsIso (a.f ∣_ V)) (hF : ∀ I ∈ F, I.support ≠ ⊤)
    (hV : ∀ I ∈ F, ∀ x ∈ V, ∃ A : X.S.affineOpens, x ∈ A.1 ∧ ∃ t : Γ(X.S, A.1),
      t ∈ nonZeroDivisors _ ∧ I.ideal A = Ideal.span {t}) :
    ∃ (W : Variety k) (b : Modification W T), IsIso ((b.f ≫ a.f) ∣_ V) ∧
      ∀ I ∈ F, ∀ x : W.S, ∃ A : W.S.affineOpens, x ∈ A.1 ∧ ∃ t : Γ(W.S, A.1),
        t ∈ nonZeroDivisors _ ∧ (I.comap (b.f ≫ a.f)).ideal A = Ideal.span {t} := by
  have hc : IsEffectiveCartierDivisor (((∏ I ∈ F, I).comap a.f).comap (a.f ⁻¹ᵁ V).ι) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← morphismRestrict_ι]
    exact product_cartier _ _ fun I hI => invertible_open I _ fun x =>
      hV I hI _ ((a.f ∣_ V) x).property
  obtain ⟨W, b, hb, hw⟩ := blowUp_open (X := T) _ (product_ne_bot a F hF) _ hc
  refine ⟨W, b, restrict_comp _ _ _ hb ha, fun I hI x => ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← F.mul_prod_erase (fun J => J) hI, comap_mul] at hw
  obtain ⟨U, hU, hx, t, ht, hgen⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _
      (isEffectiveCartierDivisor_left_of_mul _ _ hw) x
  exact ⟨⟨U, hU⟩, hx, t, isRegular_iff_mem_nonZeroDivisors.mp ht, hgen⟩

end BCHM.Resolution
end
end

