module

public import BCHM.BasePointFreeStages
public import BCHM.Session3.OpenModel
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    {R : Quotient π L} {A : LocalStart R}

theorem centrePull (w : R.W.S) : R.a.f w ∈ R.I.support ↔ R.b w = R.z := by
  have he := congrArg Scheme.IdealSheafData.support R.fibre
  rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap] at he
  have h := congrArg (fun T : Closeds R.W.S => (T : Set R.W.S)) he
  simp only [Closeds.coe_preimage,Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
  exact Set.ext_iff.mp h w

theorem centreOpen (A : LocalStart R) : (R.I.support : Set X.S) ⊆ Set.range A.i := by
  rintro x hx
  obtain ⟨w,rfl⟩ := Resolution.surjective R.a x
  rw [A.image]
  exact ⟨w,⟨A.z,A.centre.trans ((centrePull w).mp hx).symm⟩,rfl⟩

theorem centreIff (A : LocalStart R) (x : A.X₀.S) :
    A.i x ∈ R.I.support ↔ A.f x = A.z := by
  have := A.openBase.1
  obtain ⟨w,hw⟩ := Resolution.surjective R.a (A.i x)
  have he := centrePull (R := R) w
  rw [hw,A.original.2 w x hw,← A.centre,A.j.isOpenEmbedding.injective.eq_iff] at he
  exact he

theorem punctureImage (T : LocalReplacement A) :
    Set.range (T.i ≫ A.i) ⊆ (R.I.support : Set X.S)ᶜ := by
  rintro _ ⟨x,rfl⟩
  have h : T.i x ∈ (A.f ⁻¹' {A.z})ᶜ := T.puncture.2.2.2.1 ▸ Set.mem_range_self x
  exact fun hm => h ((centreIff A _).mp hm)

section
variable {M N : Scheme.{u}} (V F : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F]

abbrev genericInclusion : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of V) :=
  Spec.map (CommRingCat.ofHom (algebraMap V F))

theorem extend (f : M ⟶ N) [IsProper f] (g : Spec (CommRingCat.of F) ⟶ M)
    (h : Spec (CommRingCat.of V) ⟶ N) (he : g ≫ f = genericInclusion V F ≫ h) :
    ∃ a, genericInclusion V F ≫ a = g ∧ a ≫ f = h := by
  have hp : IsProper f := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  obtain ⟨l⟩ := (ValuativeCriterion.existence hp.1.1.1
    { R := V, K := F, i₁ := g, i₂ := h, commSq := ⟨he⟩,.. }).exists_lift
  exact ⟨l.l,l.fac_left,l.fac_right⟩

theorem unique (f : M ⟶ N) [IsSeparated f] (a b : Spec (CommRingCat.of V) ⟶ M)
    (he : genericInclusion V F ≫ a = genericInclusion V F ≫ b)
    (hf : a ≫ f = b ≫ f) : a = b := by
  let S : ValuativeCommSq f := { R := V, K := F, i₁ := genericInclusion V F ≫ a, i₂ := a ≫ f, commSq := ⟨Category.assoc _ _ _⟩,.. }
  have := IsSeparated.valuativeCriterion f S
  let H : S.commSq.LiftStruct := ⟨a,rfl,rfl⟩
  let J : S.commSq.LiftStruct := ⟨b,he.symm,hf.symm⟩
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim H J)

theorem intoChart (f : M ⟶ N) [IsOpenImmersion f]
    (g : Spec (CommRingCat.of V) ⟶ N) (h : g (IsLocalRing.closedPoint V) ∈ Set.range f) :
    ∃ a, a ≫ f = g := by
  have hr : Set.range g ⊆ Set.range f := by
    rintro _ ⟨x,rfl⟩
    have hs : x ⤳ IsLocalRing.closedPoint V := (PrimeSpectrum.le_iff_specializes _ _).mp
      (IsLocalRing.le_maximalIdeal x.isPrime.ne_top)
    exact (hs.map g.continuous).mem_open f.isOpenEmbedding.isOpen_range h
  exact ⟨_,IsOpenImmersion.lift_fac f g hr⟩

theorem fieldChart (f : M ⟶ N) [IsOpenImmersion f]
    (g : Spec (CommRingCat.of F) ⟶ N) (h : g (IsLocalRing.closedPoint F) ∈ Set.range f) :
    ∃ a, a ≫ f = g := by
  have hr : Set.range g ⊆ Set.range f := by
    rintro _ ⟨x,rfl⟩
    rw [show x = IsLocalRing.closedPoint F from Subsingleton.elim _ _]
    exact h
  exact ⟨_,IsOpenImmersion.lift_fac f g hr⟩

end
end BCHM.BPF.Patch
end
