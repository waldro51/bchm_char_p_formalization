module

public import BCHM.Session5.MovField
public import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Limits.AffineIntoProjective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure

/-! A projective model of the image of a field point with specified coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
variable {k : Type u} [Field k] {U : Variety k}
attribute [local instance] Variety.scalars

private theorem recoverCoordinates {E F K : Type u} [Field E] [Field F] [Field K]
    (n : ℕ) {S : Scheme.{u}} (i : E →+* F) (j : K →+* F)
    (a : Spec (.of E) ⟶ ProjectiveSpace n S) (b : Spec (.of K) ⟶ S)
    (s : ULift.{u} (Fin n) → K)
    (h : Spec.map (CommRingCat.ofHom i) ≫ a = Spec.map (CommRingCat.ofHom j) ≫
      AffineSpace.homOfVector b (fun l => (Scheme.ΓSpecIso (.of K)).inv (s l)) ≫
        ProjectiveSpace.affineChart n S) :
    ∀ t, ∃ x, i x = j (s t) := by
  let q := ProjectiveSpace.affineChart n S
  let p := AffineSpace.homOfVector b (fun l => (Scheme.ΓSpecIso (.of K)).inv (s l))
  let α := Spec.map (CommRingCat.ofHom i)
  let β := Spec.map (CommRingCat.ofHom j)
  have hr : Set.range a ⊆ Set.range q := by
    rintro _ ⟨x,rfl⟩
    let z := genericPoint (Spec (.of F))
    refine ⟨p (β z),?_⟩
    rw [show x = α z from Subsingleton.elim (α := PrimeSpectrum E) _ _]
    exact congrArg (fun u : Spec (.of F) ⟶ ProjectiveSpace n S => u z) h.symm
  let d := IsOpenImmersion.lift q a hr
  have hd : α ≫ d = β ≫ p := by
    apply (cancel_mono q).mp
    rw [Category.assoc,IsOpenImmersion.lift_fac,Category.assoc]
    exact h
  intro t
  let x := d.appTop (AffineSpace.coord S t)
  refine ⟨(Scheme.ΓSpecIso (.of E)).hom x,?_⟩
  have ht := congrArg (fun u : Spec (.of F) ⟶ AffineSpace (ULift.{u} (Fin n)) S =>
    u.appTop (AffineSpace.coord S t)) hd
  simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,p,
    AffineSpace.homOfVector_appTop_coord] at ht
  have hi := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom i))) x
  have hj := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j))) (s t)
  refine hi.symm.trans ?_
  change (Scheme.ΓSpecIso (.of F)).hom (α.appTop x) = _
  have hj' : (Scheme.ΓSpecIso (.of F)).inv (j (s t)) =
      β.appTop ((Scheme.ΓSpecIso (.of K)).inv (s t)) := hj
  rw [show α.appTop x = _ from ht,← hj']
  simp

open Scheme.IdealSheafData in
theorem coordinateModel {L F : Type u} [Field L] [Field F] (r : L →+* F)
    (β : Spec (.of L) ⟶ U.S) (n : ℕ) (s : ULift.{u} (Fin n) → L) :
    ∃ (Y : Variety k) (ρ : Y.S ⟶ U.S) (g : Spec (.of L) ⟶ Y.S),
      ProjectiveOver ρ ∧ DenseRange g ∧ g ≫ ρ = β ∧
      ∀ (E : Type u) [Field E] (i : E →+* F) (a : Spec (.of E) ⟶ Y.S),
        Spec.map (CommRingCat.ofHom i) ≫ a = Spec.map (CommRingCat.ofHom r) ≫ g →
          ∀ t, ∃ x, i x = r (s t) := by
  let p := ProjectiveSpace n U.S ↘ U.S
  let b := AffineSpace.homOfVector β (fun l => (Scheme.ΓSpecIso (.of L)).inv (s l)) ≫
    ProjectiveSpace.affineChart n U.S
  have hb : b ≫ p = β := by
    unfold b p
    rw [Category.assoc,ProjectiveSpace.affineChart_over,AffineSpace.homOfVector_over]
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range b))
  let j := I.subschemeι
  have hj : Set.range j = closure (Set.range b) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hi : IsIrreducible (Set.range j) := by
    rw [hj,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ b.continuous.continuousOn).closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ hi
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let ρ := j ≫ p
  have hcl : IsClosedImmersion j := inferInstance
  have hp : IsProjectiveMorphism ρ := ⟨n,j,hcl,rfl⟩
  have := isProper_of_isProjectiveMorphism ρ hp
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian ρ
  let Y : Variety k := ⟨I.subscheme, ρ ≫ U.toSpec,Resolution.quasiProjective_comp (X := U) ρ hp⟩
  have hker : j.ker ≤ b.ker := by
    rw [← map_bot b,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
        ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact subset_closure.trans (hj.ge.trans j.range_subset_ker_support)
  let g := IsClosedImmersion.lift j b hker
  have hg := IsClosedImmersion.lift_fac j b hker
  refine ⟨Y,ρ,g,⟨hp,rfl⟩,?_,?_,?_⟩
  · intro y
    rw [j.isClosedEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    change j y ∈ closure (Set.range (g ≫ j))
    rw [show g ≫ j = b from hg,← hj]
    exact Set.mem_range_self _
  · unfold ρ
    rw [← Category.assoc g,hg,hb]
  · intro E _ i a h
    apply recoverCoordinates n i r (a ≫ j) β s
    rw [← Category.assoc,h,Category.assoc,show g ≫ j = b from hg]

theorem pointFromStalk {Y : Scheme.{u}} {L : Type u} [Field L]
    (δ : Spec (.of L) ⟶ Y) {y : Y}
    (h : δ (IsLocalRing.closedPoint L) = y) :
    ∃ r : Y.presheaf.stalk y →+* L, Spec.map (CommRingCat.ofHom r) ≫ Y.fromSpecStalk y = δ := by
  subst y
  exact ⟨(Scheme.stalkClosedPointTo δ).hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk δ⟩

end BCHM.NR
end
