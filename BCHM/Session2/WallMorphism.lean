module

public import BCHM.Session2.LocalOrders
import BCHM.Session2.Lattice
import BCHM.Session2.Residues
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Realizing the leading map to an affine scheme. A local homomorphism
on the stalk at a prime, regular on global functions, determines a map
whose generic image is exactly that prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X Y W Z : Variety k}

theorem liftHom {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* T) (g : S →+* T) (hg : Function.Injective g)
    (h : ∀ r, ∃ s, g s = f r) : ∃ φ : R →+* S, ∀ r, g (φ r) = f r := by
  choose p hp using h
  exact ⟨{ toFun := p
           map_zero' := hg (by rw [hp,map_zero,map_zero])
           map_one' := hg (by rw [hp,map_one,map_one])
           map_add' := fun x y => hg (by rw [hp,map_add,map_add,hp,hp])
           map_mul' := fun x y => hg (by rw [hp,map_mul,map_mul,hp,hp]) },hp⟩

theorem affineMap {Y Z : Scheme.{u}} [IsAffine Y] (f : Γ(Y,⊤) ⟶ Γ(Z,⊤)) :
    ∃ π : Z ⟶ Y, π.appTop = f := by
  let π := Z.toSpecΓ ≫ Spec.map f ≫ inv Y.toSpecΓ
  have he : π ≫ Y.toSpecΓ = Z.toSpecΓ ≫ Spec.map f := by simp [π]
  refine ⟨π,?_⟩
  apply (cancel_epi (Scheme.ΓSpecIso Γ(Y,⊤)).hom).mp
  calc
    _ = (π ≫ Y.toSpecΓ).appTop := by rw [Scheme.Hom.comp_appTop π,Scheme.toSpecΓ_appTop]
    _ = (Z.toSpecΓ ≫ Spec.map f).appTop := by rw [he]
    _ = _ := by rw [Scheme.Hom.comp_appTop Z.toSpecΓ,Scheme.toSpecΓ_appTop,Scheme.ΓSpecIso_naturality]

set_option backward.isDefEq.respectTransparency false in
theorem realize [IsAffine Y.S] (x : Y.S)
    (ρ : Y.S.presheaf.stalk x →+* Z.F) [IsLocalHom ρ]
    (h : ∀ a : Γ(Y.S,⊤), ∀ z : Z.S, Reg z (ρ (Y.S.presheaf.germ ⊤ x trivial a))) :
    ∃ π : Z.S ⟶ Y.S, π (genericPoint Z.S) = x ∧
      (∀ r, RestrictsFunction π (algebraMap _ Y.S.functionField r) (ρ r)) ∧
      ∀ a : Γ(Y.S,⊤), Z.S.germToFunctionField ⊤ (π.appTop a) =
        ρ (Y.S.presheaf.germ ⊤ x trivial a) := by
  let f := ρ.comp (Y.S.presheaf.germ ⊤ x trivial).hom
  obtain ⟨g,hg⟩ := liftHom f (Z.S.germToFunctionField ⊤).hom
    (Z.S.germToFunctionField_injective ⊤) (fun a => by
      apply exists_germToFunctionField_eq_of_forall_mem_range
      intro z
      exact h a z.val)
  obtain ⟨π,hπ⟩ := affineMap (CommRingCat.ofHom g)
  have hπ' (a : Γ(Y.S,⊤)) : Z.S.germToFunctionField ⊤ (π.appTop a) =
      ρ (Y.S.presheaf.germ ⊤ x trivial a) := by rw [hπ]; exact hg a
  let η := genericPoint Z.S
  have he : Z.S.fromSpecStalk η ≫ π = Spec.map (CommRingCat.ofHom ρ) ≫ Y.S.fromSpecStalk x := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop,
      Scheme.fromSpecStalk_appTop]
    simp only [homOfLE_refl,op_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    rw [← Category.assoc,← Category.assoc]
    apply (cancel_mono _).mpr
    ext a
    exact hπ' a
  have hx : π η = x := by
    have e := congrArg (fun w : Spec Z.S.functionField ⟶ Y.S =>
      w (IsLocalRing.closedPoint Z.S.functionField)) he
    change π (Z.S.fromSpecStalk η (IsLocalRing.closedPoint (Z.S.presheaf.stalk η))) =
      Y.S.fromSpecStalk x (Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint (Z.S.presheaf.stalk η))) at e
    rw [Scheme.fromSpecStalk_closedPoint,Spec_closedPoint,Scheme.fromSpecStalk_closedPoint] at e
    exact e
  refine ⟨π,hx,?_,hπ'⟩
  clear hπ' hπ g hg f h
  subst x
  have ee : π.stalkMap η = CommRingCat.ofHom ρ := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.S.fromSpecStalk _),Scheme.SpecMap_stalkMap_fromSpecStalk,he]
  exact fun r => ⟨r,rfl,by rw [ee];rfl⟩

end BCHM.Comparison.WallChart
end
