module
public import BCHM.Session3.RankCoordinate
public import BCHM.Session5.FieldTensor

/-! The divisor of a rational frame after extending the field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple
open Stacks.AmpleThickeningAscent
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational NV.ScalarExtension
variable {k K : Type u} [Field k] [Field K] {X : Variety k} {Y : Variety K}

set_option maxHeartbeats 800000 in
theorem extended_sheaf (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {f : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {D : Divisor X} {E : Divisor Y} (hd : Cartier D)
    (he : ExtendsEquation f τ D E) :
    Nonempty (pullbackModule f (sheaf hx D) ≅ sheaf hy E) := by
  let M : X.S.Modules := sheaf hx D
  have : IsInvertibleModule X.S M :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
      (invertible hx D hd)
  let N := pullbackModule f M
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    invertible hx D hd
  have : Stacks.SheafOfModules.IsInvertible Y.S.sheaf.obj Y.S.ringCatSheaf.property N :=
    stacksIsInvertible Y.S N
  obtain ⟨φ,hφ⟩ := rational_coordinate hx hd
  obtain ⟨θ⟩ := coordinate_exists N
  obtain ⟨U,hu,s,hs⟩ := frames M (f (genericPoint Y.S))
  have hxU : Nonempty U := ⟨⟨_,hu⟩⟩
  have hyU : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,hu⟩⟩
  let r := pullbackSection f M s
  have hr : IsFrame (M := N) r := frame_pull f s hs
  have h₁ := (map_ne_zero_iff _ τ.injective).mpr (frame_ne φ s hs hxU)
  have h₂ := frame_ne θ r hr hyU
  let a : Y.F := τ (value φ s hxU) / value θ r hyU
  let ψ : Coordinate N := θ.trans (LinearEquiv.smulOfUnit
    (Units.mk0 a (div_ne_zero h₁ h₂)))
  have hψ : value ψ r hyU = τ (value φ s hxU) := by
    change τ (value φ s hxU) / value θ r hyU * value θ r hyU = _
    exact div_mul_cancel₀ _ h₂
  obtain ⟨G,hg,hG⟩ := equations_exist ψ
  have eq : E = G := by
    ext P
    obtain ⟨V,hv,t,ht⟩ := frames M (f P.val)
    have hxV : Nonempty V := ⟨⟨_,hv⟩⟩
    have hyV : Nonempty (f ⁻¹ᵁ V) := ⟨⟨P.val,hv⟩⟩
    have hn := frame_ne φ t ht hxV
    have : Nonempty (U ⊓ V : X.S.Opens) := ⟨⟨_,generic hxU,generic hxV⟩⟩
    have : Nonempty (f ⁻¹ᵁ (U ⊓ V)) := ⟨⟨_,generic hyU,generic hyV⟩⟩
    obtain ⟨c,hc,hc'⟩ := comparison f s t ht φ ψ hyU hyV hxU hxV
    have hm : genericPoint Y.S ∈ f ⁻¹ᵁ (U ⊓ V) := ⟨hu,generic hyV⟩
    have hτc : Y.S.germToFunctionField (f ⁻¹ᵁ (U ⊓ V)) (f.app (U ⊓ V) c) =
        τ (X.S.germToFunctionField (U ⊓ V) c) := by
      erw [← Y.S.algebraMap_germ_eq_germToFunctionField hm,
        ← f.germ_stalkMap_apply _ _ hm,compatible_stalk hτ,
        X.S.algebraMap_germ_eq_germToFunctionField]
    rw [show pullbackSection f M s = r from rfl,hψ,hc,map_mul,hτc] at hc'
    have hne : τ (X.S.germToFunctionField (U ⊓ V) c) ≠ 0 := by
      rw [hc,map_mul] at h₁
      exact left_ne_zero_of_mul h₁
    rw [he P (value φ t hxV)⁻¹ ⟨V,hv,inv_ne_zero hn,hφ t ht hxV⟩,map_inv₀,
      hG _ (frame_pull f t ht) hyV P hv,mul_left_cancel₀ hne hc']
  subst E
  have := toSheaf_isIso hy hG
  exact ⟨asIso (toSheaf hy hG)⟩

end BCHM.Session3.Rank
end
