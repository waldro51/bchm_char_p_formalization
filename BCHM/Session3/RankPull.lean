module
public import BCHM.Session3.RankAmple
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.PullbackNonvanishing
import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.LocalGenerator
import Mathlib.Tactic.FieldSimp

/-! The divisor obtained from a rational frame of a pulled-back line
bundle represents restriction even when the image is contained in
the support of the original divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.NonvanishingLocusRestrict Stacks.AmpleThickeningAscent
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
section
variable {k K : Type u} [Field k] [Field K] {X : Variety k} {Y : Variety K} (f : Y.S ⟶ X.S)
    {M : X.S.Modules} [IsInvertibleModule X.S M]

lemma frame_pull {U : X.S.Opens} (s : Γ(M,U)) (hs : IsFrame (M := M) s) :
    IsFrame (M := pullbackModule f M) (pullbackSection f M s) := by
  let N := pullbackModule f M
  let t := pullbackSection f M s
  intro V hV
  apply bijective_smul_of_nonvanishing
  intro y hy
  have h : y ∈ nonvanishingLocusOn N _ t := by
    rw [show t = pullbackSection f M s from rfl,nonvanishingLocusOn_pullbackSection]
    have h' : f y ∈ U := hV hy
    have hb := Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
      (X := X.S) (L := M) s hs _ h'
    exact ⟨h',basis_avoids (M.presheaf.germ U _ h' s) hb⟩
  refine ⟨hy,?_⟩
  change N.presheaf.germ V y hy (N.presheaf.map (homOfLE hV).op t) ∉ _
  rw [N.presheaf.germ_res_apply (homOfLE hV) y hy t]
  exact h.2

lemma comparison {V U : X.S.Opens}
    (s : Γ(M,U)) (t : Γ(M,V)) (ht : IsFrame (M := M) t)
    (φ : Coordinate M) (ψ : Coordinate (pullbackModule f M))
    (hu : Nonempty (f ⁻¹ᵁ U)) (hv : Nonempty (f ⁻¹ᵁ V))
    (hu' : Nonempty U) (hv' : Nonempty V)
    [Nonempty (U ⊓ V : X.S.Opens)] [Nonempty (f ⁻¹ᵁ (U ⊓ V))] :
    ∃ c : Γ(X.S,U ⊓ V),
      value φ s hu' = X.S.germToFunctionField (U ⊓ V) c * value φ t hv' ∧
      value ψ (pullbackSection f M s) hu = Y.S.germToFunctionField (f ⁻¹ᵁ (U ⊓ V))
        (f.app (U ⊓ V) c) * value ψ (pullbackSection f M t) hv := by
  let W := U ⊓ V
  have hl : W ≤ U := inf_le_left
  have hr : W ≤ V := inf_le_right
  have hw : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_,generic hu,generic hv⟩⟩
  have hw' : Nonempty W := ⟨⟨_,generic hu',generic hv'⟩⟩
  obtain ⟨c,hc⟩ := (ht W hr).surjective (M.presheaf.map (homOfLE hl).op s)
  dsimp only at hc
  refine ⟨c,?_,?_⟩
  · rw [← value_res φ s hl hw' hu',← hc,value_smul,value_res φ t hr hw' hv']
  rw [← value_res ψ _ (f.preimage_mono hl) hw hu,pullbackSection_res,← hc,
    pullbackSection_smul,value_smul,← pullbackSection_res,value_res ψ _ _ _ hv]
  exact hl

end

variable {k : Type u} [Field k] {X Y : Variety k} (f : Y.S ⟶ X.S)
    {M : X.S.Modules} [IsInvertibleModule X.S M]

set_option maxHeartbeats 600000 in
theorem restriction {D : Divisor X} {G : Divisor Y} {φ : Coordinate M}
    {ψ : Coordinate (pullbackModule f M)}
    (hd : Cartier D) (hg : Cartier G) (h : Equations φ D) (h' : Equations ψ G) :
    RestrictsCartier f D G := by
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X.S M
  let η := genericPoint Y.S
  obtain ⟨U,hu,s,hs⟩ := frames M (f η)
  have hu' : Nonempty U := ⟨⟨_,hu⟩⟩
  have hu'' : Nonempty (f ⁻¹ᵁ U) := ⟨⟨η,hu⟩⟩
  have hs' := frame_pull f s hs
  have h₀ := frame_ne φ s hs hu'
  have h₁ := frame_ne ψ _ hs' hu''
  refine ⟨hd,hg,(value φ s hu')⁻¹,(value ψ (pullbackSection f M s) hu'')⁻¹,
    ⟨U,hu,inv_ne_zero h₀,h s hs hu'⟩,inv_ne_zero h₁,fun P => ?_⟩
  obtain ⟨V,hv,t,ht⟩ := frames M (f P.val)
  have hv' : Nonempty V := ⟨⟨_,hv⟩⟩
  have hv'' : Nonempty (f ⁻¹ᵁ V) := ⟨⟨P.val,hv⟩⟩
  have ht' := frame_pull f t ht
  have h₂ := frame_ne φ t ht hv'
  have h₃ := frame_ne ψ _ ht' hv''
  have : Nonempty (U ⊓ V : X.S.Opens) := ⟨⟨_,generic hu',generic hv'⟩⟩
  have : Nonempty (f ⁻¹ᵁ (U ⊓ V)) := ⟨⟨_,generic hu'',generic hv''⟩⟩
  obtain ⟨c,hc,hc'⟩ := comparison f s t ht φ ψ hu'' hv'' hu' hv'
  let b := Y.S.germToFunctionField (f ⁻¹ᵁ (U ⊓ V)) (f.app (U ⊓ V) c)
  have hb : b ≠ 0 := left_ne_zero_of_mul (hc' ▸ h₁)
  refine ⟨_,b,⟨V,hv,inv_ne_zero h₂,h t ht hv'⟩,?_,hb,?_⟩
  · have hη : f η ∈ U ⊓ V := ⟨hu,generic hv''⟩
    refine ⟨X.S.presheaf.germ _ _ hη c,?_,by
      erw [f.germ_stalkMap_apply _ _ hη c]⟩
    rw [X.S.algebraMap_germ_eq_germToFunctionField hη,hc,div_inv_eq_mul,
      mul_left_comm,inv_mul_cancel₀ h₂,mul_one]
  rw [h' _ ht' hv'' P hv,hc',mul_inv_rev, mul_assoc,inv_mul_cancel₀ hb,mul_one]

end BCHM.Session3.Rank
end
