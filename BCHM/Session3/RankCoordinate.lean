module

public import BCHM.Session3.RankPull

/-! Normalize the generic frame so that the values of sections of a
divisorial sheaf are the underlying rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational
variable {k : Type u} [Field k] {X Y : Variety k}

set_option maxHeartbeats 600000 in
theorem rational_coordinate (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) :
    ∃ φ : Coordinate (X := X) (sheaf hx D), Equations φ D := by
  let M : X.S.Modules := sheaf hx D
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    invertible hx D hd
  obtain ⟨ψ⟩ := coordinate_exists M
  obtain ⟨U,f,hu,hf,hU⟩ := hd (genericPoint X.S)
  let s : Γ(M,U) := frame hx D hf hU
  have hs : IsFrame (M := M) s := Foundations.Rational.trivial hx D hf hU
  have h₀ : Nonempty U := ⟨⟨_,hu⟩⟩
  have hn := frame_ne ψ s hs h₀
  let a : X.F := f⁻¹ / value ψ s h₀
  let φ : Coordinate M := ψ.trans (LinearEquiv.smulOfUnit
    (Units.mk0 a (div_ne_zero (inv_ne_zero hf) hn)))
  have he : value φ s h₀ = f⁻¹ := by
    change f⁻¹ / value ψ s h₀ * value ψ s h₀ = f⁻¹
    exact div_mul_cancel₀ _ hn
  have hval {V : X.S.Opens} {g : X.F} (hg : g ≠ 0)
      (hV : ∀ P : Prime X, P.val ∈ V → D P = (ord P g : ℝ)) (hv : Nonempty V) :
      value φ (frame hx D hg hV) hv = g⁻¹ := by
    let t : Γ(M,V) := frame hx D hg hV
    let W := U ⊓ V
    have hW : Nonempty W := ⟨⟨_,generic h₀,generic hv⟩⟩
    have hl : W ≤ U := inf_le_left
    have hr : W ≤ V := inf_le_right
    obtain ⟨c,hc⟩ := (hs W hl).surjective (M.presheaf.map (homOfLE hr).op t)
    dsimp only at hc
    have hc' : X.S.germToFunctionField W c * f⁻¹ = g⁻¹ :=
      congrArg (fun z : space hx D W => z.val ⟨hW⟩) hc
    change value φ t hv = _
    rw [← value_res φ t hr hW hv,← hc,value_smul,value_res φ s hl hW h₀,he,hc']
  refine ⟨φ,?_⟩
  intro V t ht hv P hp
  obtain ⟨W,g,hw,hg,hW⟩ := hd P.val
  let r : Γ(M,W) := frame hx D hg hW
  have hr : IsFrame (M := M) r := Foundations.Rational.trivial hx D hg hW
  have hw' : Nonempty W := ⟨⟨_,hw⟩⟩
  have heq := le_antisymm
    (order_le φ t ht r hv hw' (frame_ne φ r hr hw') P hp hw)
    (order_le φ r hr t hw' hv (frame_ne φ t ht hv) P hw hp)
  have hr' : value φ r hw' = g⁻¹ := hval hg hW hw'
  rw [hr'] at heq
  simp only [ord,Scheme.ord_inv] at heq
  simp only [hW P hw,ord,Scheme.ord_inv,heq,neg_neg]

set_option maxHeartbeats 500000 in
theorem represents_pull (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    {D : Divisor X} (hd : Cartier D) :
    ∃ G : Divisor Y, RestrictsCartier f D G ∧
      Nonempty (pullbackModule f (sheaf hx D) ≅ sheaf hy G) := by
  let M : X.S.Modules := sheaf hx D
  have : IsInvertibleModule X.S M :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
      (invertible hx D hd)
  let N := pullbackModule f M
  have : Stacks.SheafOfModules.IsInvertible Y.S.sheaf.obj Y.S.ringCatSheaf.property N :=
    Stacks.RelativeVeryAmple.stacksIsInvertible Y.S N
  obtain ⟨φ,h⟩ := rational_coordinate hx hd
  obtain ⟨ψ⟩ := coordinate_exists N
  obtain ⟨G,hg,h'⟩ := equations_exist ψ
  have := toSheaf_isIso hy h'
  exact ⟨G,restriction (M := M) f hd hg h h',⟨asIso (toSheaf hy h')⟩⟩

end BCHM.Session3.Rank
end
