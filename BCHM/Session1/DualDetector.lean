module

public import BCHM.Session1.DualProjection
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! One functional detects all regularity conditions, even if we use
only global regular functions to test for poles over the chosen prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


namespace Projection
attribute [local instance] Variety.scalars

variable (a : Projection X P)

def Generated : Prop :=
  letI := a.i.toAlgebra
  Submodule.span P.F {x : X.F | _root_.IsIntegral k x} = ⊤

theorem generated_iff : a.Generated ↔
    (letI := a.i.toAlgebra
     ∃ C : IntermediateField k X.F, Module.Finite k C ∧ Submodule.span P.F (C : Set X.F) = ⊤) := by
  letI := a.i.toAlgebra
  have : Module.Finite P.F X.F := a.generic.finite a.finite
  constructor
  · intro h
    change Submodule.span P.F {x : X.F | _root_.IsIntegral k x} = ⊤ at h
    obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
      {x : X.F | _root_.IsIntegral k x} (R := P.F)).mp (by rw [h]; exact Module.Finite.fg_top)
    refine ⟨IntermediateField.adjoin k (s : Set X.F),
      IntermediateField.finiteDimensional_adjoin (fun x h => hs h),?_⟩
    apply top_unique
    rw [← h,he]
    exact Submodule.span_mono (IntermediateField.subset_adjoin k _)
  rintro ⟨C,hC,hs⟩
  unfold Generated
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  exact fun x hx => (Algebra.IsIntegral.isIntegral (⟨x,hx⟩ : C)).map C.val

lemma generated_by_test (hp : IsHProjective X.toSpec)
    (D : Divisor X) (K : Divisor P) (τ : X.F →+ P.F) (ht : τ ≠ 0)
    (hl : ∀ b x, τ (a.i b*x) = b*τ x)
    (h : ∀ V : P.S.Opens, Nonempty V → ∀ z : X.F,
      IsSection D (a.f ⁻¹ᵁ V) 1 z ↔
        ∀ t, IsSection 0 (a.f ⁻¹ᵁ V) 1 t → IsSection K V 1 (τ (z*t))) :
    a.Generated :=
  a.generated_iff.mpr (constant_span a.normal (normal_smooth a.smooth)
    hp a.finite a.generic D K τ ht hl h)

theorem over_constants : letI := a.i.toAlgebra; IsScalarTower k P.F X.F := by
  letI := a.i.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun z => (a.generic.scalars a.over z).symm

theorem at_base (W : Prime P) (x : X.F) (hx : _root_.IsIntegral k x) :
    (a.localMap W.val).IsIntegralElem x := by
  letI := stalkBase P W.val
  letI := (a.localMap W.val).toAlgebra
  have ht := stalk_tower (P := P) W.val
  have he : (a.localMap W.val).comp (algebraMap k (P.S.presheaf.stalk W.val)) =
      (RingHom.id X.F).comp (algebraMap k X.F) := by
    ext z
    change a.i (algebraMap _ P.S.functionField (algebraMap k (P.S.presheaf.stalk W.val) z)) =
      algebraMap k X.F z
    rw [← IsScalarTower.algebraMap_apply]
    exact a.generic.scalars a.over z
  exact _root_.IsIntegral.map_of_comp_eq _ (RingHom.id X.F) he hx

include a in
theorem constant_section (x : X.F) (hx : _root_.IsIntegral k x) :
    IsSection 0 ⊤ 1 x := by
  refine .inr fun Q _ => ?_
  simpa using a.integral_regular Q x (a.at_base _ _ hx)

structure Detector (τ : X.F →+ P.F) : Prop where
  nonzero : τ ≠ 0
  linear : ∀ c x, τ (a.i c*x) = c*τ x
  forward : ∀ W : Prime P, ∀ z : X.F,
    (∀ Q : Prime X, a.image Q = W → 0 ≤ ord Q z) → 0 ≤ ord W (τ z)
  reverse : ∀ W : Prime P, ∀ z : X.F,
    (∀ c, IsSection 0 ⊤ 1 c → 0 ≤ ord W (τ (z*c))) →
    ∀ Q : Prime X, a.image Q = W → 0 ≤ ord Q z

theorem detector (h : a.Generated) : ∃ τ, a.Detector τ := by
  letI := a.i.toAlgebra
  have := a.over_constants
  obtain ⟨C,hC,hs⟩ := a.generated_iff.mp h
  have : IsRegularRing (P.F ⊗[k] C) := smooth_generic C a.smooth
  have hr : Set.range C.val = (C : Set X.F) := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  obtain ⟨τ,hτ,hh⟩ := pairing (F := P.F) C.val (by rw [hr]; exact hs)
  have hv (W : Prime P) :
      (∀ z : X.F, (a.localMap W.val).IsIntegralElem z → 0 ≤ ord W (τ z)) ∧
      ∀ z : X.F, (∀ c, IsSection 0 ⊤ 1 c → 0 ≤ ord W (τ (z*c))) →
        (a.localMap W.val).IsIntegralElem z := by
    let R := P.S.presheaf.stalk W.val
    letI := stalkBase P W.val
    have : IsScalarTower k R P.F := stalk_tower W.val
    letI := (a.localMap W.val).toAlgebra
    have : IsScalarTower R P.F X.F := IsScalarTower.of_algebraMap_eq' rfl
    have : IsRegularRing (R ⊗[k] C) := chart_smooth C a.smooth W.val
    have := primeStalkDVR (normal_smooth a.smooth) W
    have hi (c : C) : _root_.IsIntegral k (C.val c) :=
      (Algebra.IsIntegral.isIntegral c).map C.val
    obtain ⟨hf,hb⟩ := hh (R := R) (fun c => a.at_base W _ (hi c))
    refine ⟨fun z hz => (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := W.val) _).mp
      (hf z hz),fun z hz => hb z fun c =>
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := W.val) _).mpr
        (hz _ (a.constant_section _ (hi c)))⟩
  refine ⟨τ.toAddMonoidHom,?_,fun c x => τ.map_smul c x,?_,?_⟩
  · intro hz
    exact hτ (LinearMap.ext fun x => DFunLike.congr_fun hz x)
  · exact fun W z hz => (hv W).1 z (a.regular_integral W z hz)
  · rintro W z hz Q rfl
    exact a.integral_regular Q z ((hv _).2 z hz)

end Projection

end BCHM.Session1.Duality
end
