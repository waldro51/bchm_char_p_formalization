module

public import BCHM.Session1.DualTransport
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.ChartClearing

/-! The forward implication of the comparison over an algebraically
closed field. The all-opens condition forces the projection to be an
isomorphism, so only the smooth case can occur. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open BB.Line
attribute [local instance] Variety.scalars
variable [IsAlgClosed k]
namespace Projection
variable (r : Projection X P)

theorem surjective_field (hg : r.Generated) : Function.Surjective r.i := by
  letI := r.i.toAlgebra
  obtain ⟨C,hC,hs⟩ := r.generated_iff.mp hg
  intro x
  have hx : x ∈ Submodule.span P.F (C : Set X.F) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 (⟨x,hx⟩ : C)
    exact ⟨algebraMap k P.F y,(r.generic.scalars r.over y).trans (congrArg Subtype.val hy)⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨_,map_add r.i a b⟩
  | smul a x _ hx =>
    obtain ⟨b,rfl⟩ := hx
    exact ⟨_,map_mul r.i a b⟩

theorem iso (hg : r.Generated) : IsIso r.f := by
  have := r.integral
  exact finite_generic_iso (normal_smooth r.smooth) r.f r.i r.generic
    ⟨r.i.injective,r.surjective_field hg⟩

theorem differential (hp : IsHProjective X.toSpec) (hg : r.Generated)
    {K : Divisor P} (hk : IsCanonical K) {D : Divisor X} {b : X.F}
    (h : r.Relates K D b) : IsCanonical D := by
  have := r.iso hg
  have hs : Smooth X.toSpec := by
    have := r.smooth
    rw [← r.over]
    infer_instance
  have hc : IsPullback r.f X.toSpec P.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    have ei : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := rfl
    rw [ei,Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id,r.over]⟩
  let C : Extension P X := ⟨r.f,r.i,normal_smooth r.smooth,r.normal,hp,hc,r.generic⟩
  obtain ⟨J,hJ,hJe⟩ := smooth_pull C r.smooth hs hk
  obtain ⟨B,hB,_⟩ := principalExists b h.1
  suffices D = J + B by rw [this]; exact hJ.changeFrame hB
  ext Q
  obtain ⟨u,hu,he⟩ := frame (normal_smooth r.smooth) (integral_of_canonical hk) (r.image Q)
  obtain ⟨_,hv,_,ht⟩ := hJe Q.val u (eqn_at_prime hu he)
  have eq : J Q = (ord Q (r.i u) : ℝ) := ht Q hv
  rw [h.2 Q u hu he,Finsupp.add_apply,eq,hB.2,ord,
    Scheme.ord_mul ((map_ne_zero r.i).mpr hu) h.1,Int.cast_add]
  rfl

end Projection

end BCHM.Session1.Duality
end
