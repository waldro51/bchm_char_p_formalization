module

public import BCHM.Session1.DualSmooth
public import BCHM.Session1.DualSpan
public import BCHM.Session1.IntegralChange
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! Integral elements over a prime of the smooth projection are detected
by the finitely many divisorial valuations above it. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


attribute [local instance] Variety.scalars

theorem normal_smooth (hs : Smooth P.toSpec) : IsNormal P.S := by
  refine ⟨fun _ => inferInstance,fun x => ?_⟩
  letI := stalkBase P x
  have : IsRegularRing (P.S.presheaf.stalk x ⊗[k] k) := chart_smooth k hs x
  have : IsRegularRing (P.S.presheaf.stalk x) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.rid k k _).toRingEquiv
  exact IsRegularRing.isIntegrallyClosed _

lemma prime_unique {Q Q' : Prime X} (h : Q.val ⤳ Q'.val) : Q = Q' := by
  apply Subtype.ext
  by_contra he
  have hlt : Q'.val < Q.val := ⟨Scheme.le_iff_specializes.mpr h,fun hl =>
    he (h.antisymm (Scheme.le_iff_specializes.mp hl)).eq⟩
  have hh := Order.coheight_strictAnti hlt (by simp [Q.property])
  rw [Q.property,Q'.property] at hh
  exact lt_irrefl _ hh

structure Projection (X P : Variety k) where
  f : X.S ⟶ P.S
  i : P.F →+* X.F
  finite : AlgebraicGeometry.IsFinite f
  surj : Function.Surjective f
  «over» : f ≫ P.toSpec = X.toSpec
  generic : Degree.Compatible f i
  smooth : Smooth P.toSpec
  normal : IsNormal X.S

namespace Projection
variable (a : Projection X P)

theorem integral : IsIntegralHom a.f := by have := a.finite; infer_instance

def image (Q : Prime X) : Prime P :=
  ⟨a.f Q.val,integral_coheight_one (normal_smooth a.smooth) a.normal a.integral
    a.generic.generic Q⟩

abbrev localMap (y : P.S) : P.S.presheaf.stalk y →+* X.F :=
  a.i.comp (algebraMap (P.S.presheaf.stalk y) P.S.functionField)

theorem integral_regular (Q : Prime X) (z : X.F)
    (h : (a.localMap (a.image Q).val).IsIntegralElem z) : 0 ≤ ord Q z := by
  have := primeStalkDVR a.normal Q
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) z).mp
  letI := (a.localMap (a.f Q.val)).toAlgebra
  have he : (algebraMap (X.S.presheaf.stalk Q.val) X.S.functionField).comp
      (a.f.stalkMap Q.val).hom = (RingHom.id X.F).comp (a.localMap (a.image Q).val) :=
    RingHom.ext (compatible_stalk (i := a.i) a.generic Q.val)
  have hz : _root_.IsIntegral (X.S.presheaf.stalk Q.val) (show X.S.functionField from z) :=
    _root_.IsIntegral.map_of_comp_eq (a.f.stalkMap Q.val).hom (RingHom.id X.F) he
      (show _root_.IsIntegral (P.S.presheaf.stalk (a.f Q.val)) z from h)
  exact IsIntegrallyClosed.isIntegral_iff.mp hz

lemma neighbourhood (W : Prime P) (z : X.F)
    (h : ∀ Q : Prime X, a.image Q = W → 0 ≤ ord Q z) :
    ∃ U : P.S.Opens, IsAffineOpen U ∧ W.val ∈ U ∧
      ∀ Q : Prime X, a.f Q.val ∈ U → 0 ≤ ord Q z := by
  let S := {Q : Prime X | ord Q z < 0}
  have hs : S.Finite := (finiteOrderSupport z).subset fun _ h => ne_of_lt h
  let T := ⋃ Q ∈ S, closure {a.f Q.val}
  have hT : IsClosed T := hs.isClosed_biUnion fun _ _ => isClosed_closure
  have hw : W.val ∈ (⟨Tᶜ,hT.isOpen_compl⟩ : P.S.Opens) := by
    intro hm
    obtain ⟨Q,hQ,h'⟩ := Set.mem_iUnion₂.mp hm
    exact not_lt.mpr (h Q (prime_unique (specializes_iff_mem_closure.mpr h'))) hQ
  obtain ⟨U,hu,hwu,hsub⟩ := exists_isAffineOpen_mem_and_subset hw
  refine ⟨U,hu,hwu,fun Q hQ => ?_⟩
  by_contra! hn
  exact hsub hQ (Set.mem_iUnion₂.mpr ⟨Q,hn,subset_closure rfl⟩)

theorem regular_integral (W : Prime P) (z : X.F)
    (h : ∀ Q : Prime X, a.image Q = W → 0 ≤ ord Q z) :
    (a.localMap W.val).IsIntegralElem z := by
  obtain ⟨U,hu,hw,hv⟩ := a.neighbourhood W z h
  obtain ⟨x,hx⟩ := a.surj W.val
  have hx' : x ∈ a.f ⁻¹ᵁ U := show a.f x ∈ U from hx.symm ▸ hw
  have : Nonempty U := ⟨⟨W.val,hw⟩⟩
  have : Nonempty (a.f ⁻¹ᵁ U) := ⟨⟨x,hx'⟩⟩
  obtain ⟨s,rfl,_⟩ := regularInCodimensionOne a.normal (a.f ⁻¹ᵁ U) z hv
  let j := (X.S.germToFunctionField (a.f ⁻¹ᵁ U)).hom
  let g := (P.S.presheaf.germ U W.val hw).hom
  let e := (a.f.app U).hom
  have he : (a.localMap W.val).comp g = j.comp e := by
    ext b
    change a.i (algebraMap _ P.S.functionField (P.S.presheaf.germ U _ hw b)) =
      X.S.germToFunctionField _ (a.f.app U b)
    rw [P.S.algebraMap_germ_eq_germToFunctionField hw,
      ← P.S.algebraMap_germ_eq_germToFunctionField (x := a.f x) (U := U) hx',
      ← X.S.algebraMap_germ_eq_germToFunctionField hx',← a.f.germ_stalkMap_apply U x hx',
      compatible_stalk (i := a.i) a.generic]
  letI := e.toAlgebra
  letI := (a.localMap W.val).toAlgebra
  have := a.integral
  have hi : e.IsIntegral := IsIntegralHom.isIntegral_app a.f U hu
  exact _root_.IsIntegral.map_of_comp_eq g j he (hi s)

end Projection

end BCHM.Session1.Duality
end
