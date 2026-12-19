module
public import BCHM.GenericFibreSteps
public import BCHM.Session1.FibreRegular
import BCHM.Session1.IntegralChange
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integral morphisms of normal varieties. At each height-one point
the upper local ring is a localization of the integral closure of the
lower one in the extension of function fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

variable {p : ℕ}

def regularRing (X : Variety k) (x : X.S) : Subring X.F :=
  (algebraMap (X.S.presheaf.stalk x) X.S.functionField).range

def orderTest (Q : Prime Y) : OrderTest Y.F where
  v z := ord Q z
  zero := by simp [ord]
  mul := fun hx hy => Scheme.ord_mul hx hy

lemma regularOrder (hy : IsNormal Y.S) (Q : Prime Y) (x : Y.F) :
    x ∈ regularRing Y Q.val ↔ 0 ≤ (orderTest Q).v x := by
  have := primeStalkDVR hy Q
  exact Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) x

def Carries (a : FieldMap Y X) (φ : Operator p X.F) (θ : Operator p Y.F) : Prop :=
  ∀ (Q : Prime Y) (t : X.F),
    (∀ z ∈ regularRing X (a.f Q.val), φ.fn (t*z) ∈ regularRing X (a.f Q.val)) →
    ∀ x ∈ regularRing Y Q.val, θ.fn (a.i t*x) ∈ regularRing Y Q.val

def Transfers (p : ℕ) (a : FieldMap Y X) : Prop :=
  ∀ φ : Operator p X.F, ∃ θ : Operator p Y.F, Carries a φ θ

variable (a : FieldMap Y X)
abbrev baseMap (y : Y.S) : X.S.presheaf.stalk (a.f y) →+* Y.F :=
  a.i.comp (algebraMap (X.S.presheaf.stalk (a.f y)) X.S.functionField)

theorem regular_integral (hy : IsNormal Y.S) (Q : Prime Y) (z : Y.F)
    (h : (baseMap a Q.val).IsIntegralElem z) : 0 ≤ (orderTest Q).v z := by
  have := primeStalkDVR hy Q
  apply (regularOrder hy Q z).mp
  letI := (baseMap a Q.val).toAlgebra
  have he : (algebraMap (Y.S.presheaf.stalk Q.val) Y.S.functionField).comp
      (a.f.stalkMap Q.val).hom = (RingHom.id Y.F).comp (baseMap a Q.val) := by
    exact RingHom.ext (compatible_stalk (i := a.i) a.generic Q.val)
  have hz : _root_.IsIntegral (Y.S.presheaf.stalk Q.val) (show Y.S.functionField from z) :=
    _root_.IsIntegral.map_of_comp_eq (a.f.stalkMap Q.val).hom (RingHom.id Y.F) he
      (show _root_.IsIntegral (X.S.presheaf.stalk (a.f Q.val)) z from h)
  exact IsIntegrallyClosed.isIntegral_iff.mp hz

lemma integral_from_chart (hf : IsIntegralHom a.f) (y : Y.S)
    (O : X.S.Opens) (hO : IsAffineOpen O) (hy : a.f y ∈ O)
    (s : Γ(Y.S,a.f ⁻¹ᵁ O)) :
    (baseMap a y).IsIntegralElem (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
      (Y.S.presheaf.germ _ y hy s)) := by
  let j := (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField).comp
    (Y.S.presheaf.germ (a.f ⁻¹ᵁ O) y hy).hom
  let g := (X.S.presheaf.germ O (a.f y) hy).hom
  let e := (a.f.app O).hom
  have he : (baseMap a y).comp g = j.comp e := by
    ext b
    change a.i (algebraMap _ X.S.functionField (X.S.presheaf.germ O _ hy b)) =
      algebraMap _ Y.S.functionField (Y.S.presheaf.germ _ y hy (a.f.app O b))
    rw [← compatible_stalk (i := a.i) a.generic,a.f.germ_stalkMap_apply O y hy]
  letI := e.toAlgebra
  letI := (baseMap a y).toAlgebra
  have hi : e.IsIntegral := IsIntegralHom.isIntegral_app a.f O hO
  exact _root_.IsIntegral.map_of_comp_eq g j he (hi s)

theorem localize_integral (hy : IsNormal Y.S) (hf : IsIntegralHom a.f)
    (Q : Prime Y) (x : Y.F) (hx : x ∈ regularRing Y Q.val) :
    ∃ d : Y.F, (baseMap a Q.val).IsIntegralElem d ∧ d ≠ 0 ∧
      (orderTest Q).v d = 0 ∧ (baseMap a Q.val).IsIntegralElem (d*x) := by
  have := primeStalkDVR hy Q
  obtain ⟨O,hO,hq,_⟩ := exists_isAffineOpen_mem_and_subset
    (show a.f Q.val ∈ (⊤ : X.S.Opens) from trivial)
  let V := a.f ⁻¹ᵁ O
  have hv : IsAffineOpen V := hO.preimage a.f
  let q : V := ⟨Q.val,hq⟩
  let M := (hv.primeIdealOf q).asIdeal.primeCompl
  let A := Y.S.presheaf.stalk q.val
  letI : Algebra Γ(Y.S,V) A := Y.S.presheaf.algebra_section_stalk q
  have : IsLocalization M A := hv.isLocalization_stalk q
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨⟨b,d⟩,he⟩ := IsLocalization.surj M (show A from u)
  change u * algebraMap Γ(Y.S,V) A d.val = algebraMap Γ(Y.S,V) A b at he
  have hd := IsLocalization.map_units A d
  refine ⟨_,integral_from_chart a hf Q.val O hO hq d.val,
    Scheme.algebraMap_functionField_ne_zero hd.ne_zero,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hd,?_⟩
  change (baseMap a Q.val).IsIntegralElem
    (algebraMap A Y.S.functionField (algebraMap Γ(Y.S,V) A d.val) *
      algebraMap A Y.S.functionField u)
  rw [← map_mul,mul_comm,he]
  exact integral_from_chart a hf Q.val O hO hq b


end BCHM.Session1.Transport
end
