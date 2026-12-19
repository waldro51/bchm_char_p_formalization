module

public import BCHM.Session1.DegreeFrame
import BCHM.Session1.IntegralChange
import BCHM.Session1.FibreOperator
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! The all-opens test for duality has a strong consequence on the
entire variety. A nonzero functional vanishing on the global constants
would give a whole rational line of sections of a fixed divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


theorem global_integral (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (t : X.F) (ht : IsSection 0 ⊤ 1 t) :
    letI := X.scalars
    _root_.IsIntegral k t := by
  letI := X.scalars
  rcases ht with rfl|ht
  · exact isIntegral_zero
  obtain ⟨s,rfl,_⟩ := regularInCodimensionOne hx ⊤ t (fun Q hQ => by simpa using ht Q hQ)
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let g := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom
  have hg : g.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed X.toSpec
  letI := g.toAlgebra
  exact _root_.IsIntegral.map_of_comp_eq (RingHom.id k) (X.S.germToFunctionField ⊤).hom
    rfl (hg s)

variable {f : X.S ⟶ P.S} {i : P.F →+* X.F}

lemma no_line (hx : IsNormal X.S) (hn : IsNormal P.S)
    (hf : AlgebraicGeometry.IsFinite f) (hi : Degree.Compatible f i)
    (Q : Prime X) (D : Divisor X) (z : X.F) (hz : z ≠ 0)
    (h : ∀ a : P.F, IsSection D ⊤ 1 (i a*z)) : False := by
  have hq := integral_coheight_one hn hx (inferInstance : IsIntegralHom f) hi.generic Q
  obtain ⟨e,he,ho⟩ := ramification_index hn hx (i := i) hi Q hq
  have := primeStalkDVR hn ⟨_,hq⟩
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible (P.S.presheaf.stalk (f Q.val))
  let u := algebraMap (P.S.presheaf.stalk (f Q.val)) P.S.functionField b
  let m := -(max (ord Q z + ⌊D Q⌋) 0 + 1)
  have hm : m < 0 := by unfold m; omega
  have hu : u^m ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hb.ne_zero)
  have hv := (map_ne_zero_iff i i.injective).mpr hu
  have hb' : Scheme.ord (u^m) (f Q.val) = m := Scheme.ord_zpow_algebraMap_irreducible hb m
  have hk := (h (u^m)).resolve_left (mul_ne_zero hv hz) Q trivial
  have heq : ord Q (i (u^m)*z) = (e : ℤ)*m + ord Q z := by
    rw [ord,Scheme.ord_mul hv hz,ho _ hu,hb']; rfl
  rw [heq,Nat.cast_one,one_mul] at hk
  have hd : (e : ℤ)*m ≤ m := by
    simpa using mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ e by omega) hm.le
  unfold m at *
  omega

theorem global_span (hx : IsNormal X.S) (hn : IsNormal P.S)
    (hf : AlgebraicGeometry.IsFinite f) (hi : Degree.Compatible f i)
    (D : Divisor X) (τ : X.F →+ P.F) (ht : τ ≠ 0)
    (hl : ∀ a x, τ (i a*x) = a*τ x)
    (h : ∀ z, (∀ x, IsSection 0 ⊤ 1 x → τ (z*x) = 0) → IsSection D ⊤ 1 z) :
    letI := i.toAlgebra
    Submodule.span P.F {x : X.F | IsSection 0 ⊤ 1 x} = ⊤ := by
  letI := i.toAlgebra
  have : Module.Finite P.F X.F := hi.finite hf
  let S := {x : X.F | IsSection 0 ⊤ 1 x}
  by_cases hQ : Nonempty (Prime X)
  · obtain ⟨Q⟩ := hQ
    by_contra hs
    obtain ⟨g,hg,hg'⟩ := Submodule.exists_le_ker_of_lt_top
      (Submodule.span P.F S) (lt_top_iff_ne_top.mpr hs)
    let l₀ : X.F →ₗ[P.F] P.F := { τ with map_smul' := hl }
    have hl0 : l₀ ≠ 0 := fun he => ht (AddMonoidHom.ext fun x => DFunLike.congr_fun he x)
    obtain ⟨z,hz⟩ := Transport.represents l₀ hl0 g
    have hnz : z ≠ 0 := by
      intro he
      apply hg
      ext x
      simpa [he] using (hz x).symm
    apply (no_line hx hn hf hi Q D z hnz)
    intro a
    apply h
    intro x hx'
    have hg0 : g x = 0 := hg' (Submodule.subset_span (show x ∈ S from hx'))
    rw [mul_assoc,hl,mul_comm z,show τ (x*z) = g x from hz x,hg0,mul_zero]
  apply top_unique
  intro x _
  exact Submodule.subset_span (show IsSection 0 ⊤ 1 x from .inr fun Q => (hQ ⟨Q⟩).elim)



theorem constant_span (hx : IsNormal X.S) (hn : IsNormal P.S)
    (hp : IsHProjective X.toSpec) (hf : AlgebraicGeometry.IsFinite f) (hi : Degree.Compatible f i)
    (D : Divisor X) (K : Divisor P) (τ : X.F →+ P.F) (ht : τ ≠ 0)
    (hl : ∀ a x, τ (i a*x) = a*τ x)
    (h : ∀ V : P.S.Opens, Nonempty V → ∀ z : X.F,
      IsSection D (f ⁻¹ᵁ V) 1 z ↔
        ∀ t, IsSection 0 (f ⁻¹ᵁ V) 1 t → IsSection K V 1 (τ (z*t))) :
    letI := X.scalars
    letI := i.toAlgebra
    ∃ C : IntermediateField k X.F, Module.Finite k C ∧
      Submodule.span P.F (C : Set X.F) = ⊤ := by
  letI := X.scalars
  letI := i.toAlgebra
  have : Module.Finite P.F X.F := hi.finite hf
  have hs := global_span hx hn hf hi D τ ht hl (by
    intro z hz
    have ht' := h ⊤ (by exact ⟨⟨genericPoint P.S,trivial⟩⟩) z
    rw [Scheme.Hom.preimage_top] at ht'
    exact ht'.mpr fun t h0 => .inl (hz t h0))
  obtain ⟨s,hs',hss⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {x : X.F | IsSection 0 ⊤ 1 x} (R := P.F)).mp (by rw [hs]; exact Module.Finite.fg_top)
  let C := IntermediateField.adjoin k (s : Set X.F)
  refine ⟨C,IntermediateField.finiteDimensional_adjoin (fun x h =>
    global_integral hx hp x (hs' h)),?_⟩
  apply top_unique
  rw [← hs,hss]
  exact Submodule.span_mono (IntermediateField.subset_adjoin k _)

end BCHM.Session1.Duality
end
