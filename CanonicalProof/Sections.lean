module

public import CanonicalProof.Lattice
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Compare the coefficients of regular pluricanonical forms with the
divisorial section test, in every degree including zero. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory BCHM
universe u
namespace CanonicalProof

variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

private theorem local_test (x : X.S) {g : X.F} (hg : g ≠ 0) (f : X.F) (m : ℕ) :
    f ∈ (Submodule.span (X.S.presheaf.stalk x) {g}) ^ m ↔
    ∃ a : X.S.presheaf.stalk x, algebraMap _ X.S.functionField a = f / g ^ m := by
  rw [Submodule.span_pow, Set.singleton_pow, Submodule.mem_span_singleton]
  exact exists_congr fun a => by rw [Algebra.smul_def, eq_div_iff (pow_ne_zero _ hg)]

private theorem order_test (P : BCHM.Prime X) {g f : X.F} (hg : g ≠ 0) (hf : f ≠ 0)
    {K : Divisor X} (h : K P = (ord P g⁻¹ : ℝ)) (m : ℕ) :
    0 ≤ ord P (f / g ^ m) ↔ 0 ≤ (ord P f : ℝ) + m * K P := by
  rw [h]
  unfold ord
  rw [Scheme.ord_div _ hf (pow_ne_zero _ hg), Scheme.ord_pow, Scheme.ord_inv,
    Int.cast_neg, mul_neg, ← sub_eq_add_neg]
  norm_cast

/-- The powers of the stalks give precisely the global divisorial sections.
For the reverse implication normality extends a regular quotient from
codimension one to the whole neighbourhood of each point. -/
theorem section_iff (hx : IsNormal X.S) (e : (⋀[X.F]^n Ω[X.F⁄k]) ≃ₗ[X.F] X.F)
    (K : Divisor X)
    (h : ∀ x : X.S, ∃ g : X.F, g ≠ 0 ∧
      lattice e x = Submodule.span (X.S.presheaf.stalk x) {g} ∧ LocalEquation K x g⁻¹)
    (m : ℕ) (f : X.F) :
    (∀ x : X.S, f ∈ lattice e x ^ m) ↔ IsSection K ⊤ m f := by
  by_cases hf : f = 0
  · subst f
    exact iff_of_true (fun _ => zero_mem _) (Or.inl rfl)
  rw [unroundedSectionTest _ _ _ _ hf]
  constructor
  · intro hf' P _
    obtain ⟨g,hg,hl,V,hP,_,he⟩ := h P.val
    have hmem := hf' P.val
    rw [hl, local_test P.val hg] at hmem
    obtain ⟨a,ha⟩ := hmem
    apply (order_test P hg hf (he P hP) m).mp
    have ha0 : a ≠ 0 := fun h0 => div_ne_zero hf (pow_ne_zero m hg)
      (by rw [← ha, h0, map_zero])
    unfold ord
    rw [← ha]
    exact Scheme.ord_algebraMap_nonneg ha0
  · intro hs x
    obtain ⟨g,hg,hl,V,hxV,_,he⟩ := h x
    have : Nonempty V := ⟨⟨x,hxV⟩⟩
    rw [hl, local_test x hg]
    obtain ⟨s,hs',_⟩ := regularInCodimensionOne hx V (f / g ^ m)
      (fun P hP => (order_test P hg hf (he P hP) m).mpr (hs P trivial))
    exact ⟨X.S.presheaf.germ V x hxV s,
      (X.S.algebraMap_germ_eq_germToFunctionField hxV s).trans hs'⟩

end CanonicalProof
end
