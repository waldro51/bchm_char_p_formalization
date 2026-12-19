module

public import BCHM.Session1.Restriction
public import BCHM.Session1.JetLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restricting a system of sections to a subvariety using a common
section nonvanishing at its generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open Session1
variable {k : Type u} [Field k] {X W : Variety k} {f : W.S ⟶ X.S}
  {D : Divisor X} {B : Divisor W}
attribute [local instance] Variety.scalars

theorem sectionAtFrame (hx : IsNormal X.S) {s a : X.F} (hs : s ≠ 0)
    (hs' : IsSection D ⊤ 1 s) {x : X.S} (ha : LocalEquation D x a) :
    ∃ u : X.S.presheaf.stalk x, algebraMap _ X.S.functionField u = s*a := by
  obtain ⟨U,hU,ha,h⟩ := ha
  apply germ_of_order_nonneg hx hU
  intro P hP
  have hh := (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  rw [Nat.cast_one,one_mul,h P hP] at hh
  rw [ord,Scheme.ord_mul hs ha]
  exact_mod_cast hh

theorem nonvanishingFrame (hx : IsNormal X.S) {s a : X.F} {x : X.S}
    (hg : GeneratesAt D 1 s x) (ha : LocalEquation D x a) :
    ∃ u : X.S.presheaf.stalk x, IsUnit u ∧ algebraMap _ X.S.functionField u = s*a := by
  obtain ⟨hs,V,hV,h⟩ := hg
  obtain ⟨U,hU,ha,he⟩ := ha
  refine germ_unit_of_order_zero hx (V := U ⊓ V) ⟨hU,hV⟩ _ (mul_ne_zero hs ha) ?_
  intro P hP
  have hh := h P hP.2
  rw [Nat.cast_one,one_mul,he P hP.1] at hh
  rw [ord,Scheme.ord_mul hs ha]
  exact_mod_cast hh

theorem restrictedCoordinates (hx : IsNormal X.S) (hr : RestrictsCartier f D B)
    (s : X.F) (hg : GeneratesAt D 1 s (f (genericPoint W.S))) :
    ∃ t : W.F, t ≠ 0 ∧ ∀ (z : X.F) (w : W.F), z ≠ 0 → IsSection D ⊤ 1 z →
      RestrictsFunction f (z/s) w → IsSection B ⊤ 1 (t*w) := by
  obtain ⟨_,_,a,b,ha,hb,hP⟩ := hr
  obtain ⟨u,hu,he⟩ := nonvanishingFrame hx hg ha
  let v := f.stalkMap (genericPoint W.S) u
  have hv : v ≠ 0 := (hu.map (f.stalkMap _).hom).ne_zero
  have hv' : RestrictsFunction f (s*a) v := ⟨u,he,rfl⟩
  have ht := div_ne_zero hv hb
  refine ⟨v/b,ht,fun z w hz hZ hw => ?_⟩
  by_cases h0 : w = 0
  · exact Or.inl (by rw [h0,mul_zero])
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero ht h0)).mpr
  intro P _
  obtain ⟨c,d,hc,hd,hd',hB⟩ := hP P
  obtain ⟨r,hr⟩ := sectionAtFrame hx hz hZ hc
  have hsa : s ≠ 0 := hg.1
  have ha' : a ≠ 0 := by obtain ⟨_,_,h,_⟩ := ha; exact h
  have h := restrict_mul (restrict_mul hw hv') hd
  rw [← mul_assoc (z/s) s a,div_mul_cancel₀ _ hsa,mul_assoc z,mul_div_cancel₀ _ ha'] at h
  have hr' := restrict_germ f P.val r
  rw [hr] at hr'
  have hEq := restrict_unique hr' h
  have hn : f.stalkMap P.val r ≠ 0 := by
    intro h
    rw [h,map_zero] at hEq
    exact mul_ne_zero (mul_ne_zero h0 hv) hd' hEq.symm
  have hh := Scheme.ord_algebraMap_nonneg hn
  rw [hEq,Scheme.ord_mul (mul_ne_zero h0 hv) hd',Scheme.ord_mul h0 hv] at hh
  rw [Nat.cast_one,one_mul,hB,ord,Scheme.ord_mul ht h0,Scheme.ord_div _ hv hb,
    ord,Scheme.ord_mul hb hd']
  push_cast
  linarith only [show (0:ℝ) ≤ ((W.S.ord w P.val : ℝ) + W.S.ord v P.val) +
    W.S.ord d P.val by exact_mod_cast hh]

theorem linearSection (hx : IsNormal X.S) {ι : Type*} (z : ι → X.F)
    (s : X.F) (h : ∀ i, IsSection D ⊤ 1 (s * z i)) {x : X.F}
    (hx' : x ∈ Submodule.span k (Set.range z)) : IsSection D ⊤ 1 (s*x) := by
  apply section_span_mem hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span (h i)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c x _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

end BCHM.NR.Projection
end
