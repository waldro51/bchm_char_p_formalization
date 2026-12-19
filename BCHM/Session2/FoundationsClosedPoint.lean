module

public import BCHM.Intersection
public import BCHM.Session1.PrincipalDegree
import BCHM.Session1.BBSections
import Mathlib.RingTheory.Norm.Defs
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Points of large degree on generic curves

If the base function field has a divisorial valuation, closed points on
a normal proper curve with that field of constants have unbounded degree.
To find a point with degree at least n, prescribe the n-th power of a
nonconstant rational function to be a uniformizer on the base. Taking
norms in the residue field shows that n divides the degree.
-/

universe u
@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective CategoryTheory
open scoped Classical
namespace BCHM.Foundations.Localization
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

private theorem uniformizer (hx : IsNormal X.S) (P : Prime X) :
    ∃ z : X.F, z ≠ 0 ∧ ord P z = 1 := by
  have := primeStalkDVR hx P
  obtain ⟨x,hx'⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  exact ⟨_,Scheme.algebraMap_functionField_ne_zero hx'.ne_zero,Scheme.ord_algebraMap_irreducible hx'⟩

private theorem scalar_order (P : Prime X) (a : k) (ha : a ≠ 0) :
    ord P (algebraMap k X.F a) = 0 := by
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map f.hom) (Opens.mem_top P.val)

private theorem inverse_constant (hx : IsNormal X.S) (hc : hZero (0 : Divisor X) = 1)
    {f : X.F} (h : ∀ P : Prime X, ord P f ≤ 0) : ∃ a : k, algebraMap k X.F a = f := by
  let V := BB.sectionSpace hx 0
  have hv : Module.finrank k V = 1 := by
    change Module.finrank k (Submodule.span k (V : Set X.F)) = 1 at hc
    rwa [Submodule.span_eq] at hc
  let v : V := ⟨1,Or.inr fun P _ => by simp [ord]⟩
  have hv' : v ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1 : X.F) = 0)
  have hf : f⁻¹ ∈ V := by
    refine Or.inr fun P _ => ?_
    have := h P
    simpa [ord] using this
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hv hv' (⟨f⁻¹,hf⟩ : V)
  have he : algebraMap k X.F a * 1 = f⁻¹ := congrArg Subtype.val ha
  rw [mul_one] at he
  exact ⟨a⁻¹,by rw [map_inv₀,he,inv_inv]⟩

private theorem high_point (hx : IsNormal X.S) (hc : hZero (0 : Divisor X) = 1)
    [Nonempty (Prime X)] (a : k) (n : ℕ) (hn : 0 < n) :
    ∃ (P : Prime X) (t : X.F), 0 < ord P (t^n - algebraMap k X.F a) ∧
      t^n - algebraMap k X.F a ≠ 0 ∧ 0 ≤ ord P t := by
  let Q := Classical.arbitrary (Prime X)
  obtain ⟨t,ht,ho⟩ := uniformizer hx Q
  have nh (c : k) : algebraMap k X.F c ≠ t^n := by
    intro h
    have hc' : c ≠ 0 := fun e => pow_ne_zero n ht (h.symm.trans (by simp [e]))
    have h' := scalar_order Q c hc'
    unfold ord at ho h'
    rw [h,Scheme.ord_pow,ho,mul_one] at h'
    omega
  let f := t^n - algebraMap k X.F a
  have hpos : ∃ P : Prime X, 0 < ord P f := by
    by_contra! h
    obtain ⟨c,hc⟩ := inverse_constant hx hc h
    exact nh (c+a) (by rw [map_add,hc,sub_add_cancel])
  obtain ⟨P,hP⟩ := hpos
  have := primeStalkDVR hx P
  refine ⟨P,t,hP,sub_ne_zero.mpr (nh a).symm,?_⟩
  have he : f + algebraMap k X.F a = t^n := sub_add_cancel _ _
  have hn' : f + algebraMap k X.F a ≠ 0 := by rw [he];exact pow_ne_zero _ ht
  have hv := Scheme.ord_add (x := P.val) hn'
  rw [he,Scheme.ord_pow] at hv
  have ha : 0 ≤ Scheme.ord (algebraMap k X.F a) P.val := by
    by_cases h : a = 0
    · simp [h]
    exact (scalar_order P _ h).ge
  have hmul : 0 ≤ (n : ℤ) * ord P t := (le_min hP.le ha).trans hv
  exact nonneg_of_mul_nonneg_right hmul (by exact_mod_cast hn)

theorem high_degree {U : Variety k} (hu : IsNormal U.S) (Q : Prime U) {C : Variety U.F}
    (hx : IsNormal C.S) (hp : IsHProjective C.toSpec) (hc : hZero (0 : Divisor C) = 1)
    [Nonempty (Prime C)] (hcl : ∀ P : Prime C, IsClosed ({P.val} : Set C.S))
    (n : ℕ) (hn : 0 < n) : ∃ P : Prime C, n ≤ C.toSpec.residueDegree P.val := by
  obtain ⟨a,ha,ho⟩ := uniformizer hu Q
  obtain ⟨P,t,hv,ht,hg⟩ := high_point hx hc a n hn
  have := isProper_of_isProjectiveMorphism C.toSpec hp
  have := primeStalkDVR hx P
  let R := C.S.presheaf.stalk P.val
  let E := IsLocalRing.ResidueField R
  let g := (Scheme.ΓSpecIso (.of U.F)).inv ≫ C.toSpec.appTop
  let : Algebra U.F R := (g ≫ C.S.presheaf.germ ⊤ P.val trivial).hom.toAlgebra
  have : Module.Finite U.F E := Session1.residueFinite C _ (hcl P)
  obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) t).mpr hg
  have he : algebraMap R C.F (u^n - algebraMap U.F R a) = t^n - algebraMap U.F C.F a := by
    rw [map_sub,map_pow,hu]
    exact congrArg (t^n - ·) (C.S.algebraMap_germ_eq_germToFunctionField
      (show P.val ∈ (⊤ : C.S.Opens) from trivial) (g a))
  have h0 : u^n - algebraMap U.F R a ≠ 0 := fun h => ht (he.symm.trans (by rw [h,map_zero]))
  have hz : IsLocalRing.residue R (u^n - algebraMap U.F R a) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,Scheme.mem_maximalIdeal_iff_one_le_ord h0,he]
    exact Int.add_one_le_iff.mpr hv
  rw [map_sub,map_pow,sub_eq_zero] at hz
  change IsLocalRing.residue R u ^ n = algebraMap U.F E a at hz
  have h := congrArg (Algebra.norm U.F) hz
  rw [map_pow,Algebra.norm_algebraMap] at h
  have hv' := congrArg (ord Q) h
  unfold ord at hv' ho
  rw [Scheme.ord_pow,Scheme.ord_pow,ho,mul_one] at hv'
  have hd : (0 : ℤ) < Module.finrank U.F E := by exact_mod_cast Module.finrank_pos
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hl := pos_of_mul_pos_right (hd.trans_eq hv'.symm) hn'.le
  have hle := le_mul_of_one_le_right hn'.le (Int.add_one_le_iff.mpr hl)
  refine ⟨P,?_⟩
  rw [C.toSpec.residueDegree_eq_finrank]
  exact_mod_cast hle.trans_eq hv'

end BCHM.Foundations.Localization
end
