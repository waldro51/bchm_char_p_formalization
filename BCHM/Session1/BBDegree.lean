module

public import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! Positivity of an ample Cartier divisor on a vertical curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y : Variety k} {π : X.S ⟶ Y.S}
    {D : Divisor X} {C : Curve X} {E : Divisor C.T}

/-- A projective curve cannot be contained in a single affine open. -/
theorem outsideAffine [IsAlgClosed k] (C : Curve X) (U : X.S.Opens) (hu : IsAffineOpen U)
    (hg : C.f (genericPoint C.T.S) ∈ U) : ∃ P : Prime C.T, C.f P.val ∉ U := by
  suffices h : ∃ y : C.T.S, C.f y ∉ U by
    obtain ⟨y, hy⟩ := h
    have hlt : y < genericPoint C.T.S := by
      refine ⟨Scheme.le_iff_specializes.mpr ((genericPoint_spec C.T.S).specializes trivial), ?_⟩
      intro h
      exact hy ((Scheme.le_iff_specializes.mp h).mem_open (C.f ⁻¹ᵁ U).isOpen hg)
    have hle : (Order.coheight y : WithBot ℕ∞) ≤ 1 := by
      rw [← C.dim, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    exact ⟨⟨y, le_antisymm (by exact_mod_cast hle)
      (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩, hy⟩
  by_contra! hm
  have hf : Set.range C.f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hm x
  let g := IsOpenImmersion.lift U.ι C.f hf
  have hg' : g ≫ U.ι = C.f := IsOpenImmersion.lift_fac _ _ _
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop
  have hsurj : Function.Bijective f.hom := by
    apply IsAlgClosed.ringHom_bijective_of_isIntegral
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed C.T.toSpec
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr hsurj
  obtain ⟨x, y, he⟩ := C.nonconstant
  apply he
  rw [← hg', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  apply congrArg U.ι
  have hh : C.T.S.toSpecΓ x = C.T.S.toSpecΓ y :=
    (Spec.map f).homeomorph.injective (Subsingleton.elim _ _)
  have : IsAffine U.toScheme := hu
  apply U.toScheme.toSpecΓ.homeomorph.injective
  change U.toScheme.toSpecΓ (g x) = U.toScheme.toSpecΓ (g y)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hh]

private theorem sectionFrame (hx : IsNormal X.S) {U : X.S.Opens} {x : X.S} (hxU : x ∈ U)
    {s a : X.F} (hs : s ≠ 0) (hs' : IsSection D U 1 s) (ha : LocalEquation D x a) :
    ∃ v : X.S.presheaf.stalk x, algebraMap _ X.S.functionField v = s*a ∧
      (IsUnit v ↔ GeneratesAt D 1 s x) := by
  obtain ⟨V, hv, ha, he⟩ := ha
  let W := U ⊓ V
  have hW : x ∈ W := ⟨hxU,hv⟩
  have : Nonempty W := ⟨⟨x,hW⟩⟩
  have eqn (P : Prime X) (hP : P.val ∈ W) :
      (ord P s : ℝ) + (↑(1:ℕ) : ℝ)*D P = (ord P (s*a) : ℝ) := by
    rw [Nat.cast_one, one_mul, he P hP.2, ord, ord, ord, Scheme.ord_mul hs ha, Int.cast_add]
  obtain ⟨z, hz, _⟩ := regularInCodimensionOne hx W (s*a) (fun P hP => by
    have hh := (unroundedSectionTest D U _ _ hs).mp hs' P hP.1
    rw [eqn P hP] at hh
    exact_mod_cast hh)
  have hh := (X.S.algebraMap_germ_eq_germToFunctionField hW z).trans hz
  refine ⟨_, hh, ?_, ?_⟩
  · intro hu
    refine ⟨hs, X.S.basicOpen z, (X.S.mem_basicOpen z x hW).mpr hu, fun P hP => ?_⟩
    have hw := X.S.basicOpen_le z hP
    rw [eqn P hw, ← hz, ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : W) hP
  · rintro ⟨_, B, hb, hg⟩
    obtain ⟨v, hu, h'⟩ := germ_unit_of_order_zero hx (V := W ⊓ B) ⟨hW,hb⟩ _
      (mul_ne_zero hs ha) (fun P hP => by
        have h := hg P hP.2
        rw [eqn P hP.1] at h
        exact_mod_cast h)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hh.trans h'.symm)]

/-- Compute the pulled-back section in each local frame. Verticality
ensures all the frames needed lie over one affine open of the base. -/
theorem pulledSection (hx : IsNormal X.S) (hE : RestrictsCartier C.f D E)
    {U : X.S.Opens} (hc : ∀ x, C.f x ∈ U) {s : X.F} (hs : s ≠ 0)
    (hs' : IsSection D U 1 s) (hg : GeneratesAt D 1 s (C.f (genericPoint C.T.S))) :
    ∃ (w : C.T.F) (G : Divisor C.T), Principal G w ∧ ∀ P : Prime C.T,
      0 ≤ (G+E) P ∧ (¬ GeneratesAt D 1 s (C.f P.val) → 0 < (G+E) P) := by
  obtain ⟨_, _, t, r, ht, hr, hP⟩ := hE
  let η := genericPoint C.T.S
  obtain ⟨u, hu, he⟩ := sectionFrame hx (hc η) hs hs' ht
  let w := C.f.stalkMap η u
  have hw : w ≠ 0 := ((he.mpr hg).map (C.f.stalkMap η).hom).ne_zero
  have hf : RestrictsFunction C.f (s*t) w := ⟨u, hu, rfl⟩
  obtain ⟨G,hG,_⟩ := principalExists (w/r) (div_ne_zero hw hr)
  refine ⟨w/r, G, hG, fun P => ?_⟩
  obtain ⟨a, b, ha, hb, hb0, hE⟩ := hP P
  obtain ⟨v, hv, hv'⟩ := sectionFrame hx (hc P.val) hs hs' ha
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  have hz := restrict_mul hf hb
  rw [mul_assoc, mul_div_cancel₀ _ ht0] at hz
  have hm := restrict_germ C.f P.val v
  rw [hv] at hm
  have he' := restrict_unique hm hz
  have hn : C.f.stalkMap P.val v ≠ 0 := by
    intro h
    rw [h, map_zero] at he'
    exact mul_ne_zero hw hb0 he'.symm
  have heq : (G+E) P =
      (C.T.S.ord (algebraMap _ C.T.S.functionField (C.f.stalkMap P.val v)) P.val : ℝ) := by
    rw [Finsupp.add_apply, hG.2, hE, he', ord, ord, Scheme.ord_div _ hw hr,
      Scheme.ord_mul hr hb0, Scheme.ord_mul hw hb0, Int.cast_sub, Int.cast_add, Int.cast_add]
    ring
  rw [heq]
  refine ⟨by exact_mod_cast Scheme.ord_algebraMap_nonneg hn, fun hh => ?_⟩
  have h : C.f.stalkMap P.val v ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hh (hv'.mp ((isUnit_map_iff (C.f.stalkMap P.val).hom v).mp hu))
  have := primeStalkDVR C.normal P
  exact_mod_cast (zero_lt_one.trans_le ((Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp h))

theorem ampleCurveTotal [IsAlgClosed k] (hx : IsNormal X.S) (h : AmpleCartier π D)
    (hv : C.Vertical π) (hE : RestrictsCartier C.f D E) : 0 < total C.T E := by
  let η := genericPoint C.T.S
  obtain ⟨V, ha, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show π (C.f η) ∈ (⊤ : Y.S.Opens) from trivial)
  obtain ⟨m, s, U, _hm, hs, hU, hu, he⟩ := h.2 ⟨V,ha⟩ (C.f η) hxV
  have hc (x) : C.f x ∈ π ⁻¹ᵁ V := by
    change π (C.f x) ∈ V
    rwa [hv x η]
  have hg (x) : C.f x ∈ U ↔ GeneratesAt (m • D) 1 s (C.f x) := by
    rw [he]
    change C.f x ∈ π ⁻¹ᵁ V ∧ _ ↔ _
    rw [and_iff_right (hc x)]
    simp [GeneratesAt, Finsupp.smul_apply, nsmul_eq_mul]
  have hn := ((he _).mp hU).2.1
  have hs' : IsSection (m • D) (π ⁻¹ᵁ V) 1 s := by
    simpa [unroundedSectionTest _ _ _ _ hn, Finsupp.smul_apply, nsmul_eq_mul] using hs
  obtain ⟨w,G,hG,hp⟩ := pulledSection hx (restrict_nat hE m) hc hn hs' ((hg η).mp hU)
  obtain ⟨P, hP⟩ := outsideAffine C U hu hU
  have hpos := (hp P).2 (mt (hg _).mpr hP)
  have htot : 0 < total C.T (G + m • E) := by
    rw [total_eq]
    exact Finset.sum_pos' (fun i _ => (hp i).1)
      ⟨P, Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩
  rw [map_add, map_nsmul, degree_principal C hG, zero_add, nsmul_eq_mul] at htot
  exact pos_of_mul_pos_right htot (Nat.cast_nonneg _)

end BCHM.Session1
