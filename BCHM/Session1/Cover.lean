module

public import BCHM.Session1.RealDegree
public import BCHM.Session1.BBRestriction
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalCurveDegree
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Finite maps of parameter curves. The fibrewise norm identity retains the
full field degree even when the cover has an inseparable part. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem prime_iff (C : Curve X) (x : C.T.S) :
    Order.coheight x = 1 ↔ x ≠ genericPoint C.T.S := by
  have hg (y : C.T.S) : y ≤ genericPoint C.T.S :=
    (genericPoint_spec C.T.S).specializes trivial
  have hle : Order.coheight x ≤ 1 := by
    have h : Order.krullDim C.T.S = 1 := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.T.S))]
      exact C.dim
    exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans h.le)
  have hz : Order.coheight x = 0 ↔ x = genericPoint C.T.S := by
    rw [Order.coheight_eq_zero]
    exact ⟨fun h => (Specializes.antisymm (show x ⤳ genericPoint C.T.S from h (hg x))
      (hg x)).eq, fun e => e.symm ▸ (show IsMax (genericPoint C.T.S) from fun y _ => hg y)⟩
  rw [Ne, ← hz]
  constructor
  · exact fun h => h.trans_ne one_ne_zero
  · exact fun hn => le_antisymm hle (Order.one_le_iff_ne_zero.mpr hn)

private theorem restrict_dominant {g : Y.S ⟶ X.S} [IsDominant g] (a : X.F) :
    RestrictsFunction g a (dominantFunctionFieldMap g a) := by
  have hη : g (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  obtain ⟨b, hb⟩ : ∃ b : X.S.presheaf.stalk (g (genericPoint Y.S)),
      algebraMap (X.S.presheaf.stalk (g (genericPoint Y.S))) X.S.functionField b = a := by
    rw [hη]
    refine ⟨a, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  refine ⟨b, hb, ?_⟩
  rw [← hb, dominantFunctionFieldMap_algebraMap]
  change _ = Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

private theorem cover_field {g : Y.S ⟶ X.S} [IsDominant g] (e : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S)) :
    e = dominantFunctionFieldMap g := by
  have hη : g (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  let i : X.S.functionField ⟶ Y.S.functionField := CommRingCat.ofHom e
  have eq : g.stalkMap (genericPoint Y.S) =
      X.S.presheaf.stalkSpecializes (specializes_of_eq hη.symm) ≫ i := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (g (genericPoint Y.S))),
      Scheme.SpecMap_stalkMap_fromSpecStalk, he, Spec.map_comp, Category.assoc]
    exact congrArg (Spec.map i ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq hη.symm)).symm
  ext a
  obtain ⟨b,hb,hb'⟩ := restrict_dominant (g := g) a
  rw [← hb', eq, ← hb]
  rfl

/-- Untwist the rational frame of a Cartier restriction by a principal divisor.
At each prime we can then compute the coefficient from *any* local equation. -/
private theorem untwist {g : Y.S ⟶ X.S} [IsDominant g] (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor Y} (h : RestrictsCartier g D G) :
    ∃ (E : Divisor Y) (s : Y.F), Principal E s ∧ ∀ Q : Prime Y, ∀ a : X.F,
      LocalEquation D (g Q.val) a → (G-E) Q = (ord Q (dominantFunctionFieldMap g a) : ℝ) := by
  obtain ⟨_, _, t, s, ht, hs, hg⟩ := h
  let e := dominantFunctionFieldMap g
  have ht0 : t ≠ 0 := by obtain ⟨_, _, h, _⟩ := ht; exact h
  have hut := (map_ne_zero_iff e e.injective).mpr ht0
  obtain ⟨E, he, _⟩ := principalExists (X := Y) (s / e t) (div_ne_zero hs hut)
  refine ⟨E, _, he, fun Q a ha => ?_⟩
  obtain ⟨u, v, hu, hv, hv0, eq⟩ := hg Q
  have ha0 : a ≠ 0 := by obtain ⟨_, _, h, _⟩ := ha; exact h
  have hao := (map_ne_zero_iff e e.injective).mpr ha0
  have hne := (map_ne_zero_iff e e.injective).mpr (div_ne_zero ha0 ht0)
  have ho : ord Q v = ord Q (e (a/t)) :=
    order_agreement hx Q hu ha ha0 hv (restrict_dominant (g := g) (a/t)) hne
  rw [map_div₀] at ho
  simp only [ord] at ho
  rw [Finsupp.sub_apply, eq, he.2, ord, ord, Scheme.ord_mul hs hv0,
    Scheme.ord_div _ hs hut, ho, Scheme.ord_div _ hao hut, ← Int.cast_sub]
  change (( _ : ℤ) : ℝ) = (Scheme.ord (e a) Q.val : ℝ)
  congr 1
  omega

private theorem curve_cover_setup (C C' : Curve X) (g : C'.T.S ⟶ C.T.S)
    (hg : g ≫ C.f = C'.f) :
    IsDominant g ∧ AlgebraicGeometry.IsFinite g ∧ g ≫ C.T.toSpec = C'.T.toSpec ∧
    (∀ x, Order.coheight (g x) = 1 ↔ Order.coheight x = 1) := by
  have hk : g ≫ C.T.toSpec = C'.T.toSpec := by
    rw [← C.overK, ← Category.assoc, hg, C'.overK]
  have hnc : ¬∃ y, ∀ x, g.base x = y := by
    rintro ⟨y, hy⟩
    obtain ⟨x, z, h⟩ := C'.nonconstant
    rw [← hg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
    exact h (congrArg C.f ((hy x).trans (hy z).symm))
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := isProper_of_isProjectiveMorphism C'.T.toSpec C'.proper
  have : IsCurve k C.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, C.dim⟩
  have : IsCurve k C'.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, C'.dim⟩
  refine ⟨isDominant_of_not_constant k C'.T.toSpec C.T.toSpec g hnc, isFinite_of_not_constant k C'.T.toSpec C.T.toSpec g hk hnc,
    hk, fun x => ?_⟩
  have he := Set.ext_iff.mp (preimage_genericPoint_of_not_constant k C'.T.toSpec C.T.toSpec g hk hnc) x
  rw [prime_iff C, prime_iff C']
  exact not_congr he

private theorem sum_fibre [IsAlgClosed k] (C C' : Curve X) (g : C'.T.S ⟶ C.T.S)
    [IsDominant g] [AlgebraicGeometry.IsFinite g] (hk : g ≫ C.T.toSpec = C'.T.toSpec)
    (hc : ∀ x, Order.coheight (g x) = 1 ↔ Order.coheight x = 1)
    (φ : Prime C'.T → Prime C.T) (hφ : ∀ Q, (φ Q).val = g Q.val)
    (P : Prime C.T) (a : C.T.F) (ha : a ≠ 0) (H : Divisor C'.T)
    (hH : ∀ Q, φ Q = P → H Q = (ord Q (dominantFunctionFieldMap g a) : ℝ)) :
    letI := (dominantFunctionFieldMap g).toAlgebra
    (∑ Q ∈ H.support with φ Q = P, H Q) =
      (Module.finrank C.T.F C'.T.F : ℝ) * (ord P a : ℝ) := by
  let e := dominantFunctionFieldMap g
  let := e.toAlgebra
  have hf (x : C'.T.S) (hx : g x = P.val) : Order.coheight x = 1 :=
    (hc x).mp (hx.symm ▸ P.property)
  have hres (Q : Prime C'.T) : g.residueDegree Q.val = 1 := by
    have h := Stacks.Chow.residueDegree_comp g C.T.toSpec Q.val
    change (g ≫ C.T.toSpec).residueDegree Q.val =
      C.T.toSpec.residueDegree (g Q.val) * _ at h
    rw [hk, curve_residue_one C' Q, ← hφ, curve_residue_one C _, one_mul] at h
    exact h.symm
  have hsum := finsum_ord_mul_residueDegree_of_isFinite g (show algebraMap C.T.F C'.T.F = e
    from rfl) (algebraMap C.T.F C'.T.F a) ((map_ne_zero_iff e e.injective).mpr ha)
    P.val P.property hf
  rw [Algebra.norm_algebraMap, Scheme.ord_pow] at hsum
  let S := H.support.filter (fun Q => φ Q = P)
  let T := S.image Subtype.val
  have hsub : (T : Set C'.T.S) ⊆ g.base ⁻¹' {P.val} := by
    intro x hx
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hx
    exact (hφ Q).symm.trans (congrArg Subtype.val (Finset.mem_filter.mp hQ).2)
  have hs : g.base ⁻¹' {P.val} ∩ Function.support
      (fun x => C'.T.S.ord (algebraMap C.T.F C'.T.F a) x * (g.residueDegree x : ℤ)) ⊆ ↑T := by
    rintro x ⟨hx, hne⟩
    let Q : Prime C'.T := ⟨x, hf x hx⟩
    have he : φ Q = P := Subtype.ext ((hφ Q).trans hx)
    refine Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, he⟩, rfl⟩
    rw [hH Q he]
    exact Int.cast_ne_zero.mpr (left_ne_zero_of_mul hne)
  rw [finsum_mem_eq_sum_of_subset _ hs hsub, Finset.sum_image Subtype.val_injective.injOn] at hsum
  simp only [hres, Nat.cast_one, mul_one] at hsum
  calc
    _ = ∑ Q ∈ S, (ord Q (e a) : ℝ) := Finset.sum_congr rfl fun Q hQ =>
      hH Q (Finset.mem_filter.mp hQ).2
    _ = _ := by exact_mod_cast hsum

theorem total_cover [IsAlgClosed k] (C C' : Curve X) (g : C'.T.S ⟶ C.T.S)
    (hg : g ≫ C.f = C'.f) (d : ℕ) (e : C.T.F →+* C'.T.F)
    (he : C'.T.S.fromSpecStalk (genericPoint C'.T.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ C.T.S.fromSpecStalk (genericPoint C.T.S))
    (hd : letI := e.toAlgebra; Module.finrank C.T.F C'.T.F = d)
    (D : Divisor C.T) (G : Divisor C'.T) (h : RestrictsCartier g D G) :
    total C'.T G = (d : ℝ) * total C.T D := by
  obtain ⟨hdom,hfin,hk,hc⟩ := curve_cover_setup C C' g hg
  have he' := cover_field (X := C.T) (Y := C'.T) e he
  subst e
  obtain ⟨E, s, hE, hu⟩ := untwist C.normal h
  let H := G - E
  let φ : Prime C'.T → Prime C.T := fun Q => ⟨g Q.val, (hc Q.val).mpr Q.property⟩
  have hm : Finsupp.mapDomain φ H = (d : ℝ) • D := by
    ext P
    obtain ⟨a, ha⟩ := frames_of_cartier h.1 P.val
    have hp (Q : Prime C'.T) (hq : φ Q = P) :
        H Q = (ord Q (dominantFunctionFieldMap g a) : ℝ) :=
      hu Q a (by change LocalEquation D (φ Q).val a; rwa [hq])
    obtain ⟨V, hv, ha0, heq⟩ := ha
    have hf := sum_fibre C C' g hk hc φ (fun _ => rfl) P a ha0 H hp
    rw [Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.smul_apply, smul_eq_mul,
      heq P hv, ← hd, ← hf, Finset.sum_filter]
    simp only [Finsupp.single_apply]
  have hz : total C.T (Finsupp.mapDomain φ H) = total C'.T H :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [hm, map_smul, smul_eq_mul, show H = G - E from rfl, map_sub, degree_principal C' hE,
    sub_zero] at hz
  exact hz.symm

end BCHM.Session1
end
end
