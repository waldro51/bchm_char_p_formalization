module

public import BCHM.Session1.Restriction
import BCHM.Session1.FrameRelations
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalCurveDegree
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The degree formula for normal projective curves over an arbitrary field.
The frame comparison and norm argument follow Session1.Cover, retaining all
residue degrees. In particular, no base change to an algebraic closure is used. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Foundations
open BCHM.Session1
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem prime_iff (hd : topologicalKrullDim X.S = 1) (x : X.S) :
    Order.coheight x = 1 ↔ x ≠ genericPoint X.S := by
  have hg (y : X.S) : y ≤ genericPoint X.S :=
    (genericPoint_spec X.S).specializes trivial
  have hle : Order.coheight x ≤ 1 := by
    have h : Order.krullDim X.S = 1 := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
      exact hd
    exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans h.le)
  have hz : Order.coheight x = 0 ↔ x = genericPoint X.S := by
    rw [Order.coheight_eq_zero]
    exact ⟨fun h => (Specializes.antisymm (show x ⤳ genericPoint X.S from h (hg x))
      (hg x)).eq, fun e => e.symm ▸ (show IsMax (genericPoint X.S) from fun y _ => hg y)⟩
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

def weighted (X : Variety k) : Divisor X →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun P => (X.toSpec.residueDegree P.val : ℝ) • LinearMap.id

theorem weighted_eq (D : Divisor X) :
    weighted X D = D.sum (fun P a => a * X.toSpec.residueDegree P.val) := by
  change D.sum (fun P a => (X.toSpec.residueDegree P.val : ℝ) * a) = _
  simp_rw [mul_comm]

theorem specDegree (P : Prime X) :
    let s := X.S.fromSpecResidueField P.val ≫ X.toSpec
    let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop ≫
      (Scheme.ΓSpecIso (X.S.residueField P.val)).hom
    letI := e.hom.toAlgebra
    X.toSpec.residueDegree P.val = Module.finrank k (X.S.residueField P.val) := by
  have eq : (X.S.fromSpecResidueField P.val ≫ X.toSpec).appTop ≫
      (Scheme.ΓSpecIso (X.S.residueField P.val)).hom = X.toSpec.appTop ≫ X.S.Γevaluation P.val := by
    rw [← X.toSpec.SpecMap_residueFieldMap_fromSpecResidueField P.val]
    simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, ← Spec.map_comp,
      Scheme.ΓSpecIso_naturality, ← Scheme.Γevaluation_naturality, Category.assoc,
      Iso.hom_inv_id_assoc]
    rfl
  dsimp only
  rw [eq]
  exact X.toSpec.residueDegree_eq_finrank P.val

private theorem weighted_principal (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = 1)
    (hp : Stacks.HProjective.IsHProjective X.toSpec) {G : Divisor X} {f : X.F}
    (h : Principal G f) : weighted X G = 0 := by
  let : X.S.Over (Spec (.of k)) := ⟨X.toSpec⟩
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have : IsVariety k X.toSpec := IsVariety.mk
  have : IsCurve k (X.S ↘ Spec (.of k)) := (isCurve_iff k X.toSpec).mpr ⟨inferInstance, hd⟩
  have : IsProper (X.S ↘ Spec (.of k)) := isProper_of_isProjectiveMorphism X.toSpec hp
  have hp : Stacks.Chow.principalDivisorDegree X.toSpec f = 0 :=
    Stacks.Chow.principalDivisorDegree_eq_zero_of_isNormal k X.S f h.1
  unfold Stacks.Chow.principalDivisorDegree at hp
  have hs : Function.support (fun x : X.S =>
      X.S.ord f x * (X.toSpec.residueDegree x : ℤ)) ⊆
      ↑(G.support.image Subtype.val) := by
    intro x hx
    have hn : X.S.ord f x ≠ 0 := fun he => hx (by simp [he])
    have hc : Order.coheight x = 1 := by
      by_contra hh
      exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hh f)
    refine Finset.mem_image.mpr ⟨⟨x,hc⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [h.2]
    exact_mod_cast hn
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image Subtype.val_injective.injOn] at hp
  rw [weighted_eq, Finsupp.sum]
  simp_rw [h.2, ord]
  exact_mod_cast hp

private theorem sum_fibre (g : Y.S ⟶ X.S)
    [IsDominant g] [AlgebraicGeometry.IsFinite g] (hk : g ≫ X.toSpec = Y.toSpec)
    (hc : ∀ x, Order.coheight (g x) = 1 ↔ Order.coheight x = 1)
    (φ : Prime Y → Prime X) (hφ : ∀ Q, (φ Q).val = g Q.val)
    (P : Prime X) (a : X.F) (ha : a ≠ 0) (H : Divisor Y)
    (hH : ∀ Q, φ Q = P → H Q = (ord Q (dominantFunctionFieldMap g a) : ℝ)) :
    letI := (dominantFunctionFieldMap g).toAlgebra
    (∑ Q ∈ H.support with φ Q = P, H Q * Y.toSpec.residueDegree Q.val) =
      (Module.finrank X.F Y.F : ℝ) * (ord P a : ℝ) * X.toSpec.residueDegree P.val := by
  let e := dominantFunctionFieldMap g
  let := e.toAlgebra
  have hf (x : Y.S) (hx : g x = P.val) : Order.coheight x = 1 :=
    (hc x).mp (hx.symm ▸ P.property)
  have hsum := finsum_ord_mul_residueDegree_of_isFinite g (show algebraMap X.F Y.F = e
    from rfl) (algebraMap X.F Y.F a) ((map_ne_zero_iff e e.injective).mpr ha)
    P.val P.property hf
  rw [Algebra.norm_algebraMap, Scheme.ord_pow] at hsum
  let S := H.support.filter (fun Q => φ Q = P)
  let T := S.image Subtype.val
  have hsub : (T : Set Y.S) ⊆ g.base ⁻¹' {P.val} := by
    intro x hx
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hx
    exact (hφ Q).symm.trans (congrArg Subtype.val (Finset.mem_filter.mp hQ).2)
  have hs : g.base ⁻¹' {P.val} ∩ Function.support
      (fun x => Y.S.ord (algebraMap X.F Y.F a) x * (g.residueDegree x : ℤ)) ⊆ ↑T := by
    rintro x ⟨hx, hne⟩
    let Q : Prime Y := ⟨x, hf x hx⟩
    have he : φ Q = P := Subtype.ext ((hφ Q).trans hx)
    refine Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, he⟩, rfl⟩
    rw [hH Q he]
    exact Int.cast_ne_zero.mpr (left_ne_zero_of_mul hne)
  rw [finsum_mem_eq_sum_of_subset _ hs hsub, Finset.sum_image Subtype.val_injective.injOn] at hsum
  calc
    _ = ∑ Q ∈ S, (ord Q (e a) : ℝ) * g.residueDegree Q.val * X.toSpec.residueDegree P.val := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have he := (Finset.mem_filter.mp hQ).2
      have hr := Stacks.Chow.residueDegree_comp g X.toSpec Q.val
      change (g ≫ X.toSpec).residueDegree Q.val =
        X.toSpec.residueDegree (g Q.val) * _ at hr
      rw [hk, ← hφ, he] at hr
      rw [hH Q he, hr, Nat.cast_mul, mul_assoc, mul_comm (g.residueDegree Q.val : ℝ)]
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast hsum

theorem weighted_cover (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hd : topologicalKrullDim X.S = 1) (hd' : topologicalKrullDim Y.S = 1)
    (hp : Stacks.HProjective.IsHProjective X.toSpec) (hq : Stacks.HProjective.IsHProjective Y.toSpec)
    (g : Y.S ⟶ X.S) (hf : AlgebraicGeometry.IsFinite g) (hs : Function.Surjective g)
    (hk : g ≫ X.toSpec = Y.toSpec) (e : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ g =
      Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (D : Divisor X) (G : Divisor Y) (h : RestrictsCartier g D G) :
    letI := e.toAlgebra
    weighted Y G = (Module.finrank X.F Y.F : ℝ) * weighted X D := by
  have hnc : ¬∃ y, ∀ x, g.base x = y := by
    rintro ⟨y, hy⟩
    have : Subsingleton X.S := by
      constructor
      intro a b
      obtain ⟨a, rfl⟩ := hs a
      obtain ⟨b, rfl⟩ := hs b
      exact (hy a).trans (hy b).symm
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S)), Order.krullDim_eq_zero] at hd
    exact zero_ne_one hd
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := isProper_of_isProjectiveMorphism Y.toSpec hq
  have : IsCurve k X.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, hd⟩
  have : IsCurve k Y.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk, hd'⟩
  have : IsDominant g := isDominant_of_not_constant k Y.toSpec X.toSpec g hnc
  have hc (x : Y.S) : Order.coheight (g x) = 1 ↔ Order.coheight x = 1 := by
    have he := Set.ext_iff.mp (preimage_genericPoint_of_not_constant k Y.toSpec X.toSpec g hk hnc) x
    rw [prime_iff hd, prime_iff hd']
    exact not_congr he
  have he' := cover_field (X := X) (Y := Y) e he
  subst e
  obtain ⟨E, s, hE, hu⟩ := untwist hx h
  let H := G - E
  let φ : Prime Y → Prime X := fun Q => ⟨g Q.val, (hc Q.val).mpr Q.property⟩
  let T := H.support.image φ ∪ D.support
  have ht : ∀ Q ∈ H.support, φ Q ∈ T := fun Q hQ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)
  let := (dominantFunctionFieldMap g).toAlgebra
  have hm (P : Prime X) :
      (∑ Q ∈ H.support with φ Q = P, H Q * Y.toSpec.residueDegree Q.val) =
        Module.finrank X.F Y.F * D P * (X.toSpec.residueDegree P.val : ℝ) := by
    obtain ⟨a, ha⟩ := frames_of_cartier h.1 P.val
    have hH (Q : Prime Y) (hq : φ Q = P) :
        H Q = (ord Q (dominantFunctionFieldMap g a) : ℝ) :=
      hu Q a (by change LocalEquation D (φ Q).val a; rwa [hq])
    obtain ⟨V, hv, ha0, heq⟩ := ha
    rw [heq P hv]
    exact sum_fibre g hk hc φ (fun _ => rfl) P a ha0 H hH
  have hz : weighted Y H = (Module.finrank X.F Y.F : ℝ) * weighted X D := by
    rw [weighted_eq, weighted_eq, Finsupp.sum, Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to ht,
      Finset.sum_subset (f := fun P => D P * (X.toSpec.residueDegree P.val : ℝ))
        (s₁ := D.support) (s₂ := T) Finset.subset_union_right (by
          intro x _ h
          rw [Finsupp.notMem_support_iff.mp h, zero_mul]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => (hm P).trans (mul_assoc _ _ _)
  rw [show H = G - E from rfl, map_sub, weighted_principal hy hd' hq hE, sub_zero] at hz
  exact hz

end BCHM.Foundations
end
end
