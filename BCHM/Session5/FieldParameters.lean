module

public import BCHM.Session5.FieldTensor
public import BCHM.Session3.ParameterForms
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.LinearAlgebra.Basis.VectorSpace
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-! Pullback preserves spanning families of absolute differentials when
the ground field and the structure morphism are changed together. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension
open KaehlerDifferential
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X : Variety k} {Y : Variety L} {p : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
attribute [local instance] Variety.scalars

theorem constants {φ : L ⊗[k] X.F →+* Y.F}
    (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b) (x : k) :
    τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x) := by
  have h : (1:L) ⊗ₜ[k] algebraMap k X.F x = algebraMap k L x ⊗ₜ[k] (1:X.F) := by
    simpa only [Algebra.smul_def,mul_one] using
      (TensorProduct.smul_tmul x (1:L) (1:X.F)).symm
  simpa only [hpure,map_one,one_mul,mul_one] using congrArg φ h

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra L S]

theorem derivative_span (f : R →+* S)
    (hc : ∀ x, f (algebraMap k R x) = algebraMap L S (algebraMap k L x))
    {n : ℕ} (s : Fin n → R) (hs : Submodule.span R (Set.range fun i => D k R (s i)) = ⊤)
    (t : R) : D L S (f t) ∈ Submodule.span S (Set.range fun i => D L S (f (s i))) := by
  let := f.toAlgebra
  let : Algebra k S := (algebraMap L S |>.comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (hc x).symm
  let P := Submodule.span S (Set.range fun i => D L S (f (s i)))
  let a := KaehlerDifferential.map k L R S
  have h : ⊤ ≤ (P.restrictScalars R).comap a := by
    rw [← hs,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change a (D k R (s i)) ∈ P
    rw [show a _ = _ from KaehlerDifferential.map_D k L R S (s i)]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h' : KaehlerDifferential.map k L R S (D k R t) ∈ P :=
    h (show D k R t ∈ (⊤ : Submodule R _) from trivial)
  rw [KaehlerDifferential.map_D] at h'
  exact h'

def differentialSubring (P : Submodule S (KaehlerDifferential L S)) : Subring S where
  carrier := {t | D L S t ∈ P}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change D L S (a+b) ∈ P
    rw [map_add]
    exact P.add_mem ha hb
  neg_mem' {a} ha := by
    change D L S (-a) ∈ P
    rw [map_neg]
    exact P.neg_mem ha
  mul_mem' {a b} ha hb := by
    change D L S (a*b) ∈ P
    rw [Derivation.leibniz]
    exact P.add_mem (P.smul_mem _ hb) (P.smul_mem _ ha)

theorem derivative_localization [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (P : Submodule S (KaehlerDifferential L S))
    (h : ∀ a : R, algebraMap R S a ∈ differentialSubring P) :
    P = ⊤ := by
  apply top_unique
  rw [← span_range_derivation L S,Submodule.span_le]
  rintro _ ⟨z,rfl⟩
  obtain ⟨⟨b,d⟩,he⟩ := IsLocalization.surj M z
  change z * algebraMap R S d.val = algebraMap R S b at he
  have hb : D L S (z * algebraMap R S d.val) ∈ P := he.symm ▸ (show D L S (algebraMap R S b) ∈ P from h b)
  rw [Derivation.leibniz] at hb
  have hd : D L S (algebraMap R S d.val) ∈ P := h _
  have hd' := P.sub_mem hb (P.smul_mem z hd)
  rw [add_sub_cancel_left] at hd'
  obtain ⟨u,hu⟩ := IsLocalization.map_units S d
  rw [← hu] at hd'
  change D L S z ∈ P
  simpa only [← mul_smul,Units.inv_mul,one_smul] using P.smul_mem (↑u⁻¹ : S) hd'

end

theorem stalkConstants
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    (y : Y.S) :
    letI := X.stalkScalars (p y)
    letI := Y.stalkScalars y
    ∀ x, p.stalkMap y (algebraMap k (X.S.presheaf.stalk (p y)) x) =
      algebraMap L (Y.S.presheaf.stalk y) (algebraMap k L x) := by
  let := X.stalkScalars (p y)
  let := Y.stalkScalars y
  intro x
  apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
  rw [compatible_stalk hτ]
  exact (congrArg τ (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (p y))
    (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv x)))).trans ((hc x).trans
      (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y)
        (Y.toSpec.appTop ((Scheme.ΓSpecIso (.of L)).inv (algebraMap k L x)))).symm)

theorem differentialPull
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    (y : Y.S) {n : ℕ} (s : Fin n → X.S.presheaf.stalk (p y))
    (hs : letI := X.stalkScalars (p y)
      Submodule.span (X.S.presheaf.stalk (p y)) (Set.range fun i => D k _ (s i)) = ⊤) :
    letI := Y.stalkScalars y
    Submodule.span (Y.S.presheaf.stalk y) (Set.range fun i => D L _ (p.stalkMap y (s i))) = ⊤ := by
  let := X.stalkScalars (p y)
  let := Y.stalkScalars y
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (p y))
  let V := p ⁻¹ᵁ U
  have hy : y ∈ V := hx
  have hv : V = p ⁻¹ᵁ U ⊓ Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have : IsAffineHom p := MorphismProperty.of_isPullback h.flip inferInstance
  have ha : IsAffineOpen V := hu.preimage p
  let R := Y.S.presheaf.stalk y
  let : Algebra Γ(Y.S,V) R := Y.S.presheaf.algebra_section_stalk ⟨y,hy⟩
  let M := (ha.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl
  have : IsLocalization M R := ha.isLocalization_stalk ⟨y,hy⟩
  let P := Submodule.span R (Set.range fun i => D L R (p.stalkMap y (s i)))
  have hp := isPushout_appLE_of_isPullback h (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) hv
  refine derivative_localization M P (pushout_mem hp (Y.S.presheaf.germ V y hy).hom
    (differentialSubring P) ?_ ?_)
  · intro b
    change Y.S.presheaf.germ V y hy (p.appLE U (p ⁻¹ᵁ U) le_rfl b) ∈ differentialSubring P
    erw [Scheme.Hom.appLE_eq_app,← p.germ_stalkMap_apply U y hy]
    exact derivative_span (p.stalkMap y).hom (stalkConstants hτ hc y) s hs _
  · intro b
    let e := Scheme.ΓSpecIso (.of L)
    obtain ⟨a,rfl⟩ : ∃ a, e.inv a = b := ⟨e.hom b,by simp⟩
    change Y.S.presheaf.germ V y hy
      (Y.toSpec.appLE ⊤ V (hv.le.trans inf_le_right) (e.inv a)) ∈ differentialSubring P
    rw [Scheme.Hom.appLE,CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
    change D L R (algebraMap L R a) ∈ P
    simp

end BCHM.NV.ScalarExtension
end

/-! A rational top form is transported by the map on differentials.
A parameter frame computes its order on every prime upstairs, including
primes dominating the original variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.ScalarExtension
open KaehlerDifferential
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The alternating map construction in Session3.ValEtale, with
differentials relative to the two ground fields. -/
theorem exteriorPull {F E : Type u} [Field F] [Field E] [Algebra k F] [Algebra L E]
    (τ : F →+* E) (hc : ∀ x, τ (algebraMap k F x) = algebraMap L E (algebraMap k L x))
    (n : ℕ) :
    ∃ g : (⋀[F]^n (KaehlerDifferential k F)) → (⋀[E]^n (KaehlerDifferential L E)),
      (∀ (x : F) v, g (x • v) = τ x • g v) ∧
      ∀ t : Fin n → F,
        g (exteriorPower.ιMulti F n fun i => D k F (t i)) =
          exteriorPower.ιMulti E n fun i => D L E (τ (t i)) := by
  let : Algebra F E := τ.toAlgebra
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun x => (hc x).symm
  have : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module F (⋀[E]^n (KaehlerDifferential L E)) :=
    Module.compHom (⋀[E]^n (KaehlerDifferential L E)) (algebraMap F E)
  let w' := exteriorPower.ιMulti E n (M := KaehlerDifferential L E)
  let w : KaehlerDifferential L E [⋀^Fin n]→ₗ[F] (⋀[E]^n (KaehlerDifferential L E)) :=
    { toFun := w'
      map_update_add' := w'.toMultilinearMap.map_update_add
      map_update_smul' := fun m i c x => by
        rw [← IsScalarTower.algebraMap_smul E c x]
        exact w'.map_update_smul m i (algebraMap F E c) x
      map_eq_zero_of_eq' := w'.map_eq_zero_of_eq' }
  let a := w.compLinearMap (KaehlerDifferential.map k L F E)
  refine ⟨exteriorPower.alternatingMapLinearEquiv a, fun x v => ?_, fun t => ?_⟩
  · exact map_smul _ x v
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [a, AlternatingMap.compLinearMap_apply, KaehlerDifferential.map_D]
    rfl

attribute [local instance] Variety.scalars
variable {X : Variety k} {Y : Variety L}

theorem nonzeroFrame [PerfectField k] (x : X.S) {n : ℕ} (hn : topologicalKrullDim X.S = n)
    (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i => D k _ (s i)) = ⊤) :
    exteriorPower.ιMulti X.F n
      (fun i => D k X.F (algebraMap (X.S.presheaf.stalk x) X.S.functionField (s i))) ≠ 0 := by
  let := X.stalkScalars x
  have : IsScalarTower k (X.S.presheaf.stalk x) X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  exact generator_nonzero s hs (X.topLine n hn)

theorem canonical [PerfectField k] [PerfectField L] (hx : IsNormal X.S)
    (hy : IsNormal Y.S) {p : Y.S ⟶ X.S} {τ : X.F →+* Y.F}
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    (hd : topologicalKrullDim Y.S = topologicalKrullDim X.S)
    {B : Divisor X} (hb : ∀ x, SNCAt B x) {K : Divisor X} (hk : IsCanonical K)
    {M : Divisor Y} (he : ExtendsEquation p τ K M) :
    IsCanonical M := by
  obtain ⟨n,hn,ω,hω,hk⟩ := hk
  have hn' := hd.trans hn
  obtain ⟨g,hsm,hwed⟩ := exteriorPull τ hc n
  have hframe (y : Y.S) :
      ∃ (f : X.F) (u : Fin n → Y.S.presheaf.stalk y), f ≠ 0 ∧
        LocalEquation K (p y) f⁻¹ ∧
        (letI := Y.stalkScalars y
         Submodule.span (Y.S.presheaf.stalk y) (Set.range fun i => D L _ (u i)) = ⊤) ∧
        exteriorPower.ιMulti Y.F n
          (fun i => D L Y.F (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (u i))) =
        τ f • g ω := by
    obtain ⟨_,r,t,hr,ht,_⟩ := hb (p y)
    obtain ⟨s,_,_,hs⟩ := X.parameters (p y) hn t hr ht
    let a := algebraMap (X.S.presheaf.stalk (p y)) X.S.functionField
    obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n (fun i => D k X.F (a (s i))))
    have hf0 : f ≠ 0 := fun h0 =>
      nonzeroFrame _ hn s hs (hf.symm.trans (by rw [h0,zero_smul]))
    refine ⟨f,fun i => p.stalkMap y (s i),hf0,
      canonicalParameterEquation hx _ s hs ω hω hk hf0 hf.symm,
      differentialPull h hτ hc y s hs,?_⟩
    simp only [compatible_stalk hτ]
    exact (hwed (a ∘ s)).symm.trans ((congrArg g hf.symm).trans (hsm f ω))
  have hg : g ω ≠ 0 := by
    obtain ⟨f,u,_,_,hu,hew⟩ := hframe (genericPoint Y.S)
    intro he0
    exact nonzeroFrame _ hn' u hu (hew.trans (by rw [he0,smul_zero]))
  refine ⟨n,hn',g ω,hg,fun Q => ?_⟩
  obtain ⟨f,u,hf,hK,hu,hg'⟩ := hframe Q.val
  refine ⟨-ord Q (τ f),?_,?_⟩
  · rw [he Q _ hK,map_inv₀,ord,ord,Scheme.ord_inv]
  rw [neg_neg]
  exact parameter_frame_order hy _ u hu _ hg ((map_ne_zero_iff _ τ.injective).mpr hf)
    hg' Q (specializes_refl _)

end BCHM.NV.ScalarExtension
end

/-! Regular parameters stay part of a regular system under scalar
extension. The dual differential coordinates detect independence
modulo the square of the maximal ideal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.ScalarExtension
open KaehlerDifferential IsLocalRing
variable {k L : Type u} [Field k] [Field L]
variable {X : Variety k} {Y : Variety L}
attribute [local instance] Variety.scalars

theorem independentFrame [PerfectField k] (x : X.S) {n : ℕ} (hn : topologicalKrullDim X.S = n)
    (s : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i => D k _ (s i)) = ⊤) :
    letI := X.stalkScalars x
    LinearIndependent (X.S.presheaf.stalk x) (fun i => D k (X.S.presheaf.stalk x) (s i)) := by
  let := X.stalkScalars x
  let R := X.S.presheaf.stalk x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  have h : LinearIndependent X.F (fun i =>
      D k X.F (algebraMap R X.S.functionField (s i))) := by
    by_contra hl
    exact nonzeroFrame x hn s hs ((exteriorPower.ιMulti X.F n).map_linearDependent _ hl)
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  apply IsFractionRing.injective R X.S.functionField
  rw [map_zero]
  refine h (algebraMap R X.S.functionField ∘ c) ?_ i
  have he := congrArg (KaehlerDifferential.map k k R X.S.functionField) hc
  rw [map_sum,map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  rw [map_smul,KaehlerDifferential.map_D k k R X.S.functionField (s j)]
  exact IsScalarTower.algebraMap_smul X.S.functionField (c j) _

section
variable {R : Type u} [CommRing R]

theorem independentParameters [IsLocalRing R] [Algebra L R] {n r : ℕ}
    (s : Fin n → R) (hs : Submodule.span R (Set.range fun i => D L R (s i)) = ⊤)
    (hl : LinearIndependent R (fun i => D L R (s i)))
    (t : Fin r → maximalIdeal R) (j : Fin r ↪ Fin n) (ht : ∀ i, s (j i) = t i) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (t i)) := by
  let m := maximalIdeal R
  let b := Module.Basis.mk hl hs.ge
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a ha using fun i => residue_surjective (c i)
  let z : m := ∑ i, a i • t i
  have hz : (z : R) ∈ m^2 := by
    rw [← Ideal.toCotangent_eq_zero]
    unfold z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hc
    rw [map_smul,← ha l]
    rfl
  let u := b.coord (j i)
  have hprod : u (D L R z.val) ∈ m := by
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [Derivation.leibniz,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact m.add_mem (m.mul_mem_right _ ha) (m.mul_mem_right _ hb)
    · rw [map_add,map_add]
      exact m.add_mem hx hy
  have hsum : u (D L R z.val) =
      ∑ l, (a l * u (D L R (t l).val) + (t l).val * u (D L R (a l))) := by
    change u (D L R (m.subtype z)) = _
    simp only [z,map_sum,map_smul,Submodule.subtype_apply,smul_eq_mul,Derivation.leibniz,map_add]
  have hu (l : Fin r) : u (D L R (t l).val) = if l = i then 1 else 0 := by
    rw [← ht l]
    rw [show D L R (s (j l)) = b (j l) from (Module.Basis.mk_apply hl hs.ge _).symm]
    change b.repr (b (j l)) (j i) = _
    rw [b.repr_self_apply]
    simp
  rw [hsum,Finset.sum_add_distrib] at hprod
  simp only [hu,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hprod
  have ht' : ∑ l, (t l).val * u (D L R (a l)) ∈ m :=
    m.sum_mem fun l _ => m.mul_mem_right _ (t l).property
  rw [← ha i,residue_eq_zero_iff]
  simpa only [add_sub_cancel_right] using m.sub_mem hprod ht'

theorem extendParameters [IsRegularLocalRing R] {r : ℕ} (t : Fin r → maximalIdeal R)
    (ht : LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (t i))) :
    ∃ (n : ℕ) (s : Fin n → R) (j : Fin r ↪ Fin n),
      ringKrullDim R = n ∧ Ideal.span (Set.range s) = maximalIdeal R ∧
      ∀ i, s (j i) = (t i).val := by
  let m := maximalIdeal R
  let u := fun i => m.toCotangent (t i)
  let Z := ht.linearIndepOn_id.extend (Set.subset_univ (Set.range u))
  let b : Module.Basis Z (ResidueField R) (CotangentSpace R) :=
    Module.Basis.extend ht.linearIndepOn_id
  have : Finite Z := Module.Finite.finite_basis b
  let := Fintype.ofFinite Z
  let e := Fintype.equivFin Z
  let j : Fin r ↪ Z := ⟨fun i => ⟨u i,ht.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩,
    fun _ _ h => ht.injective (congrArg Subtype.val h)⟩
  have h (z : Z) : ∃ a : m, m.toCotangent a = b z ∧ ∀ i, z = j i → a = t i := by
    by_cases hz : z ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hz
      exact ⟨t i,(Module.Basis.extend_apply_self ht.linearIndepOn_id (j i)).symm,
        fun l hl => congrArg t (j.injective hl)⟩
    obtain ⟨a,ha⟩ := m.toCotangent_surjective (b z)
    exact ⟨a,ha,fun i hi => (hz ⟨i,hi.symm⟩).elim⟩
  choose a ha hj using h
  have hsp : Submodule.span R (Set.range a) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff,← Set.range_comp]
    exact (congrArg (fun f => Submodule.span (ResidueField R) (Set.range f))
      (show m.toCotangent ∘ a = b from funext ha)).trans b.span_eq
  refine ⟨Fintype.card Z,m.subtype ∘ a ∘ e.symm,j.trans e.toEmbedding,?_,?_,?_⟩
  · rw [← Module.finrank_eq_card_basis b]
    exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).symm
  · change Submodule.span R (Set.range (m.subtype ∘ a ∘ e.symm)) = maximalIdeal R
    rw [Set.range_comp m.subtype,e.symm.surjective.range_comp,← Submodule.map_span,hsp,
      Submodule.map_top,Submodule.range_subtype]
  · intro i
    simp only [Function.comp_apply,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply,hj _ i rfl,Submodule.subtype_apply]

theorem parameterPrime [IsRegularLocalRing R] {n : ℕ} (s : Fin n → R)
    (hn : ringKrullDim R = n) (hs : Ideal.span (Set.range s) = maximalIdeal R)
    (i : Fin n) : _root_.Prime (s i) := by
  let xs := List.ofFn s
  have hgen : Ideal.ofList xs = maximalIdeal R := by
    unfold Ideal.ofList
    rw [← hs]
    congr 1
    ext z
    simp [xs,List.mem_ofFn]
  have hlen : xs.length = (maximalIdeal R).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hn.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
    (List.mem_ofFn.mpr ⟨i,rfl⟩)

end

variable [Algebra k L] [PerfectField k] [PerfectField L] {p : Y.S ⟶ X.S} {τ : X.F →+* Y.F}

theorem parameters (hy : Regular Y)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (hn' : topologicalKrullDim Y.S = n)
    (y : Y.S) {r : ℕ} (t : Fin r → X.S.presheaf.stalk (p y))
    (hr : ringKrullDim (X.S.presheaf.stalk (p y)) = r)
    (ht : Ideal.span (Set.range t) = maximalIdeal _) :
    ∃ (m : ℕ) (s : Fin m → Y.S.presheaf.stalk y) (j : Fin r ↪ Fin m),
      ringKrullDim (Y.S.presheaf.stalk y) = m ∧ Ideal.span (Set.range s) = maximalIdeal _ ∧
      ∀ i, s (j i) = p.stalkMap y (t i) := by
  obtain ⟨u,j,hj,hu⟩ := X.parameters (p y) hn t hr ht
  let := Y.stalkScalars y
  have := hy y
  have hm (i) : p.stalkMap y (t i) ∈ maximalIdeal (Y.S.presheaf.stalk y) := by
    have hi : t i ∈ maximalIdeal (X.S.presheaf.stalk (p y)) := by
      rw [← ht]
      exact Ideal.subset_span (Set.mem_range_self i)
    rw [mem_maximalIdeal,mem_nonunits_iff] at hi ⊢
    exact hi ∘ (isUnit_map_iff (p.stalkMap y).hom _).mp
  let v := fun i => p.stalkMap y (u i)
  have hv := differentialPull h hτ hc y u hu
  exact extendParameters (fun i => ⟨_,hm i⟩)
    (independentParameters v hv (independentFrame y hn' v hv) _ j
      fun i => congrArg (p.stalkMap y) (hj i))

theorem unramified (hx : IsNormal X.S) (hy : Regular Y)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : ∀ x, τ (algebraMap k X.F x) = algebraMap L Y.F (algebraMap k L x))
    {n : ℕ} (hn : topologicalKrullDim X.S = n) (hn' : topologicalKrullDim Y.S = n) :
    UnramifiedPrime p := by
  intro Q hq t ht
  have := primeStalkDVR hx ⟨_,hq⟩
  let u : Fin 1 → X.S.presheaf.stalk (p Q.val) := fun _ => t
  have hu : Ideal.span (Set.range u) = maximalIdeal _ := by
    rw [show Set.range u = {t} by simp [u]]
    exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht).symm
  have hr : ringKrullDim (X.S.presheaf.stalk (p Q.val)) = ((1:ℕ) : WithBot ℕ∞) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (X.S.presheaf.stalk (p Q.val))
  obtain ⟨m,s,j,hm,hs,hj⟩ := parameters hy h hτ hc hn hn' Q.val u hr hu
  have := hy Q.val
  exact hj 0 ▸ (parameterPrime s hm hs (j 0)).irreducible

end BCHM.NV.ScalarExtension
end
