module

public import BCHM.Session3.ValGeometry
public import BCHM.Session3.Exterior
public import BCHM.Session3.ValOperators
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

/-! Prime orders and section equations after étale pullback. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {J : Prime X} {U : PrimeChart J}

lemma InducedField.etale_prime {φ : Y.S ⟶ X.S} {a : X.F →+* Y.F}
    (h : InducedField φ a) [Etale φ] (hx : IsNormal X.S) (y : Y.S) (hy : φ y = J.val) :
    Order.coheight y = 1 ∧ ∀ f : X.F, Y.S.ord (a f) y = ord J f := by
  let R := X.S.presheaf.stalk (φ y)
  let S := Y.S.presheaf.stalk y
  let r := (φ.stalkMap y).hom
  let : Algebra R S := r.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (φ.stalkMap y).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap φ y
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap φ y
  have : IsDiscreteValuationRing R := by unfold R;rw [hy];exact primeStalkDVR hx J
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax : maximalIdeal S = Ideal.span {r t} := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S),
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht,Ideal.map_span,
      Set.image_singleton]; rfl
  have ht' : r t ≠ 0 := by
    intro he
    have he' := h.stalk y t
    rw [show φ.stalkMap y t = 0 from he, map_zero] at he'
    exact (map_ne_zero a).mpr (Scheme.algebraMap_functionField_ne_zero ht.ne_zero) he'.symm
  have hn : ¬ IsField S := by
    rw [isField_iff_maximalIdeal_eq,hmax,Ideal.span_singleton_eq_bot]
    exact ht'
  have hp : (maximalIdeal S).IsPrincipal := by rw [hmax]; infer_instance
  have : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hn).out 5 1).mp hp
  have ht'' := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax
  refine ⟨Scheme.coheight_eq_one_of_isDiscreteValuationRing,fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf,ord]
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht hf
  have hu' : f = germ X (φ y) u.val * germ X (φ y) t ^ m := by
    simpa only [Units.smul_def,Algebra.smul_def] using hu
  have hu₀ := Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero
  have ht₀ := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  rw [ord,← hy,hu',map_mul,map_zpow₀,← h.stalk,← h.stalk]
  have hu₁ := (u.isUnit.map r)
  rw [Scheme.ord_mul hu₀ (zpow_ne_zero _ ht₀),
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hu₁.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht')),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,
    Scheme.ord_algebraMap_eq_zero_of_isUnit hu₁,
    Scheme.ord_zpow_algebraMap_irreducible ht, Scheme.ord_zpow_algebraMap_irreducible ht'']

namespace Tube

lemma section_lift (A : Tube U) (x : U.S.S) (u : U.S.S.presheaf.stalk x) :
    ∃ z : A.M.S.presheaf.stalk (A.j x),
      germ A.M _ z = A.b (germ U.S _ u) ∧ A.j.stalkMap x z = u := by
  have h : AtPoint U.S (A.π (A.j x)) (germ U.S _ u) := by
    rw [← Scheme.Hom.comp_apply,A.sectionMap]
    exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := h
  let z := A.π.stalkMap _ r
  have hz : germ A.M _ z = A.b (germ U.S _ u) := (A.fb.stalk _ _).trans (congrArg _ hr)
  refine ⟨z,hz,IsFractionRing.injective _ U.S.S.functionField ?_⟩
  have hh := Session1.restrict_germ A.j x z
  rw [hz] at hh
  exact Session1.restrict_unique hh (A.restrict_b _)

lemma section_prime (A : Tube U) (hx : Regular X) :
    ∃ P : Prime A.M, P.val = A.j (genericPoint U.S.S) ∧
      ∀ f : X.F, ord P (A.a f) = ord J f := by
  have := A.etale
  obtain ⟨hp,ho⟩ := A.fa.etale_prime hx.normal (A.j (genericPoint U.S.S))
    (by rw [← Scheme.Hom.comp_apply,A.lifts,U.generic_image] : _ = J.val)
  exact ⟨⟨_,hp⟩,rfl,ho⟩

lemma dimension (A : Tube U) (hx : Regular X) :
    topologicalKrullDim A.M.S = topologicalKrullDim U.S.S + 1 := by
  obtain ⟨P,hP,_⟩ := A.section_prime hx
  exact Expansion.dimension_image A.j
    (by rw [← A.overK,← Category.assoc,A.lifts,U.overK])
    (fun r => let ⟨t,_,ht⟩ := A.section_lift _ r; ⟨t,ht⟩) (hP ▸ P.property)

lemma section_equation (A : Tube U) (hx : Regular X) (x : U.S.S) :
    ∃ t : A.M.S.presheaf.stalk (A.j x), germ A.M _ t = A.a U.t ∧
      t ∈ maximalIdeal _ ∧ RingHom.ker (A.j.stalkMap x).hom = Ideal.span {t} := by
  obtain ⟨P,hP,ho⟩ := A.section_prime hx
  have hmem : A.φ (A.j x) ∈ U.V := by
    rw [← Scheme.Hom.comp_apply,A.lifts]
    exact ((Set.ext_iff.mp U.image _).mp ⟨x,rfl⟩).2
  obtain ⟨s,hs⟩ := Session1.germ_of_order_nonneg hx.normal hmem U.t (by
    intro Q hQ
    have hz := U.cuts.2 Q hQ
    have : (0:ℝ) ≤ J.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> norm_num
    exact_mod_cast (this.trans_eq hz))
  let t := A.φ.stalkMap (A.j x) s
  have ht : germ A.M _ t = A.a U.t := (A.fa.stalk _ s).trans (congrArg _ hs)
  have ht' : LocalEquation P.divisor (A.j x) (germ A.M _ t) := by
    rw [ht]
    refine ⟨A.φ ⁻¹ᵁ U.V,hmem,(map_ne_zero _).mpr U.cuts.1,fun E hE => ?_⟩
    have := A.etale
    by_cases he : A.φ E.val ∈ J.locus
    · have heq : E = P := Subtype.ext ((A.eq_section E he).trans hP.symm)
      rw [heq,ho,U.ord_parameter]
      simp [Prime.divisor]
    have hne : P ≠ E := by
      rintro rfl
      apply he
      rw [hP,← Scheme.Hom.comp_apply,A.lifts,U.generic_image]
      exact subset_closure rfl
    let V : X.S.Opens := U.V ⊓ ⟨J.locusᶜ,isClosed_closure.isOpen_compl⟩
    obtain ⟨u,hu,hu'⟩ := Session1.germ_unit_of_order_zero hx.normal
      (show A.φ E.val ∈ V from ⟨hE,he⟩) U.t U.cuts.1 (by
        intro Q hQ
        have hJ : J ≠ Q := by rintro rfl;exact hQ.2 (subset_closure rfl)
        simpa [Prime.divisor,hJ] using (U.cuts.2 Q hQ.1).symm)
    have hh := A.fa.stalk E.val u
    rw [hu'] at hh
    have := primeStalkDVR A.regular.normal E
    rw [← hh,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (A.φ.stalkMap E.val).hom)]
    simp [Prime.divisor,hne]
  have hk := prime_stalk_kernel A.j A.regular hP.symm x t ht'
  refine ⟨t,ht,?_,hk⟩
  have hz : A.j.stalkMap x t = 0 := by
    change t ∈ RingHom.ker (A.j.stalkMap x).hom
    rw [hk]
    exact Ideal.subset_span rfl
  exact fun hu => (hu.map (A.j.stalkMap _).hom).ne_zero hz

end Tube
end BCHM.Graphs
end
end

/-! Pull a regular modification back along an étale chart. The preimage
of its isomorphism locus stays dense by openness of the étale map. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W Y Z : Variety k}

private lemma pullback_iso {M : Scheme.{u}} {a : W.S ⟶ X.S}
    {b : M ⟶ Y.S} {φ : Y.S ⟶ X.S} {ψ : M ⟶ W.S}
    (h : IsPullback b ψ φ a) (V : X.S.Opens) (hi : IsIso (a ∣_ V)) :
    IsIso (b ∣_ (φ ⁻¹ᵁ V)) := by
  have hs : IsPullback (b ∣_ (φ ⁻¹ᵁ V))
      ((M.isoOfEq (U := b ⁻¹ᵁ (φ ⁻¹ᵁ V)) (V := ψ ⁻¹ᵁ (a ⁻¹ᵁ V)) (by
        congrm $(h.toCommSq.w) ⁻¹ᵁ V)).hom ≫ ψ ∣_ (a ⁻¹ᵁ V))
      (φ ∣_ V) (a ∣_ V) := by
    rw [← (isPullback_morphismRestrict a V).paste_vert_iff]
    · simp only [Category.assoc,morphismRestrict_ι,Scheme.isoOfEq_hom_ι_assoc]
      exact (isPullback_morphismRestrict b (φ ⁻¹ᵁ V)).paste_vert h
    · rw [← cancel_mono V.ι]
      simp [morphismRestrict_ι_assoc,h.toCommSq.w]
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hs.flip hi

lemma etale_model [PerfectField k] (a : Modification W X) (hw : Regular W)
    (φ : Y.S ⟶ X.S) [Etale φ] (hφ : φ ≫ X.toSpec = Y.toSpec) (P : Prime W)
    (y : Y.S) (hy : a.f P.val = φ y) :
    ∃ (Z : Variety k) (b : Modification Z Y) (ψ : Z.S ⟶ W.S) (_ : Etale ψ)
      (E : Prime Z), Regular Z ∧ ψ ≫ W.toSpec = Z.toSpec ∧ ψ ≫ a.f = b.f ≫ φ ∧
        ψ E.val = P.val ∧ b.f E.val = y := by
  let M := pullback a.f φ
  let ψ : M ⟶ W.S := pullback.fst a.f φ
  let b : M ⟶ Y.S := pullback.snd a.f φ
  have hs : IsPullback b ψ φ a.f := (IsPullback.of_hasPullback a.f φ).flip
  have he : ψ ≫ a.f = b ≫ φ := hs.w.symm
  have hp : IsProjectiveMorphism b := IsProjectiveMorphism.baseChange a.projective.1 φ
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := hw.smooth
  have hcomp : ψ ≫ W.toSpec = b ≫ Y.toSpec := by
    rw [← a.projective.2,← Category.assoc,he,Category.assoc,hφ]
  have : Smooth (b ≫ Y.toSpec) := hcomp ▸ (inferInstance : Smooth (ψ ≫ W.toSpec))
  have hreg := isRegularLocalRing_stalk_of_smooth_over_field (b ≫ Y.toSpec)
  have : AlgebraicGeometry.IsReduced M := by
    have : ∀ x : M, _root_.IsReduced (M.presheaf.stalk x) := fun x => by
      have := hreg x
      have := IsRegularLocalRing.isDomain (M.presheaf.stalk x)
      exact inferInstanceAs (_root_.IsReduced (M.presheaf.stalk x))
    exact isReduced_of_isReduced_stalk _
  obtain ⟨V,hV,hiso⟩ := Resolution.iso_generic a
  let U := φ ⁻¹ᵁ V
  have hi : IsIso (b ∣_ U) := pullback_iso hs V hiso
  have hv : genericPoint Y.S ∈ U := by
    obtain ⟨f,hf⟩ := LocalChart.induced_etale (Y := Y) (X := X) φ
    change φ (genericPoint Y.S) ∈ V
    rwa [hf.generic]
  have : Nonempty U := ⟨⟨_,hv⟩⟩
  have hd : Dense (↑(b ⁻¹ᵁ U) : Set M) := by
    have hd' : Dense (↑(a.f ⁻¹ᵁ V) : Set W.S) := by
      apply IsOpen.dense (a.f ⁻¹ᵁ V).isOpen
      exact ⟨genericPoint W.S,by
        change a.f (genericPoint W.S) ∈ V
        rw [show a.f (genericPoint W.S) = genericPoint X.S from
          (show InducedField a.f a.pull.toRingHom from a.generic).generic]
        exact hV⟩
    have h' := hd'.preimage ψ.isOpenMap
    change Dense ((ψ ≫ a.f) ⁻¹' (V : Set X.S)) at h'
    rw [he] at h'
    exact h'
  have : IrreducibleSpace M := by
    have hirr : IrreducibleSpace (b ⁻¹ᵁ U).toScheme := (b ∣_ U).homeomorph.irreducibleSpace_iff.mpr inferInstance
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set M)
    rw [← hd.closure_eq,isIrreducible_iff_closure]
    exact isIrreducible_iff_irreducibleSpace.mpr hirr
  have := isIntegral_of_irreducibleSpace_of_isReduced M
  let Z : Variety k := ⟨M,b ≫ Y.toSpec,Resolution.quasiProjective_comp (X := Y) b hp⟩
  have hb : IsBirational b := by
    apply isBirational_of_isIso_morphismRestrict b U hi
    · intro x hx
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst x
      obtain ⟨z,hz⟩ := hd.nonempty
      exact (genericPoint_specializes z).mem_open (b ⁻¹ᵁ U).isOpen hz
    · intro x hx
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      exact hx.symm ▸ hv
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := Z) (X := Y) b ⟨hp,rfl⟩ hb
  obtain ⟨e,h₁,h₂⟩ := Scheme.Pullback.exists_preimage_pullback P.val y hy
  obtain ⟨f,hf⟩ := LocalChart.induced_etale (Y := Z) (X := W) ψ
  have hc' : Order.coheight e = 1 := (hf.etale_prime hw.normal e (J := P) h₁).1
  exact ⟨Z,c,ψ,inferInstance,⟨e,hc'⟩,hreg,hcomp,by rw [hc]; exact he,h₁,by rw [hc]; exact h₂⟩

end BCHM.Graphs
end
end

/-! Under an étale morphism the pullback of a local differential
coordinate system is again a local differential coordinate system. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] {X W Y Z : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

section
variable {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- The construction of exterior_transport also works for field inclusions. -/
private theorem map_exterior (e : K →ₐ[k] L) (n : ℕ) :
    ∃ g : (⋀[K]^n (KaehlerDifferential k K)) → (⋀[L]^n (KaehlerDifferential k L)),
      (∀ (x : K) v, g (x • v) = e x • g v) ∧
      (∀ t : Fin n → K,
        g (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (t i)) =
          exteriorPower.ιMulti L n fun i => KaehlerDifferential.D k L (e (t i))) := by
  let : Algebra K L := e.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let : Module K (⋀[L]^n (KaehlerDifferential k L)) := Module.compHom (⋀[L]^n (KaehlerDifferential k L)) (algebraMap K L)
  let w' := exteriorPower.ιMulti L n (M := KaehlerDifferential k L)
  let w : KaehlerDifferential k L [⋀^Fin n]→ₗ[K] (⋀[L]^n (KaehlerDifferential k L)) :=
    { toFun := w'
      map_update_add' := w'.toMultilinearMap.map_update_add
      map_update_smul' := fun m i c x => by
        rw [← IsScalarTower.algebraMap_smul L c x]
        exact w'.map_update_smul m i (algebraMap K L c) x
      map_eq_zero_of_eq' := w'.map_eq_zero_of_eq' }
  let a := w.compLinearMap (KaehlerDifferential.map k k K L)
  refine ⟨exteriorPower.alternatingMapLinearEquiv a, fun x v => ?_, fun t => ?_⟩
  · exact map_smul _ x v
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [a, AlternatingMap.compLinearMap_apply, KaehlerDifferential.map_D]
    rfl

end

lemma InducedField.push_wedge {φ : Y.S ⟶ X.S} {a : X.F →+* Y.F}
    (h : InducedField φ a) (hφ : φ ≫ X.toSpec = Y.toSpec)
    (v u : Fin n → X.F) (c : X.F) (he : wedge X v = c • wedge X u) :
    wedge Y (a ∘ v) = a c • wedge Y (a ∘ u) := by
  let e : X.F →ₐ[k] Y.F := {
    toRingHom := a
    commutes' := by
      intro t
      suffices ∀ _ : Y.S, a (algebraMap k X.F t) = algebraMap k Y.F t from this (genericPoint Y.S)
      intro y
      let := X.stalkScalars (φ y)
      let := Y.stalkScalars y
      have h' := h.stalk y (algebraMap k (X.S.presheaf.stalk (φ y)) t)
      rw [Expansion.stalk_base φ hφ y t] at h'
      unfold germ at h'
      have h₁ : algebraMap (X.S.presheaf.stalk (φ y)) X.S.functionField
          (algebraMap k (X.S.presheaf.stalk (φ y)) t) = algebraMap k X.F t :=
        X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
      have h₂ : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
          (algebraMap k (Y.S.presheaf.stalk y) t) = algebraMap k Y.F t :=
        Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
      exact (congrArg a h₁.symm).trans (h'.symm.trans h₂) }
  obtain ⟨g,hs,hg⟩ := map_exterior e n
  exact (hg v).symm.trans ((congrArg g he).trans
    ((hs c _).trans (congrArg (e c • ·) (hg u))))

lemma InducedField.comp {φ : Y.S ⟶ X.S} {a : X.F →+* Y.F}
    {ψ : W.S ⟶ Y.S} {b : Y.F →+* W.F} (h : InducedField φ a) (h' : InducedField ψ b) :
    InducedField (ψ ≫ φ) (b.comp a) := by
  unfold InducedField at *
  rw [← Category.assoc,h',Category.assoc,h,← Category.assoc,← Spec.map_comp]
  rfl

lemma InducedField.unique {φ : Y.S ⟶ X.S} {a b : X.F →+* Y.F}
    (h : InducedField φ a) (h' : InducedField φ b) : a = b := by
  have he := h.symm.trans h'
  rw [cancel_mono] at he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

lemma InducedField.square {φ : Y.S ⟶ X.S} {f : X.F →+* Y.F}
    {ψ : Z.S ⟶ W.S} {g : W.F →+* Z.F}
    (hf : InducedField φ f) (hg : InducedField ψ g)
    (a : Modification W X) (b : Modification Z Y) (he : ψ ≫ a.f = b.f ≫ φ) (u : X.F) :
    g (a.pull u) = b.pull (f u) := by
  have h := (show InducedField a.f a.pull.toRingHom from a.generic).comp hg
  rw [he] at h
  exact DFunLike.congr_fun (h.unique (hf.comp (show InducedField b.f b.pull.toRingHom from b.generic))) u

def EtaleCoordinates (X : Variety k) (x : X.S) (t : Fin n → X.F) : Prop :=
  letI := X.stalkScalars x
  ∃ s : Fin n → X.S.presheaf.stalk x,
    t = germ X x ∘ s ∧
    Submodule.span (X.S.presheaf.stalk x)
      (Set.range fun i => D k (X.S.presheaf.stalk x) (s i)) = ⊤

lemma EtaleCoordinates.exists_at [PerfectField k] (hx : Regular X) (x : X.S)
    (hd : topologicalKrullDim X.S = n) : ∃ t : Fin n → X.F, EtaleCoordinates X x t := by
  obtain ⟨_,_,u,h₁,h₂,_⟩ := hx.snc_zero x
  obtain ⟨s,_,_,hs⟩ := X.parameters x hd u h₁ h₂
  exact ⟨_,s,rfl,hs⟩

lemma EtaleCoordinates.ne [PerfectField k] {x : X.S} {t : Fin n → X.F}
    (h : EtaleCoordinates X x t) (hd : topologicalKrullDim X.S = n) :
    wedge X t ≠ 0 := by
  let := X.stalkScalars x
  have : IsScalarTower k (X.S.presheaf.stalk x) X.F :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,rfl,hs⟩ := h
  exact generator_nonzero s hs (X.topLine n hd)

private lemma etale_span {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
    [Algebra.FormallyUnramified R S] :
    Submodule.span S (Set.range fun r => D k S (algebraMap R S r)) = ⊤ := by
  have hs : Function.Surjective (mapBaseChange k R S) := by
    rw [← LinearMap.range_eq_top,range_mapBaseChange,← top_le_iff]
    exact fun y _ => Subsingleton.elim _ _
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨u,rfl⟩ := hs z
  induction u with
  | add _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | tmul b y =>
    rw [mapBaseChange_tmul]
    apply Submodule.smul_mem
    have hy : y ∈ Submodule.span R (Set.range (D k R)) := by rw [span_range_derivation];trivial
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a,rfl⟩ := h
      rw [map_D]
      exact Submodule.subset_span ⟨a,rfl⟩
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h h' => rw [map_add];exact Submodule.add_mem _ h h'
    | smul _ _ _ h =>
      rw [map_smul,← IsScalarTower.algebraMap_smul S]
      exact Submodule.smul_mem _ _ h

lemma EtaleCoordinates.etale {φ : Y.S ⟶ X.S} {a : X.F →+* Y.F}
    {x : X.S} {t : Fin n → X.F} (h : EtaleCoordinates X x t)
    (hf : InducedField φ a) [Etale φ] (hφ : φ ≫ X.toSpec = Y.toSpec) (y : Y.S) (hy : φ y = x) :
    EtaleCoordinates Y y (a ∘ t) := by
  subst x
  let R := X.S.presheaf.stalk (φ y)
  let S := Y.S.presheaf.stalk y
  let := X.stalkScalars (φ y)
  let := Y.stalkScalars y
  let : Algebra R S := (φ.stalkMap y).hom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun c =>
    (Expansion.stalk_base φ hφ y c).symm
  have : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap φ y
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨(φ.stalkMap y) ∘ u,funext fun i => (hf.stalk _ _).symm,
    Expansion.derivative_span u hu (etale_span (S := S))⟩

end BCHM.Graphs
end
end

/-! The relative canonical coefficient is the order of a ratio of local
differential generators. This order is unchanged by the étale pullback. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
  {X W Y Z : Variety k}
attribute [local instance] Variety.scalars

lemma EtaleCoordinates.image_nonzero {x : X.S} {t : Fin n → X.F}
    (h : EtaleCoordinates X x t) (hd : topologicalKrullDim X.S = n)
    (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S) :
    topologicalKrullDim W.S = n ∧ wedge W (a.pull ∘ t) ≠ 0 := by
  obtain ⟨hn,ν,hν,hform,_⟩ := a.liftFrame hx hw hd (wedge X t) (h.ne hd)
  have he : wedge W (a.pull ∘ t) = a.pull 1 • ν := hform t 1 (one_smul _ _).symm
  rw [map_one,one_smul] at he
  exact ⟨hn,he.trans_ne hν⟩

lemma EtaleCoordinates.relative (hp : p.Prime) (hx : Regular X) (hw : Regular W)
    (a : Modification W X) (P : Prime W) (hd : topologicalKrullDim X.S = n)
    (t : Fin n → X.F) (ht : EtaleCoordinates X (a.f P.val) t)
    (u : Fin n → W.F) (hu : EtaleCoordinates W P.val u) (c : W.F)
    (h : wedge W (a.pull ∘ t) = c • wedge W u) {r : ℝ} (hr : 0 < r) :
    Discrepancy X (fun f => r * (ord P (a.pull f) : ℝ)) (r*(1+(ord P c:ℝ))) := by
  let ω := wedge X t
  have hω : ω ≠ 0 := ht.ne hd
  obtain ⟨K,hK⟩ := canonicalFromFrame hx.normal hd ω hω
  obtain ⟨hd',ν,hν,hform,hcomp⟩ := a.liftFrame hx.normal hw.normal hd ω hω
  obtain ⟨L,hL⟩ := canonicalFromFrame hw.normal hd' ν hν
  have hcan : IsCanonical L := ⟨n,hd',ν,hν,hL⟩
  have hsub : SubPair K 0 := ⟨hx.normal,⟨n,hd,ω,hω,hK⟩,hx.realCartier _⟩
  have hpush : PushesTo a L K := by
    intro Q E he
    obtain ⟨m,hm,hs⟩ := hL E
    obtain ⟨j,hj,hq⟩ := hK Q
    rw [hcomp E Q he] at hs
    rw [hm,hj,neg_inj.mp (hs.unique hq)]
  have hK0 : LocalEquation K (a.f P.val) 1 := by
    obtain ⟨s,hs,hs'⟩ := ht
    have hf : wedge X (germ X _ ∘ s) = (1:X.F) • ω := by rw [← hs,one_smul]
    simpa only [inv_one] using canonicalParameterEquation hx.normal _ _ hs' ω hω hK one_ne_zero hf
  have hpb : PullbackCoeff a (K+0) P 0 := by
    obtain ⟨V,hV,hg,he⟩ := hK0
    refine ⟨V,1,fun _ => 1,fun _ => 1,hV,fun _ => hg,?_,?_⟩
    · intro Q hQ
      simpa using he Q hQ
    · simp [ord]
  have he : wedge W (a.pull ∘ t) = a.pull 1 • ν := hform t 1 (one_smul _ _).symm
  rw [map_one,one_smul,h] at he
  have hc : c ≠ 0 := fun h' => hν (he.symm.trans (by rw [h',zero_smul]))
  have hL' : L P = (ord P c : ℝ) := by
    obtain ⟨s,hs,hs'⟩ := hu
    have hf : wedge W (germ W _ ∘ s) = c⁻¹ • ν := by rw [← hs,← he,inv_smul_smul₀ hc]
    obtain ⟨V,hV,_,h'⟩ := canonicalParameterEquation hw.normal _ _ hs' ν hν hL (inv_ne_zero hc) hf
    simpa only [inv_inv] using h' P hV
  have hdisc := pair_discrepancy_prime hp a hw.normal K 0 hsub L hcan hpush P 0 hpb
  rw [sub_zero,hL'] at hdisc
  exact ⟨K,hdisc.rescale hr⟩

lemma etale_discrepancy (hp : p.Prime) (hx : Regular X) (hy : Regular Y)
    (a : Modification W X) (hw : Regular W) (P : Prime W)
    (b : Modification Z Y) (hz : Regular Z) (E : Prime Z)
    (φ : Y.S ⟶ X.S) [Etale φ] (hφ : φ ≫ X.toSpec = Y.toSpec)
    (ψ : Z.S ⟶ W.S) [Etale ψ] (hψ : ψ ≫ W.toSpec = Z.toSpec)
    (he : ψ ≫ a.f = b.f ≫ φ) (hE : ψ E.val = P.val)
    (hn : topologicalKrullDim X.S = topologicalKrullDim Y.S)
    {f : X.F →+* Y.F} (hf : InducedField φ f) {r d : ℝ} (hr : 0 < r)
    (hd : Discrepancy X (fun x => r * (ord P (a.pull x) : ℝ)) d) :
    Discrepancy Y (fun y => r * (ord E (b.pull y) : ℝ)) d ∧
    ∀ x, ord E (b.pull (f x)) = ord P (a.pull x) := by
  obtain ⟨g,hg⟩ := LocalChart.induced_etale (Y := Z) (X := W) ψ
  have h₀ (u : W.F) : ord E (g u) = ord P u := (hg.etale_prime hw.normal E.val hE).2 u
  refine ⟨?_,fun x => by rw [← hf.square hg a b he,h₀]⟩
  obtain ⟨_,hX⟩ := X.differentialDimension
  obtain ⟨t,ht⟩ := EtaleCoordinates.exists_at hx (a.f P.val) hX
  obtain ⟨hW,hv⟩ := ht.image_nonzero hX a hx.normal hw.normal
  obtain ⟨u,hu⟩ := EtaleCoordinates.exists_at hw P.val hW
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (W.topLine _ hW) (hu.ne hW)
    (wedge W (a.pull ∘ t))
  obtain ⟨K,hK⟩ := EtaleCoordinates.relative hp hx hw a P hX t ht u hu c hc.symm hr
  have hd' := (hd.pair_zero hK.1).2.2.unique hK.2.2
  have ht' := ht.etale hf hφ (b.f E.val)
    (by rw [← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply,hE])
  have hu' := hu.etale hg hψ E.val hE
  have hq := hg.push_wedge hψ (a.pull ∘ t) u c hc.symm
  rw [show g ∘ (a.pull ∘ t) = b.pull ∘ (f ∘ t) from funext fun i => hf.square hg a b he (t i)] at hq
  have hh := EtaleCoordinates.relative hp hy hz b E (hn.symm.trans hX) _ ht' _ hu' _ hq hr
  rwa [h₀,← hd'] at hh

lemma lift_regular (hp : p.Prime) (hx : Regular X) (hy : Regular Y)
    (φ : Y.S ⟶ X.S) [Etale φ] (hφ : φ ≫ X.toSpec = Y.toSpec)
    (hn : topologicalKrullDim X.S = topologicalKrullDim Y.S)
    {f : X.F →+* Y.F} (hf : InducedField φ f) (y : Y.S)
    (v : X.F → ℝ) (d : ℝ) (hv : Divisorial X v)
    (hc : Center X v (φ y)) (hd : Discrepancy X v d) :
    ∃ w, Divisorial Y w ∧ Center Y w y ∧ w ∘ f = v ∧ Discrepancy Y w d := by
  obtain ⟨T,hT,c,Q,r,hr,hr'⟩ := hv
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W,z,_,hW,_⟩ := initialResolution hfrob hT
  have hw : Regular W := hW
  obtain ⟨P,hP,_⟩ := z.primeOver hT Q
  let a := Resolution.compose c z
  have heq : v = fun t => r * (ord P (a.pull t) : ℝ) := by
    funext t
    exact (hr' t).trans (congrArg (fun l : ℤ => r * (l:ℝ))
      (z.ord_pull hT hw.normal P Q hP (c.pull t)).symm)
  have hy' : a.f P.val = φ y := hd.choose_spec.2.1.1.center_unique
    (center_modified_prime a hw.normal P hr (congrFun heq)) hc
  obtain ⟨Z,b,ψ,hψ,E,hz,hψ',hs,hE,hE'⟩ := etale_model a hw φ hφ P y hy'
  obtain ⟨hdisc,he⟩ := etale_discrepancy hp hx hy a hw P b hz E φ hφ ψ hψ' hs hE hn hf hr
    (heq ▸ hd)
  exact ⟨_,⟨Z,hz.normal,b,E,r,hr,fun _ => rfl⟩,
    hE' ▸ center_modified_prime b hz.normal E hr (fun _ => rfl),
    (funext fun x => congrArg (fun l : ℤ => r * (l:ℝ)) (he x)).trans heq.symm,hdisc⟩

end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {X : Variety k} {J : Prime X}
  {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports val:res-A
-- @proof val:liftEtale | 7260 | research
/-- A divisorial valuation centred on the prime lifts at the prescribed
section without changing its scale or discrepancy. -/
theorem liftTube (hp : p.Prime) (hx : Regular X) (U : PrimeChart J) (A : Tube U)
    (x : U.S.S) (v : X.F → ℝ) (d : ℝ) (hv : Divisorial X v)
    (hc : Center X v (U.i x)) (hd : Discrepancy X v d) :
    ∃ w, Divisorial A.M w ∧ Center A.M w (A.j x) ∧
      w ∘ A.a = v ∧ Discrepancy A.M w d := by
  have := A.etale
  have hn := (Expansion.dimension_prime U).trans (A.dimension hx).symm
  apply lift_regular hp hx A.regular A.φ A.overK hn A.fa (A.j x) v d hv _ hd
  rwa [← Scheme.Hom.comp_apply,A.lifts]

end BCHM.Graphs
end
end

/-! The top projection of the parameter to the power p-1 times a lifted
residual element is the lifted residual top projection. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs.Tube
open Expansion
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X} {U : PrimeChart J}
  {x : U.S.S} {n p : ℕ} {T : Operator U.S n p}

lemma op_section (hp : p.Prime) (A : Tube U) (Q : TopProjection T x)
    {S : Operator A.M (n+1) p} (P : TopProjection S (A.j x))
    (h₀ : germ A.M _ (P.z 0) = A.a U.t)
    (hy : ∀ i, germ A.M _ (P.z i.succ) = A.b (germ U.S _ (Q.z i)))
    (f : U.S.S.presheaf.stalk x) :
    P.op (A.a U.t ^ (p-1) * A.b (germ U.S _ f)) = A.b (Q.op (germ U.S _ f)) := by
  let j : Fin p := ⟨p-1,by have := hp.pos;omega⟩
  have hj : j.val+1 = p := Nat.sub_add_cancel hp.pos
  obtain ⟨c,hc⟩ := Q.hz f
  let b := fun i : Fin n → Fin p => germ U.S x (c i)
  have he : germ U.S _ f = ∑ i, b i ^ p * ∏ l, germ U.S x (Q.z l) ^ (i l).val := by
    rw [hc]
    simp [b]
  rw [Q.op_apply j hj _ b he]
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin p)
  let u := fun i : Fin (n+1) → Fin p => if i 0 = j then A.b (b (fun l => i l.succ)) else 0
  have hu : u (fun _ => j) = A.b (b (fun _ => j)) := by simp [u]
  rw [← hu]
  apply P.op_apply j hj _ u
  rw [he,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · simp only [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,↓reduceIte,
      Fin.prod_univ_succ,h₀,hy,map_pow,map_mul,map_prod]
    exact mul_left_comm _ _ _
  · intro i _ hne
    simp [u,e,Fin.consEquiv_apply,hne,zero_pow hp.ne_zero]
  · simp

variable [IsAlgClosed k] [CharP k p]

lemma lifted_chart (hp : p.Prime) (hx : Regular X) (A : Tube U) (Q : TopProjection T x) :
    ∃ (S : Operator A.M (n+1) p) (P : TopProjection S (A.j x)),
    ∀ f : U.S.S.presheaf.stalk x,
      P.op (A.a U.t ^ (p-1) * A.b (germ U.S _ f)) = A.b (Q.op (germ U.S _ f)) := by
  have hd : topologicalKrullDim A.M.S = ↑(n+1 : ℕ) := by rw [A.dimension hx,T.K.dim,Nat.cast_add,Nat.cast_one]
  obtain ⟨S⟩ := Operator.exists_of_regular hp A.regular hd
  let R := A.M.S.presheaf.stalk (A.j x)
  let r := (A.j.stalkMap x).hom
  let := A.M.stalkScalars (A.j x)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap k R) p hp.ne_zero
  have := finite_powers hp A.regular (A.j x)
  have hs : Function.Surjective r := fun z => let ⟨y,_,hy⟩ := A.section_lift x z; ⟨y,hy⟩
  obtain ⟨t,ht,hm,hk⟩ := A.section_equation hx x
  choose y hy hy' using fun i => A.section_lift x (Q.z i)
  have h := power_lift r hs t hm hk y (show BB.PowerCoordinates (r ∘ y) p by
    rw [show r ∘ y = Q.z from funext hy'];exact Q.hz)
  obtain ⟨P,hP⟩ := TopProjection.of_coordinates hp A.regular S (A.j x) _ h
  exact ⟨S,P,A.op_section hp Q P (by rw [hP,Fin.cons_zero];exact ht)
    (fun i => by rw [hP,Fin.cons_succ];exact hy i)⟩

lemma residual_bound (hp : p.Prime) (hx : Regular X) (A : Tube U)
    (x : U.S.S) (w : A.M.F → ℝ) (d j : ℝ) (hw : Divisorial A.M w)
    (hc : Center A.M w (A.j x)) (hd : Discrepancy A.M w d)
    (hj : Value (w ∘ A.a) J.divisor j) (h : j < d) :
    ∃ e ≤ 1, Discrepancy U.S (fun f => w (A.b f)/(d-j)) e := by
  have hv := hd.choose_spec.2.1.1
  have hu := A.fb.weight A.base hv
  have hc' : Center U.S (w ∘ A.b) x := by
    have := A.fb.center hc
    rwa [← Scheme.Hom.comp_apply,A.sectionMap] at this
  let := U.S.scalars
  obtain ⟨_,hn⟩ := U.S.differentialDimension
  obtain ⟨T⟩ := Operator.exists_of_regular hp U.regular hn
  obtain ⟨z,hz⟩ := local_power_coordinates hp U.regular x hn
  obtain ⟨Q,_⟩ := TopProjection.of_coordinates hp U.regular T x z hz
  obtain ⟨S,P,hP⟩ := A.lifted_chart hp hx Q
  have hup : ∃ e ≤ d-j, Discrepancy U.S (w ∘ A.b) e := by
    apply TopProjection.discrepancy hp U.regular Q hu hc'
    intro g hg
    refine ⟨Q,fun f hf he => ?_⟩
    have hh := hP f
    rw [he] at hh
    have hu' := P.upper hp A.regular hw hc hd _
      (hh.trans_ne ((map_ne_zero _).mpr (Scheme.algebraMap_functionField_ne_zero hg)))
    have ha := (map_ne_zero A.a).mpr U.cuts.1
    rw [hh,hv.2.2.1 _ _ (pow_ne_zero _ ha)
      ((map_ne_zero A.b).mpr (Scheme.algebraMap_functionField_ne_zero hf)),
      hv.pow _ ha,A.value_parameter hx hv hc hj,Nat.cast_sub hp.pos,Nat.cast_one] at hu'
    simp only [Function.comp_apply]
    linarith
  obtain ⟨e,he,D,hD⟩ := hup
  have hp' := sub_pos.mpr h
  refine ⟨(d-j)⁻¹ * e,(mul_le_mul_of_nonneg_left he (inv_pos.mpr hp').le).trans_eq
    (inv_mul_cancel₀ hp'.ne'),D,?_⟩
  simpa only [div_eq_mul_inv,Function.comp_apply,mul_comm] using hD.rescale (inv_pos.mpr hp')

end BCHM.Graphs.Tube
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {X : Variety k} {J : Prime X}
  {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports val:res-A
-- @proof val:residualBound | 7290 | hard
/-- Restricting to the retraction and dividing by transverse discrepancy
produces a residual valuation of discrepancy at most one. -/
theorem residualBound (hp : p.Prime) (hx : Regular X) (U : PrimeChart J) (A : Tube U)
    (x : U.S.S) (w : A.M.F → ℝ) (d j : ℝ) (hw : Divisorial A.M w)
    (hc : Center A.M w (A.j x)) (hd : Discrepancy A.M w d)
    (hj : Value (w ∘ A.a) J.divisor j) (h : j < d) :
    ∃ e ≤ 1, Discrepancy U.S (fun f => w (A.b f)/(d-j)) e := by
  exact A.residual_bound hp hx x w d j hw hc hd hj h

end BCHM.Graphs
end
end
