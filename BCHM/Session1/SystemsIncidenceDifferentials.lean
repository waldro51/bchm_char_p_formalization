module

public import BCHM.Session1.SystemsIncidenceModel
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.SpreadGeometry
public import BCHM.Session3.ParameterForms
import BCHM.Session5.FieldParameters
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Differential frames on an affine-line bundle.
On each stalk one appends the coordinate differential to a frame from the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open NV.ScalarExtension
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

abbrev ind : Index.{u} := ⟨0⟩

def coord (X : Variety k) : Γ((line X).S,⊤) := AffineSpace.coord X.S ind

def coordAt (X : Variety k) (y : (line X).S) : (line X).S.presheaf.stalk y :=
  (line X).S.presheaf.germ ⊤ y (Opens.mem_top y) (coord X)

def coordField (X : Variety k) : (line X).F :=
  (line X).S.germToFunctionField ⊤ (coord X)

theorem coord_germ (X : Variety k) (y : (line X).S) :
    algebraMap ((line X).S.presheaf.stalk y) (line X).S.functionField (coordAt X y) =
      coordField X :=
  (line X).S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) (coord X)

private theorem line_section_gen {A : Type u} [CommRing A]
    (r : Γ(𝔸(Index;Spec (.of k)),⊤) →+* A) (T : Subring A)
    (hc : ∀ a : k, r ((𝔸(Index;Spec (.of k)) ↘ Spec (.of k)).appTop
      ((Scheme.ΓSpecIso (.of k)).inv a)) ∈ T)
    (hx : r (AffineSpace.coord (Spec (.of k)) ind) ∈ T)
    (s : Γ(𝔸(Index;Spec (.of k)),⊤)) : r s ∈ T := by
  let e := AffineSpace.SpecIso Index (.of k)
  obtain ⟨b,rfl⟩ : ∃ b, e.hom.appTop b = s :=
    ⟨e.inv.appTop s,by rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,
      Iso.hom_inv_id,Scheme.Hom.id_appTop]; rfl⟩
  unfold e
  rw [AffineSpace.SpecIso_hom_appTop,CommRingCat.comp_apply]
  let a := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (𝔸(Index;Spec (.of k)) ↘ Spec (.of k)).appTop).hom
  let f := MvPolynomial.eval₂Hom a (AffineSpace.coord (Spec (.of k)) (n := Index))
  suffices ∀ p : MvPolynomial Index k, r (f p) ∈ T from this _
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    unfold f
    rw [MvPolynomial.eval₂Hom_C]
    exact hc _
  | add p q hp hq =>
    rw [map_add,map_add]
    exact T.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    refine T.mul_mem hp ?_
    unfold f
    rw [MvPolynomial.eval₂Hom_X',Subsingleton.elim i ind]
    exact hx

theorem stalk_constants (X : Variety k) (y : (line X).S) :
    letI := X.stalkScalars (proj X y)
    letI := (line X).stalkScalars y
    ∀ a, (proj X).stalkMap y (algebraMap k (X.S.presheaf.stalk (proj X y)) a) =
      algebraMap k ((line X).S.presheaf.stalk y) a := by
  let := X.stalkScalars (proj X y)
  let := (line X).stalkScalars y
  intro a
  apply IsFractionRing.injective _ (line X).S.functionField
  rw [← Graphs.dominant_stalk]
  have hc := Session3.Open.constants (proj X) rfl a
  exact (congrArg (dominantFunctionFieldMap (proj X))
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (proj X y))
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))).trans (hc.trans
        ((line X).S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y)
          ((line X).toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv a))).symm)

theorem line_germ_gen (X : Variety k) (y : (line X).S)
    (T : Subring ((line X).S.presheaf.stalk y))
    (hs : ∀ a, (proj X).stalkMap y a ∈ T) (hc : coordAt X y ∈ T)
    (U : X.S.Opens) (hu : IsAffineOpen U) (hy : proj X y ∈ U)
    (z : Γ((line X).S,proj X ⁻¹ᵁ U)) :
    (line X).S.presheaf.germ (proj X ⁻¹ᵁ U) y hy z ∈ T := by
  let V := proj X ⁻¹ᵁ U
  let p := AffineSpace.map Index X.toSpec
  have hv : V = proj X ⁻¹ᵁ U ⊓ p ⁻¹ᵁ ⊤ := (inf_eq_left.mpr (fun _ _ => trivial)).symm
  have h := isPushout_appLE_of_isPullback
    (AffineSpace.isPullback_map (n := Index) X.toSpec).flip
    (isAffineOpen_top _) hu (by simp) (isAffineOpen_top _) (by simp) hv
  refine pushout_mem h ((line X).S.presheaf.germ V y hy).hom T ?_ ?_ z
  · intro b
    change (line X).S.presheaf.germ V y hy ((proj X).appLE U V le_rfl b) ∈ T
    erw [Scheme.Hom.appLE_eq_app,← (proj X).germ_stalkMap_apply U y hy]
    exact hs _
  · intro b
    change (line X).S.presheaf.germ V y hy (p.appLE ⊤ V (hv.le.trans inf_le_right) b) ∈ T
    erw [Scheme.Hom.appLE,CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
    let r := (p.appTop ≫ (line X).S.presheaf.germ ⊤ y (Opens.mem_top _)).hom
    refine line_section_gen r T ?_ ?_ b
    · intro a
      have hq : p ≫ 𝔸(Index;Spec (.of k)) ↘ Spec (.of k) = proj X ≫ X.toSpec :=
        AffineSpace.map_over _
      change (line X).S.presheaf.germ ⊤ y _ ((p ≫ 𝔸(Index;Spec (.of k)) ↘ Spec (.of k)).appTop
        ((Scheme.ΓSpecIso (.of k)).inv a)) ∈ T
      rw [hq]
      exact (stalk_constants X y a) ▸ hs _
    · change (line X).S.presheaf.germ ⊤ y _ (p.appTop (AffineSpace.coord _ ind)) ∈ T
      unfold p
      rw [AffineSpace.map_appTop_coord]
      exact hc


def liftParams (X : Variety k) (y : (line X).S)
    (s : Fin n → X.S.presheaf.stalk (proj X y)) :
    Fin (n+1) → (line X).S.presheaf.stalk y :=
  Fin.cons (coordAt X y) (fun i => (proj X).stalkMap y (s i))

theorem lifted_differentials (X : Variety k) (y : (line X).S)
    (s : Fin n → X.S.presheaf.stalk (proj X y))
    (hs : letI := X.stalkScalars (proj X y)
      Submodule.span (X.S.presheaf.stalk (proj X y)) (Set.range fun i => D k _ (s i)) = ⊤) :
    letI := (line X).stalkScalars y
    Submodule.span ((line X).S.presheaf.stalk y)
      (Set.range fun i => D k _ (liftParams X y s i)) = ⊤ := by
  let := X.stalkScalars (proj X y)
  let := (line X).stalkScalars y
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (proj X y))
  let V := proj X ⁻¹ᵁ U
  have hy : y ∈ V := hx
  have : IsAffineHom (proj X) := inferInstanceAs (IsAffineHom (𝔸(Index;X.S) ↘ X.S))
  have ha : IsAffineOpen V := hu.preimage _
  let R := (line X).S.presheaf.stalk y
  let : Algebra Γ((line X).S,V) R := (line X).S.presheaf.algebra_section_stalk ⟨y,hy⟩
  let M := (ha.primeIdealOf ⟨y,hy⟩).asIdeal.primeCompl
  have : IsLocalization M R := ha.isLocalization_stalk ⟨y,hy⟩
  let P := Submodule.span R (Set.range fun i => D k R (liftParams X y s i))
  refine derivative_localization M P (line_germ_gen X y (differentialSubring P) ?_ ?_ U hu hx)
  · intro a
    have h := derivative_span (k := k) (L := k) ((proj X).stalkMap y).hom
      (fun a => stalk_constants X y a) s hs a
    refine (show _ ≤ P from Submodule.span_le.mpr ?_) h
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.succ,by simp [liftParams]; rfl⟩
  · exact Submodule.subset_span ⟨0,by simp [liftParams]; rfl⟩


/-- Wedge the transported form with the differential of the added coordinate. -/
theorem transport (X : Variety k) (n : ℕ) :
    ∃ g : (⋀[X.F]^n (KaehlerDifferential k X.F)) →
          (⋀[(line X).F]^(n+1) (KaehlerDifferential k (line X).F)),
      (∀ (x : X.F) v, g (x • v) = dominantFunctionFieldMap (proj X) x • g v) ∧
      ∀ (y : (line X).S) (s : Fin n → X.S.presheaf.stalk (proj X y)),
        g (exteriorPower.ιMulti X.F n
            fun i => D k X.F (algebraMap (X.S.presheaf.stalk (proj X y)) X.S.functionField (s i))) =
          exteriorPower.ιMulti (line X).F (n+1) fun i => D k (line X).F (algebraMap
            ((line X).S.presheaf.stalk y) (line X).S.functionField (liftParams X y s i)) := by
  obtain ⟨g,hm,hg⟩ := exteriorPull (k := k) (L := k) (dominantFunctionFieldMap (proj X))
    (fun a => Session3.Open.constants (proj X) rfl a) n
  let w := (exteriorPower.ιMulti (line X).F (n+1)
    (M := KaehlerDifferential k (line X).F)).curryLeft (D k _ (coordField X))
  let L := exteriorPower.alternatingMapLinearEquiv w
  refine ⟨L ∘ g,fun x v => by simp only [Function.comp_apply,hm,map_smul],fun y s => ?_⟩
  simp only [Function.comp_apply,hg,L,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti (line X).F (n+1)
    (Fin.cons (D k _ (coordField X)) (fun i => D k (line X).F
      (dominantFunctionFieldMap (proj X)
        (algebraMap (X.S.presheaf.stalk (proj X y)) X.S.functionField (s i))))) = _
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [liftParams,Fin.cons_zero,coord_germ]
  · simp only [liftParams,Fin.cons_succ,Graphs.dominant_stalk]


theorem sourceFrame [PerfectField k] (hx : IsNormal X.S) (hn : topologicalKrullDim X.S = n)
    (x : X.S) (he : Order.coheight x = 1 ∨ x = genericPoint X.S) :
    letI := X.stalkScalars x
    ∃ s : Fin n → X.S.presheaf.stalk x,
      Submodule.span (X.S.presheaf.stalk x) (Set.range fun i => D k _ (s i)) = ⊤ := by
  rcases he with hc|rfl
  · have : IsDiscreteValuationRing (X.S.presheaf.stalk x) := primeStalkDVR hx ⟨_,hc⟩
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk x)
    obtain ⟨s,_,_,hs⟩ := X.parameters x hn (fun _ : Fin 1 => t)
      (by rw [ringKrullDim_stalk_eq_coheight,hc];simp)
      (by rw [Set.range_const]; exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht |>.symm)
    exact ⟨s,hs⟩
  · obtain ⟨s,_,_,hs⟩ := X.parameters (genericPoint X.S) hn (fun i : Fin 0 => Fin.elim0 i)
      (by rw [ringKrullDim_stalk_eq_coheight,show Order.coheight (genericPoint X.S) = 0 from
        Order.coheight_top _];simp)
      (by rw [Set.range_eq_empty,Ideal.span_empty]; exact (IsLocalRing.maximalIdeal_eq_bot (R := X.S.presheaf.stalk (genericPoint X.S))).symm)
    exact ⟨s,hs⟩

set_option maxHeartbeats 900000 in
theorem canonical_proj [PerfectField k] [IsNormal (line X).S] (hx : IsNormal X.S)
    {K : Divisor X} (hk : IsCanonical K) : IsCanonical (pullLinear K) := by
  obtain ⟨n,hn,ω,hω,hk⟩ := hk
  have hn' : topologicalKrullDim (line X).S = ↑(n+1) := by rw [lineDim,hn]; simp
  let τ := dominantFunctionFieldMap (proj X)
  obtain ⟨g,hsm,hwed⟩ := transport X n
  have hframe (y : (line X).S)
      (hy : Order.coheight (proj X y) = 1 ∨ proj X y = genericPoint X.S) :
      ∃ (f : X.F) (u : Fin (n+1) → (line X).S.presheaf.stalk y), f ≠ 0 ∧
        LocalEquation (pullLinear K) y (τ f⁻¹) ∧
        (letI := (line X).stalkScalars y
         Submodule.span ((line X).S.presheaf.stalk y) (Set.range fun i => D k _ (u i)) = ⊤) ∧
        exteriorPower.ιMulti (line X).F (n+1)
          (fun i => D k (line X).F (algebraMap ((line X).S.presheaf.stalk y)
            (line X).S.functionField (u i))) = τ f • g ω := by
    obtain ⟨s,hs⟩ := sourceFrame hx hn _ hy
    let a := algebraMap (X.S.presheaf.stalk (proj X y)) X.S.functionField
    obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n (fun i => D k X.F (a (s i))))
    have hf0 : f ≠ 0 := fun h0 =>
      nonzeroFrame _ hn s hs (hf.symm.trans (by rw [h0,zero_smul]))
    obtain ⟨W,hw,he⟩ := canonicalParameterEquation hx _ s hs ω hω hk hf0 hf.symm
    exact ⟨f,liftParams X y s,hf0,⟨proj X ⁻¹ᵁ W,hw,equation_proj hx he⟩,
      lifted_differentials X y s hs,
      (hwed y s).symm.trans ((congrArg g hf.symm).trans (hsm f ω))⟩
  have hg : g ω ≠ 0 := by
    obtain ⟨f,u,_,_,hu,hew⟩ := hframe (genericPoint (line X).S) (Or.inr (projGeneric X))
    intro he0
    exact nonzeroFrame _ hn' u hu (hew.trans (by rw [he0,smul_zero]))
  refine ⟨n+1,hn',g ω,hg,fun Q => ?_⟩
  obtain ⟨f,u,hf,⟨W,hw,_,hK⟩,hu,hg'⟩ := hframe Q.val (primeOrGeneric Q)
  refine ⟨-ord Q (τ f),?_,?_⟩
  · rw [hK Q hw,map_inv₀,ord,ord,Scheme.ord_inv]
  rw [neg_neg]
  exact parameter_frame_order inferInstance _ u hu _ hg ((map_ne_zero_iff _ τ.injective).mpr hf)
    hg' Q (specializes_refl _)

end BCHM.Bounded.Incidence
end
