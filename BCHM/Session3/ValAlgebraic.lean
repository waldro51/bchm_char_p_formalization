module

public import BCHM.Types.Valuations
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.RingTheory.Localization.Integral

/-! # Algebraic characters over the generic point

The closed points of a finite type fibre have finite residue fields over
the residue field of the base. At its generic point one can clear
denominators. Polynomial relations then pass to the kernel of a valuation
on a union of charts without identifying their residue fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u w

namespace BCHM.Graphs.AlgebraicResidue
variable {k : Type u} [Field k] {X U W : Variety k}

theorem of_map (A B : Subring X.F) (hAB : A ≤ B) (v : X.F → ℝ)
    {Ω : Type*} [Field Ω] (χ : B →+* Ω)
    (hker : ∀ b : B, χ b = 0 → b.val = 0 ∨ 0 < v b.val)
    (b : B) (hb : ∃ P : Polynomial A, P ≠ 0 ∧
      P.eval₂ (χ.comp (Subring.inclusion hAB)) (χ b) = 0) : AlgebraicResidue A v b.val := by
  obtain ⟨P,hP,he⟩ := hb
  rw [← Polynomial.hom_eval₂] at he
  have h := hker _ he
  change B.subtype (P.eval₂ (Subring.inclusion hAB) b) = 0 ∨
    0 < v (B.subtype (P.eval₂ (Subring.inclusion hAB) b)) at h
  rw [Polynomial.hom_eval₂] at h
  exact ⟨P,hP,h⟩

/-- The local characters can take values in different fields. -/
theorem of_union {ι : Type*} (A : Subring X.F) (B : ι → Subring X.F)
    (hAB : ∀ i, A ≤ B i) (v : X.F → ℝ) (Ω : ι → Type w) [∀ i, Field (Ω i)]
    (χ : ∀ i, B i →+* Ω i)
    (hker : ∀ i (b : B i), χ i b = 0 → b.val = 0 ∨ 0 < v b.val)
    (halg : ∀ i (b : B i), ∃ P : Polynomial A, P ≠ 0 ∧
      P.eval₂ ((χ i).comp (Subring.inclusion (hAB i))) (χ i b) = 0)
    (C : Set X.F) (hC : C ⊆ ⋃ i, (B i : Set X.F)) :
    ∀ f ∈ C, AlgebraicResidue A v f := by
  intro f hf
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hC hf)
  exact of_map A (B i) (hAB i) v (χ i) (hker i) ⟨f,hi⟩ (halg _ _)

/-- Finite type is needed only for residue finiteness at the closed point
of the fibre. No smoothness or separability is used. -/
theorem finite_of_closed (f : W.S ⟶ U.S) [LocallyOfFiniteType f] (x : W.S)
    (hx : f x = genericPoint U.S)
    (hcl : ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x) :
    (f.residueFieldMap x).hom.Finite := by
  apply (isClosed_asFiber_iff_finite_residueField f x).mp
  refine closure_eq_iff_isClosed.mp (Set.Subset.antisymm ?_ subset_closure)
  intro y hy
  change y = _
  apply (f.fiberι (f x)).isEmbedding.injective
  rw [f.fiberι_asFiber]
  have hc := (specializes_iff_mem_closure.mpr hy).map (f.fiberι (f x)).continuous
  rw [f.fiberι_asFiber] at hc
  have he : f (f.fiberι (f x) y) = f x := (f.fiberHomeo (f x) y).property
  exact hcl _ (specializes_iff_mem_closure.mp hc) (he.trans hx)

private theorem algebraic_base [IsAffine U.S] (u : U.S) (hu : u = genericPoint U.S)
    {Ω : Type u} [Field Ω] (j : U.S.residueField u →+* Ω) (hj : j.Finite) :
    Function.Injective (j.comp (U.S.Γevaluation u).hom) ∧
    ∀ z : Ω, ∃ P : Polynomial Γ(U.S,⊤), P ≠ 0 ∧
      P.eval₂ (j.comp (U.S.Γevaluation u).hom) z = 0 := by
  subst u
  have := functionField_isFractionRing_of_isAffineOpen U.S ⊤ (isAffineOpen_top U.S)
  let φ := j.comp (genericResidueEquiv U.S).toRingHom
  let : Algebra U.F Ω := φ.toAlgebra
  let : Algebra Γ(U.S,⊤) Ω := (φ.comp (algebraMap Γ(U.S,⊤) U.F)).toAlgebra
  have : IsScalarTower Γ(U.S,⊤) U.F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite U.F Ω := hj.comp (genericResidueEquiv U.S).finite
  refine ⟨φ.injective.comp (IsFractionRing.injective Γ(U.S,⊤) U.F),fun z => ?_⟩
  obtain ⟨P,hP,hz⟩ := (IsFractionRing.isAlgebraic_iff Γ(U.S,⊤) U.F Ω (x := z)).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  exact ⟨P,hP,hz⟩

/-- Every element of the residue field is algebraic over the image of
the global coordinates of the base. -/
theorem polynomial_of_generic (f : W.S ⟶ U.S) [LocallyOfFiniteType f] [IsAffine U.S]
    (x : W.S) (hx : f x = genericPoint U.S)
    (hcl : ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x)
    {S : Type*} [CommRing S] (j : Γ(U.S,⊤) →+* S) (e : S →+* W.S.residueField x)
    (he : ∀ t, e (j t) = W.S.Γevaluation x (f.appTop t))
    (z : W.S.residueField x) :
    ∃ P : Polynomial S, P ≠ 0 ∧ P.eval₂ e z = 0 := by
  obtain ⟨hi,halg⟩ := algebraic_base (U := U) (f x) hx (f.residueFieldMap x).hom
    (finite_of_closed f x hx hcl)
  have he' : e.comp j = (f.residueFieldMap x).hom.comp (U.S.Γevaluation (f x)).hom := by
    ext t
    exact (he t).trans (Scheme.Γevaluation_naturality_apply f x t).symm
  have hj : Function.Injective j := by
    rw [← he'] at hi
    intro a b h
    exact hi (congrArg e h)
  obtain ⟨P,hP,hz⟩ := halg z
  refine ⟨P.map j,fun h => hP (Polynomial.map_injective j hj (h.trans (by simp))),?_⟩
  rwa [Polynomial.eval₂_map,he']

theorem of_generic (f : W.S ⟶ U.S) [LocallyOfFiniteType f] [IsAffine U.S]
    (x : W.S) (hx : f x = genericPoint U.S)
    (hcl : ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x)
    (A B : Subring X.F) (hAB : A ≤ B) (v : X.F → ℝ)
    (χ : B →+* W.S.residueField x)
    (hker : ∀ b : B, χ b = 0 → b.val = 0 ∨ 0 < v b.val)
    (j : Γ(U.S,⊤) →+* A)
    (hj : ∀ t, χ (Subring.inclusion hAB (j t)) = W.S.Γevaluation x (f.appTop t))
    (b : B) : AlgebraicResidue A v b.val :=
  of_map A B hAB v χ hker b
    (polynomial_of_generic f x hx hcl j (χ.comp (Subring.inclusion hAB)) hj (χ b))

/-- Test the kernel on global functions directly, before restricting the
evaluation map to its image ring in the function field. -/
theorem of_sections (f : W.S ⟶ U.S) [LocallyOfFiniteType f] [IsAffine U.S]
    (x : W.S) (hx : f x = genericPoint U.S)
    (hcl : ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x)
    (A : Subring X.F) (v : X.F → ℝ) (j : Γ(U.S,⊤) →+* A) (hj : Function.Injective j)
    (e : Γ(W.S,⊤) →+* X.F) (he : ∀ t, e (f.appTop t) = (j t).val)
    (hker : ∀ t, W.S.Γevaluation x t = 0 → e t = 0 ∨ 0 < v (e t))
    (b : Γ(W.S,⊤)) : AlgebraicResidue A v (e b) := by
  obtain ⟨P,hP,hz⟩ := polynomial_of_generic f x hx hcl (RingHom.id Γ(U.S,⊤))
    ((W.S.Γevaluation x).hom.comp f.appTop.hom)
    (fun _ => rfl) (W.S.Γevaluation x b)
  change P.eval₂ ((W.S.Γevaluation x).hom.comp f.appTop.hom) ((W.S.Γevaluation x).hom b) = 0 at hz
  rw [← Polynomial.hom_eval₂] at hz
  have h := hker _ hz
  have he' : e.comp f.appTop.hom = A.subtype.comp j := RingHom.ext he
  rw [Polynomial.hom_eval₂,he'] at h
  refine ⟨P.map j,fun h => hP (Polynomial.map_injective j hj (h.trans (by simp))),?_⟩
  rw [Polynomial.eval₂_map]
  exact h

/-- At the generic point of the base all nonzero coordinates are units
at the centre. -/
theorem trivial_at_generic (f : W.S ⟶ U.S) [IsAffine U.S]
    (x : W.S) (hx : f x = genericPoint U.S) (e : W.F ≃+* X.F)
    (A : Subring X.F) (hA : (A : Set X.F) = Set.range fun t : Γ(U.S,⊤) =>
      e (W.S.germToFunctionField ⊤ (f.appTop t)))
    (v : X.F → ℝ) (hv : v 0 = 0) (hc : Center W (v ∘ e) x) : TrivialOn A v := by
  intro a ha
  change a ∈ (A : Set X.F) at ha
  rw [hA] at ha
  obtain ⟨t,rfl⟩ := ha
  by_cases ht : t = 0
  · simp [ht,hv]
  have hne : U.S.Γevaluation (f x) t ≠ 0 := by
    rw [hx]
    have := functionField_isFractionRing_of_isAffineOpen U.S ⊤ (isAffineOpen_top U.S)
    exact (map_ne_zero_iff (genericResidueEquiv U.S) (genericResidueEquiv U.S).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective Γ(U.S,⊤) U.F)).mpr ht)
  let u := W.S.presheaf.germ ⊤ x trivial (f.appTop t)
  have hu : IsUnit u := by
    by_contra h
    have he : W.S.Γevaluation x (f.appTop t) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr h
    rw [← Scheme.Γevaluation_naturality_apply] at he
    exact hne ((map_eq_zero_iff _ (f.residueFieldMap x).hom.injective).mp he)
  have h := hc u hu.ne_zero
  change v (e (W.S.germToFunctionField ⊤ (f.appTop t))) = 0
  erw [← W.S.algebraMap_germ_eq_germToFunctionField (x := x) (U := ⊤) trivial]
  exact le_antisymm (le_of_not_gt fun h' => (h.2.mp h') hu) h.1

/-- A centre closed in the generic fibre gives an algebraic residue for
every element of its local ring, even on a non-affine spread. -/
theorem of_center (f : W.S ⟶ U.S) [LocallyOfFiniteType f] [IsAffine U.S]
    (x : W.S) (hx : f x = genericPoint U.S)
    (hcl : ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x)
    (e : W.F ≃+* X.F) (A : Subring X.F)
    (hA : (A : Set X.F) = Set.range fun t : Γ(U.S,⊤) =>
      e (W.S.germToFunctionField ⊤ (f.appTop t)))
    (v : X.F → ℝ) (hc : Center W (v ∘ e) x)
    (b : W.S.presheaf.stalk x) : AlgebraicResidue A v (e (germ W x b)) := by
  let i := (f.appTop ≫ W.S.presheaf.germ ⊤ x trivial).hom
  let β := e.toRingHom.comp (germ W x)
  let ρ := (W.S.residue x).hom
  have hmem (t : Γ(U.S,⊤)) : β (i t) ∈ A := by
    change e (algebraMap (W.S.presheaf.stalk x) W.S.functionField
      (W.S.presheaf.germ ⊤ x trivial (f.appTop t))) ∈ A
    erw [W.S.algebraMap_germ_eq_germToFunctionField (x := x) (U := ⊤) trivial]
    change _ ∈ (A : Set X.F)
    rw [hA]
    exact ⟨t,rfl⟩
  let j := (β.comp i).codRestrict A hmem
  have hi : Function.Injective (ρ.comp i) := by
    have h := (algebraic_base (U := U) (f x) hx (f.residueFieldMap x).hom
      (finite_of_closed f x hx hcl)).1
    have he : ρ.comp i = (f.residueFieldMap x).hom.comp (U.S.Γevaluation (f x)).hom :=
      RingHom.ext fun t => (Scheme.Γevaluation_naturality_apply f x t).symm
    rwa [he]
  have hj : Function.Injective j := by
    intro s t h
    have he : β (i s) = β (i t) := congrArg Subtype.val h
    have hβ : Function.Injective β := e.injective.comp
      (IsFractionRing.injective (W.S.presheaf.stalk x) W.S.functionField)
    exact hi (congrArg ρ (hβ he))
  obtain ⟨P,hP,hz⟩ := polynomial_of_generic f x hx hcl (RingHom.id Γ(U.S,⊤))
    (ρ.comp i) (fun _ => rfl) (ρ b)
  rw [← Polynomial.hom_eval₂] at hz
  refine ⟨P.map j,fun h => hP (Polynomial.map_injective j hj (h.trans (by simp))),?_⟩
  change (P.map j).eval₂ A.subtype (β b) = 0 ∨ 0 < v ((P.map j).eval₂ A.subtype (β b))
  rw [Polynomial.eval₂_map,show A.subtype.comp j = β.comp i from rfl,← Polynomial.hom_eval₂]
  by_cases h : P.eval₂ i b = 0
  · exact .inl (by rw [h,map_zero])
  exact .inr ((hc _ h).2.mpr ((IsLocalRing.residue_eq_zero_iff _).mp hz))

end BCHM.Graphs.AlgebraicResidue
end
