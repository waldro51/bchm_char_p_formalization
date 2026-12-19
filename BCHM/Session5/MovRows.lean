module

public import BCHM.Session5.Avoid
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable

/-! Countably many shapes of systems of equations suffice on a fixed variety.
The coefficients in each row vary in a finite-dimensional affine space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X B : Variety k}

structure Row (X : Variety k) where
  U : X.S.Opens
  n : ℕ
  t : Fin n → Γ(X.S,U)

namespace Row

def scalar (X : Variety k) (U : X.S.Opens) : k →+* Γ(X.S,U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appLE ⊤ U (by simp)).hom

def sectionOf (D : Row X) (c : Fin D.n → k) : Γ(X.S,D.U) :=
  ∑ i, scalar X D.U (c i) * D.t i

def closedSet {m : ℕ} (D : Fin m → Row X) (c : ∀ i, Fin (D i).n → k) : Set X.S :=
  (⋃ i, (X.S.basicOpen ((D i).sectionOf (c i)) : Set X.S))ᶜ

theorem scalarFinite (X : Variety k) {U : X.S.Opens} (hU : IsAffineOpen U) :
    (scalar X U).FiniteType := by
  have := NR.varietyFiniteType X
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  exact (X.toSpec.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp he

private theorem rowsOnOpen {U : X.S.Opens} (hU : IsAffineOpen U) :
    ∃ R : Set (Row X), R.Countable ∧ (∀ D ∈ R, D.U = U) ∧
      ∀ s : Γ(X.S,U), ∃ D ∈ R, ∃ c, X.S.basicOpen (D.sectionOf c) = X.S.basicOpen s := by
  let : Algebra k Γ(X.S,U) := (scalar X U).toAlgebra
  have h : Algebra.FiniteType k Γ(X.S,U) := scalarFinite X hU
  obtain ⟨S,hS⟩ := h.out
  let x : S → Γ(X.S,U) := Subtype.val
  let D (v : Σ n : ℕ, Fin n → S →₀ ℕ) : Row X :=
    ⟨U,v.1,fun i => (v.2 i).prod (fun j n => x j ^ n)⟩
  refine ⟨Set.range D,Set.countable_range D,?_,fun s => ?_⟩
  · rintro _ ⟨v,rfl⟩
    rfl
  have hs : s ∈ Algebra.adjoin k (Set.range x) := by
    rw [show Set.range x = (S : Set Γ(X.S,U)) from Subtype.range_val,hS]
    trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨p,rfl⟩ := hs
  let e := (Fintype.equivFin ↥p.support).symm
  let v : Σ n : ℕ, Fin n → S →₀ ℕ := ⟨_,fun i => (e i).val⟩
  refine ⟨D v,Set.mem_range_self v,fun i => p.coeff (e i).val,?_⟩
  apply congrArg (fun a : Γ(X.S,U) => X.S.basicOpen a)
  let f (m : S →₀ ℕ) := scalar X U (p.coeff m) * m.prod (fun j n => x j ^ n)
  change _ = MvPolynomial.aeval x p
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq]
  exact (e.sum_comp (fun m => f m.val)).trans (Finset.sum_attach p.support f)

theorem countableSystems (X : Variety k) :
    ∃ R : Set (Row X), R.Countable ∧ (∀ r ∈ R, Nonempty r.U) ∧
      ∀ V : Set X.S, IsClosed V → ∃ (m : ℕ) (D : Fin m → Row X)
        (c : ∀ i, Fin (D i).n → k), (∀ i, D i ∈ R) ∧ V = closedSet D c := by
  choose U hU hx _ using fun x : X.S =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.S.Opens) from trivial)
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.S))
    (fun i => (U i).isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩
  choose R hR hR' hS using fun i : s => rowsOnOpen (X := X) (hU i.val)
  let T := ⋃ i, R i
  refine ⟨T,Set.countable_iUnion hR,?_,fun V hV => ?_⟩
  · intro D hD
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
    rw [hR' _ _ hi]
    exact ⟨⟨_,hx _⟩⟩
  let O : X.S.Opens := ⟨Vᶜ,hV.isOpen_compl⟩
  have hall (x : O) : ∃ D ∈ T, ∃ c, X.S.basicOpen (D.sectionOf c) ≤ O ∧
      x.val ∈ X.S.basicOpen (D.sectionOf c) := by
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x.val))
    obtain ⟨f,hf,hf'⟩ := (hU i).exists_basicOpen_le x hxi
    obtain ⟨D,hD,c,he⟩ := hS ⟨i,hi⟩ f
    exact ⟨D,Set.mem_iUnion.mpr ⟨_,hD⟩,c,he.symm ▸ hf,he.symm ▸ hf'⟩
  choose D hD c hc hc' using hall
  let A (x : O) := X.S.basicOpen ((D x).sectionOf (c x))
  obtain ⟨l,hl⟩ := (NoetherianSpace.isCompact (O : Set X.S)).elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hc' _⟩)
  let e := (Fintype.equivFin ↥l).symm
  refine ⟨_,fun i => D (e i).val,fun i => c (e i).val,fun i => hD _,?_⟩
  ext y
  constructor
  · intro hy h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact hc _ hi hy
  · intro h
    by_contra hy
    obtain ⟨x,hx,hy'⟩ := Set.mem_iUnion₂.mp (hl hy)
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact h (Set.mem_iUnion.mpr ⟨i,by change y ∈ A (e i).val; rw [hi]; exact hy'⟩)

section
variable {Y : Scheme.{u}}

def family (D : Row X) (f : Y ⟶ X.S) (g : Y ⟶ B.S) (c : Fin D.n → Γ(B.S,⊤)) :
    Γ(Y,f ⁻¹ᵁ D.U) :=
  ∑ i, g.appLE ⊤ _ (by simp) (c i) * f.app D.U (D.t i)

private theorem appTopComp {A S : Scheme.{u}} (a : A ⟶ Y) (g : Y ⟶ S) (V : Y.Opens) :
    g.appLE ⊤ V (by simp) ≫ a.app V = (a ≫ g).appLE ⊤ (a ⁻¹ᵁ V) (by simp) := by
  rw [a.app_eq_appLE]
  exact Scheme.Hom.appLE_comp_appLE a g ⊤ V (a ⁻¹ᵁ V) (by simp) le_rfl

open Scheme.IdealSheafData in
private theorem atRational (g : Y ⟶ B.S) (b : Spec (.of k) ⟶ B.S)
    (hb : b ≫ B.toSpec = 𝟙 _) (y : Y) (hy : g y = b (genericPoint _)) :
    Y.fromSpecResidueField y ≫ g = Y.fromSpecResidueField y ≫ g ≫ B.toSpec ≫ b := by
  have := isClosedImmersion_of_comp_eq_id B.toSpec b hb
  let j := Y.fromSpecResidueField y ≫ g
  have he : b.ker ≤ j.ker := by
    rw [← map_bot j,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    apply Set.Subset.trans _ b.range_subset_ker_support
    rintro _ ⟨t,rfl⟩
    exact ⟨genericPoint _,by unfold j; rw [Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply,hy]⟩
  change j = _
  rw [← Category.assoc,← Category.assoc]
  change j = (j ≫ B.toSpec) ≫ b
  rw [← IsClosedImmersion.lift_fac b j he,Category.assoc _ b B.toSpec,hb,Category.comp_id]

theorem preimage (D : Row X) (f : Y ⟶ X.S) (g : Y ⟶ B.S)
    (c : Fin D.n → Γ(B.S,⊤)) (h : f ≫ X.toSpec = g ≫ B.toSpec)
    (b : Spec (.of k) ⟶ B.S) (hb : b ≫ B.toSpec = 𝟙 _) (y : Y)
    (hy : g y = b (genericPoint _)) :
    y ∈ Y.basicOpen (D.family f g c) ↔ f y ∈ X.S.basicOpen (D.sectionOf
      (fun i => (Scheme.ΓSpecIso (.of k)).hom (b.appTop (c i)))) := by
  let a := Y.fromSpecResidueField y
  let V := f ⁻¹ᵁ D.U
  have he : a ≫ g = a ≫ f ≫ X.toSpec ≫ b := by
    rw [← Category.assoc f, h,Category.assoc]
    exact atRational g b hb y hy
  have hcoef : g.appLE ⊤ V (by simp) ≫ a.app V =
      b.appTop ≫ X.toSpec.appLE ⊤ D.U (by simp) ≫ f.app D.U ≫ a.app V := by
    rw [appTopComp,← Category.assoc _ (f.app _),appTopComp,appTopComp]
    have he' : a ≫ g = (a ≫ f ≫ X.toSpec) ≫ b := by rw [Category.assoc,Category.assoc,he]
    refine (congrArg (fun u : Spec (Y.residueField y) ⟶ B.S => u.appLE ⊤ (a ⁻¹ᵁ V) le_top) he').trans ?_
    exact Scheme.Hom.comp_appLE _ _ _ _ _
  let d (i) := (Scheme.ΓSpecIso (.of k)).hom (b.appTop (c i))
  have eq : a.app V (D.family f g c) = a.app V (f.app D.U (D.sectionOf d)) := by
    unfold family sectionOf
    simp only [map_sum,map_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcoef) (c i)
    have h' : ((Scheme.ΓSpecIso (.of k)).inv (d i)) = b.appTop (c i) := by
      unfold d
      rw [← CommRingCat.comp_apply,Iso.hom_inv_id]
      rfl
    refine congrArg (· * a.app V (f.app D.U (D.t i))) ?_
    change _ = a.app V (f.app D.U (X.toSpec.appLE ⊤ D.U le_top
      ((Scheme.ΓSpecIso (.of k)).inv (d i))))
    rw [h']
    exact e
  change y ∈ _ ↔ y ∈ f ⁻¹ᵁ X.S.basicOpen _
  rw [Scheme.preimage_basicOpen]
  let z := genericPoint (Spec (Y.residueField y))
  have hz : a z = y := Scheme.fromSpecResidueField_apply _ _
  rw [← hz]
  change z ∈ a ⁻¹ᵁ Y.basicOpen _ ↔ z ∈ a ⁻¹ᵁ Y.basicOpen _
  rw [Scheme.preimage_basicOpen,Scheme.preimage_basicOpen,eq]

end
end Row
end BCHM.NV
