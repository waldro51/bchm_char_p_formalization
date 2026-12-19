module

public import BCHM.Session5.MovActions
public import BCHM.Session5.MovConcavity
public import BCHM.Session5.MovGeneral
public import BCHM.Session5.MovMulti
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjective
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! Very general rational points on an affine chart preserve precisely
the polynomial relations over a countable field of definition. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped Classical
universe u
namespace BCHM.NV
variable {k K : Type u} [Field k] [Field K] [Algebra K k]
variable {X : Variety k}
attribute [local instance] Coordinates.scalars

theorem VeryGeneral.ofCountable {ι : Type*} [Countable ι] [Nonempty ι]
    (P : ι → X.S → Prop) (h : ∀ i, VeryGeneral X (P i)) :
    VeryGeneral X fun x => ∀ i, P i x := by
  obtain ⟨g,hg⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable ι)
  apply (VeryGeneral.forallNat (P ∘ g) (fun i => h _)).imp
  intro x hx i
  obtain ⟨j,rfl⟩ := hg i
  exact hx j

theorem VeryGeneral.ofOpen (O : X.S.Opens) (hO : (O : Set X.S).Nonempty) :
    VeryGeneral X fun x => x ∈ O := by
  obtain ⟨y,hy⟩ := hO
  exact ⟨fun _ => (O : Set X.S)ᶜ,fun _ => ⟨O.isOpen.isClosed_compl,
    fun e => e.ge (Set.mem_univ y) hy⟩,fun _ _ hx => not_not.mp (hx 0)⟩

theorem VeryGeneral.dense [Uncountable k] {P : X.S → Prop} (h : VeryGeneral X P) :
    Dense {x | P x} := by
  obtain ⟨Z,hZ,h⟩ := h
  apply dense_iff_inter_open.mpr
  intro O ho hO
  obtain ⟨x,hx,hc,hh⟩ := NR.avoidClosed Z hZ ⟨O,ho⟩ hO
  exact ⟨x,hx,h x hc hh⟩

section
variable {R : Type u} [CommRing R] [Algebra k R]

def pointEval (e : R →ₐ[k] k) : PrimeSpectrum R :=
  Spec.map (CommRingCat.ofHom e.toRingHom) (⊥ : PrimeSpectrum k)

theorem pointEval_iff (e : R →ₐ[k] k) (r : R) :
    r ∈ (pointEval e).asIdeal ↔ e r = 0 := Iff.rfl

theorem algPoint (f : Spec (.of k) ⟶ Spec (.of R))
    (h : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = 𝟙 _) :
    ∃ e : R →ₐ[k] k, Spec.map (CommRingCat.ofHom e.toRingHom) = f := by
  obtain ⟨φ,hφ : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  rw [← hφ,← Spec.map_comp,← Spec.map_id] at h
  exact ⟨{toRingHom := φ.hom,commutes' := fun c =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) c},hφ⟩

variable {ι : Type u}

def evalAt (t : ι → R) (p : MvPolynomial ι K) : R :=
  aeval t (MvPolynomial.map (algebraMap K k) p)

theorem apply_evalAt (t : ι → R) (p : MvPolynomial ι K) (e : R →ₐ[k] k) :
    e (evalAt (k := k) t p) = aeval (e ∘ t) p := by
  unfold evalAt
  induction p using MvPolynomial.induction_on with
  | C c => simp [e.commutes]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,map_X,aeval_X,Function.comp_apply]

theorem autom_eval (x : ι → k) (p : MvPolynomial ι K) (σ : k ≃ₐ[K] k) :
    σ (aeval x p) = aeval (σ ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,aeval_X,Function.comp_apply]

end

namespace Coordinates
variable (D : Coordinates X)

def generators : D.S → Γ(X.S,D.U) := Subtype.val

theorem generates : Algebra.adjoin k (Set.range D.generators) = ⊤ := by
  rw [show Set.range D.generators = (D.S : Set _) from Subtype.range_val]
  exact D.generate

theorem ext {e e' : Γ(X.S,D.U) →ₐ[k] k}
    (h : ∀ i, e (D.generators i) = e' (D.generators i)) : e = e' := by
  apply AlgHom.ext
  intro y
  have hy : y ∈ Algebra.adjoin k (Set.range D.generators) := by rw [D.generates];trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact h _
  | algebraMap a => rw [e.commutes,e'.commutes]
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | mul x y _ _ hx hy => simp only [map_mul,hx,hy]

def general (K : Type u) [Field K] [Algebra K k] (e : Γ(X.S,D.U) →ₐ[k] k) : Prop :=
  ∀ p : MvPolynomial D.S K,
    aeval (e ∘ D.generators) p = 0 ↔ evalAt (k := k) D.generators p = 0

theorem pointInChart [IsAlgClosed k] (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (h : x ∈ D.U) : ∃ e : Γ(X.S,D.U) →ₐ[k] k, D.affine.fromSpec (pointEval e) = x := by
  have := NR.varietyFiniteType X
  let b := pointOfClosedPoint X.toSpec x hx
  have hr : Set.range b ⊆ Set.range D.affine.fromSpec := by
    rw [D.affine.range_fromSpec]
    rintro _ ⟨y,rfl⟩
    exact (pointOfClosedPoint_apply X.toSpec x hx y).symm ▸ h
  let l := IsOpenImmersion.lift D.affine.fromSpec b hr
  have hl : l ≫ D.affine.fromSpec = b := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨e,he⟩ := algPoint l (by rw [D.over,← Category.assoc,hl];exact pointOfClosedPoint_comp _ _ _)
  refine ⟨e,?_⟩
  unfold pointEval
  erw [he,← Scheme.Hom.comp_apply,hl]
  exact pointOfClosedPoint_apply _ _ _ _

theorem basicEquivalence (e : Γ(X.S,D.U) →ₐ[k] k) (s : Γ(X.S,D.U)) :
    D.affine.fromSpec (pointEval e) ∈ X.S.basicOpen s ↔ e s ≠ 0 := by
  change pointEval e ∈ D.affine.fromSpec ⁻¹ᵁ X.S.basicOpen s ↔ _
  rw [D.affine.fromSpec_preimage_basicOpen]
  exact not_iff_not.mpr (pointEval_iff e s)

theorem genericCoordinates [IsAlgClosed k] (K : Type u) [Field K] [Algebra K k] [Countable K] :
    VeryGeneral X fun x => ∃ e : Γ(X.S,D.U) →ₐ[k] k,
      D.affine.fromSpec (pointEval e) = x ∧ D.general K e := by
  have hV : VeryGeneral X fun x => ∀ p : MvPolynomial D.S K,
      evalAt (k := k) D.generators p ≠ 0 →
        x ∈ X.S.basicOpen (evalAt (k := k) D.generators p) := by
    apply VeryGeneral.ofCountable
    intro p
    let s := evalAt (k := k) D.generators p
    by_cases h : s = 0
    · exact ⟨fun _ => ∅,fun _ => ⟨isClosed_empty,Set.empty_ne_univ⟩,fun _ _ _ hn => (hn h).elim⟩
    have hn : ((X.S.basicOpen s) : Set X.S).Nonempty := by
      have : IsDomain Γ(X.S,D.U) := IsIntegral.component_integral D.U
      refine ⟨D.affine.fromSpec (⊥ : PrimeSpectrum Γ(X.S,D.U)),?_⟩
      change (⊥ : PrimeSpectrum Γ(X.S,D.U)) ∈ D.affine.fromSpec ⁻¹ᵁ X.S.basicOpen s
      rw [D.affine.fromSpec_preimage_basicOpen]
      exact h
    exact (VeryGeneral.ofOpen (X := X) _ hn).imp fun _ h _ => h
  have hu : VeryGeneral X fun x => IsClosed ({x} : Set X.S) ∧ x ∈ D.U := by
    obtain ⟨Z,hZ,hh⟩ := VeryGeneral.ofOpen (X := X) D.U (Set.nonempty_coe_sort.mp D.nonempty)
    exact ⟨Z,hZ,fun x hx h => ⟨hx,hh x hx h⟩⟩
  apply (hu.inter hV).imp
  rintro x ⟨⟨hx,h⟩,hp⟩
  obtain ⟨e,he⟩ := D.pointInChart x hx h
  refine ⟨e,he,fun p => ?_⟩
  rw [← apply_evalAt]
  refine ⟨fun h => by_contra fun hn => ?_,fun h => by rw [h,map_zero]⟩
  exact ((D.basicEquivalence e _).mp (he.symm ▸ hp p hn)) h

theorem transportedPoint {σ : k ≃ₐ[K] k} (A : FieldAction σ.symm.toRingEquiv X)
    (h : ∀ z ∈ D.functions, A.τ z = z) (e e' : Γ(X.S,D.U) →ₐ[k] k)
    (he : ∀ i, σ (e (D.generators i)) = e' (D.generators i)) :
    A.f (D.affine.fromSpec (pointEval e)) = D.affine.fromSpec (pointEval e') := by
  obtain ⟨r,hr,ha⟩ := A.onChart D h
  have hx (z : Γ(X.S,D.U)) : e (r z) = σ.symm (e' z) := by
    have hz : z ∈ Algebra.adjoin k (Set.range D.generators) := by rw [D.generates];trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have eq : r (D.generators i) = D.generators i :=
        D.injective ((hr _).symm.trans (h _ ⟨_,i.property,rfl⟩))
      rw [eq,← he,σ.symm_apply_apply]
    | algebraMap a =>
      have h : r (algebraMap k _ a) = algebraMap k _ (σ.symm a) := by
        apply D.injective
        rw [← hr,D.germ_map,A.comm,D.germ_map]
        rfl
      rw [h,e.commutes,e'.commutes]
      rfl
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | mul x y _ _ hx hy => simp only [map_mul,hx,hy]
  have eq : CommRingCat.ofHom r.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom e'.toRingHom ≫ CommRingCat.ofHom σ.symm.toAlgHom.toRingHom :=
    CommRingCat.hom_ext (RingHom.ext hx)
  erw [← Scheme.Hom.comp_apply,ha,Scheme.Hom.comp_apply]
  apply congrArg D.affine.fromSpec
  unfold pointEval
  erw [← Scheme.Hom.comp_apply,← Spec.map_comp,eq,Spec.map_comp,Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _)

end Coordinates
end BCHM.NV
end

/-! Selecting a parameter component with dense evaluation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k K : Type u} [Field k] [Field K] [Algebra K k]
variable {X B : Variety k}

theorem densePiece {E F : Type*} [TopologicalSpace E] [NoetherianSpace E]
    [TopologicalSpace F] [IrreducibleSpace F] (f : E → F) (S : Set E) (h : Dense (f '' S)) :
    ∃ V ⊆ S, IsIrreducible (closure V) ∧ Dense (f '' V) := by
  suffices aux : ∀ s : Closeds E, Dense (f '' (S ∩ s)) →
      ∃ V ⊆ S, IsIrreducible (closure V) ∧ Dense (f '' V) from
    aux ⊤ (by simpa using h)
  intro s
  apply wellFounded_lt.induction s
  clear s
  intro s ih hd
  by_cases hi : IsPreirreducible (closure (S ∩ s))
  · exact ⟨_,Set.inter_subset_left,⟨(Set.Nonempty.of_image hd.nonempty).closure,hi⟩,hd⟩
  simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hi
  obtain ⟨a,b,ha,hb,hab,hna,hnb⟩ := hi
  lift a to Closeds E using ha
  lift b to Closeds E using hb
  have hs : closure (S ∩ s) ⊆ (s : Set E) := closure_minimal Set.inter_subset_right s.isClosed
  have hl : s ⊓ a < s := inf_lt_left.mpr (fun h => hna (hs.trans h))
  have hr : s ⊓ b < s := inf_lt_left.mpr (fun h => hnb (hs.trans h))
  have he : (Set.univ : Set F) ⊆ closure (f '' (S ∩ (s ⊓ a : Closeds E))) ∪
      closure (f '' (S ∩ (s ⊓ b : Closeds E))) := by
    rw [← closure_union,← Set.image_union]
    intro y _
    refine closure_mono (Set.image_mono ?_) (hd y)
    intro x hx
    exact (hab (subset_closure hx)).elim (fun h => Or.inl ⟨hx.1,hx.2,h⟩)
      (fun h => Or.inr ⟨hx.1,hx.2,h⟩)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp
      (PreirreducibleSpace.isPreirreducible_univ : IsPreirreducible (Set.univ : Set F))
      _ _ isClosed_closure isClosed_closure he with h|h
  · exact ih _ hl fun y => h (Set.mem_univ y)
  · exact ih _ hr fun y => h (Set.mem_univ y)

variable {R : Type u} [CommRing R] [Algebra k R]

theorem evalOnOrbit {ι : Type u} (t : ι → R) (α : ι → k)
    (σ : k ≃ₐ[K] k) (e : R →ₐ[k] k) (h : ∀ i, e (t i) = σ (α i))
    (p : MvPolynomial ι K) :
    evalAt (k := k) t p ∈ (pointEval e).asIdeal ↔ aeval α p = 0 := by
  rw [pointEval_iff,apply_evalAt,show e ∘ t = σ ∘ α from funext h,← autom_eval]
  exact map_eq_zero_iff _ σ.injective

theorem fromEval [IsAlgClosed k] [Countable K] {ι : Type u} [Finite ι]
    (t : ι → R) (α : ι → k) (ρ : (k ≃ₐ[K] k) → R →ₐ[k] k)
    (hρ : ∀ σ i, ρ σ (t i) = σ (α i))
    (hu : ∀ e e' : R →ₐ[k] k, (∀ i, e (t i) = e' (t i)) → e = e')
    (g : B.S ⟶ Spec (.of R)) (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = B.toSpec)
    {V : Set (PrimeSpectrum R)} (hv : V.Nonempty)
    (hh : V ⊆ Set.range (fun σ => pointEval (ρ σ))) (he : Set.range g = closure V) :
    VeryGeneral B fun b => ∃ (w : Spec (.of k) ⟶ B.S) (σ : k ≃ₐ[K] k),
      w ≫ B.toSpec = 𝟙 _ ∧ w (genericPoint _) = b ∧
      w ≫ g = Spec.map (CommRingCat.ofHom (ρ σ).toRingHom) := by
  have hall : VeryGeneral B fun b => ∀ p : MvPolynomial ι K,
      evalAt (k := k) t p ∈ (g b).asIdeal ↔ aeval α p = 0 := by
    apply VeryGeneral.ofCountable
    intro p
    let r := evalAt (k := k) t p
    have h (y) (hy : y ∈ V) : r ∈ y.asIdeal ↔ aeval α p = 0 := by
      obtain ⟨σ,rfl⟩ := hh hy
      exact evalOnOrbit t α σ _ (hρ _) p
    by_cases hp : aeval α p = 0
    · have hz : V ⊆ PrimeSpectrum.zeroLocus ({r} : Set R) := by
        intro y hy
        exact Set.singleton_subset_iff.mpr ((h y hy).mpr hp)
      have hcl := closure_minimal hz (PrimeSpectrum.isClosed_zeroLocus _)
      refine ⟨fun _ => ∅,fun _ => ⟨isClosed_empty,Set.empty_ne_univ⟩,
        fun x _ _ => ⟨fun _ => hp,fun _ => ?_⟩⟩
      exact hcl (he.le (Set.mem_range_self x)) (Set.mem_singleton r)
    obtain ⟨x,hx⟩ := hv
    obtain ⟨b,rfl⟩ := he.ge (subset_closure hx)
    have hn : ((g ⁻¹ᵁ PrimeSpectrum.basicOpen r) : Set B.S).Nonempty :=
      ⟨b,fun h' => hp ((h _ hx).mp h')⟩
    exact (VeryGeneral.ofOpen (X := B) _ hn).imp fun _ h =>
      ⟨fun h' => (h h').elim,fun h' => (hp h').elim⟩
  obtain ⟨Z,hZ,h⟩ := hall
  refine ⟨Z,hZ,fun y hy hy' => ?_⟩
  have := NR.varietyFiniteType B
  let w := pointOfClosedPoint B.toSpec y hy
  have hw : w ≫ B.toSpec = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  obtain ⟨e,he⟩ := algPoint (w ≫ g) (by rw [Category.assoc,hg,hw])
  have hpt : pointEval e = g y := by
    unfold pointEval
    erw [he,Scheme.Hom.comp_apply]
    exact congrArg g (pointOfClosedPoint_apply _ _ _ _)
  obtain ⟨σ,hσ⟩ := tupleOrbit α (e ∘ t) (K := K) (fun p => by
    rw [← apply_evalAt,← pointEval_iff,hpt]
    exact (h y hy hy' p).symm)
  have eq : ρ σ = e := hu _ _ fun i => (hρ σ i).trans (hσ i)
  exact ⟨w,σ,hw,pointOfClosedPoint_apply _ _ _ _,by rw [eq,he]⟩

def coefficientSpace (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
    [IsDomain R] [Algebra.FiniteType k R] : Variety k := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr
    (show RingHom.FiniteType (algebraMap k R) from RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsLocallyNoetherian (Spec (.of R)) := LocallyOfFiniteType.isLocallyNoetherian p
  have h := isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform p
    (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom p inferInstance)
  exact ⟨Spec (.of R),p,h⟩

theorem orbitBase [IsAlgClosed k] [Countable K] [IsDomain R] [Algebra.FiniteType k R]
    {ι : Type u} [Finite ι] (t : ι → R) (α : ι → k) (ρ : (k ≃ₐ[K] k) → R →ₐ[k] k)
    (hρ : ∀ σ i, ρ σ (t i) = σ (α i))
    (hu : ∀ e e' : R →ₐ[k] k, (∀ i, e (t i) = e' (t i)) → e = e')
    (f : Spec (.of R) ⟶ X.S) (_hf : f ≫ X.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hd : DenseRange fun σ => f (pointEval (ρ σ))) :
    ∃ (B : Variety k) (g : B.S ⟶ Spec (.of R)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = B.toSpec ∧ DenseRange (g ≫ f) ∧
      VeryGeneral B fun b => ∃ (w : Spec (.of k) ⟶ B.S) (σ : k ≃ₐ[K] k),
        w ≫ B.toSpec = 𝟙 _ ∧ w (genericPoint _) = b ∧
          w ≫ g = Spec.map (CommRingCat.ofHom (ρ σ).toRingHom) := by
  let W := coefficientSpace k R
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  let S := Set.range (fun σ => pointEval (ρ σ))
  have hd' : Dense (f '' S) := by unfold S; erw [← Set.range_comp];exact hd
  obtain ⟨V,hv,hi,h⟩ := densePiece (E := W.S) f S hd'
  obtain ⟨x,hx⟩ := QuasiSober.sober hi isClosed_closure
  obtain ⟨B,g,hg,-,he⟩ := pointClosure (W := W) x
  have he' : Set.range g = closure V := he.trans hx.def
  refine ⟨B,g,hg.2,?_,fromEval t α ρ hρ hu g hg.2 (Set.Nonempty.of_image h.nonempty) hv he'⟩
  apply h.mono
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨z,rfl⟩ := he'.ge (subset_closure hy)
  exact ⟨z,rfl⟩

end BCHM.NV
end

/-! The locus of a tuple consisting of an affine point and finitely
many coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped Classical
universe u
namespace BCHM.NV
variable {k K : Type u} [Field k] [Field K] [Algebra K k]
variable {X : Variety k}
attribute [local instance] Coordinates.scalars

namespace Coordinates
variable (D : Coordinates X)

theorem evalConjugate (σ : k ≃ₐ[K] k) (A : FieldAction σ.symm.toRingEquiv X)
    (h : ∀ z ∈ D.functions, A.τ z = z) (e : Γ(X.S,D.U) →ₐ[k] k) :
    ∃ e' : Γ(X.S,D.U) →ₐ[k] k, ∀ i, σ (e (D.generators i)) = e' (D.generators i) := by
  obtain ⟨r,hr,_⟩ := A.onChart D h
  let f := σ.toAlgHom.toRingHom.comp (e.toRingHom.comp r.toRingHom)
  have hc (c : k) : f (algebraMap k _ c) = algebraMap k k c := by
    have h' : r (algebraMap k _ c) = algebraMap k _ (σ.symm c) := by
      apply D.injective
      rw [← hr,D.germ_map,A.comm,D.germ_map]
      rfl
    change σ (e (r _)) = _
    rw [h',e.commutes]
    exact σ.apply_symm_apply c
  refine ⟨{toRingHom := f,commutes' := hc},fun i => ?_⟩
  have h' : r (D.generators i) = D.generators i :=
    D.injective ((hr _).symm.trans (h _ ⟨_,i.property,rfl⟩))
  change _ = σ (e (r _))
  rw [h']

theorem denseConjugates [IsAlgClosed k] [Uncountable k] [Countable K]
    (e : Γ(X.S,D.U) →ₐ[k] k) (he : D.general K e)
    (q : (k ≃ₐ[K] k) → Γ(X.S,D.U) →ₐ[k] k)
    (hq : ∀ σ i, σ (e (D.generators i)) = q σ (D.generators i)) :
    DenseRange fun σ => D.affine.fromSpec (pointEval (q σ)) := by
  apply (D.genericCoordinates K).dense.mono
  rintro _ ⟨f,rfl,hf⟩
  obtain ⟨σ,hσ⟩ := tupleOrbit (e ∘ D.generators) (f ∘ D.generators)
    (K := K) fun p => (he p).trans (hf p).symm
  refine ⟨σ,?_⟩
  change D.affine.fromSpec (pointEval (q σ)) = _
  rw [show q σ = f from D.ext fun i => (hq σ i).symm.trans (hσ i)]

theorem orbitParameters [IsAlgClosed k] [Uncountable k] [Countable K]
    (e : Γ(X.S,D.U) →ₐ[k] k) (he : D.general K e)
    (q : (k ≃ₐ[K] k) → Γ(X.S,D.U) →ₐ[k] k)
    (hq : ∀ σ i, σ (e (D.generators i)) = q σ (D.generators i))
    {J : Type u} [Finite J] (c : J → k) :
    ∃ (B : Variety k) (x : B.S ⟶ X.S) (t : J → Γ(B.S,⊤)),
      x ≫ X.toSpec = B.toSpec ∧ DenseRange x ∧
      VeryGeneral B fun b => ∃ (w : Spec (.of k) ⟶ B.S) (σ : k ≃ₐ[K] k),
        w ≫ B.toSpec = 𝟙 _ ∧ w (genericPoint _) = b ∧
        x b = D.affine.fromSpec (pointEval (q σ)) ∧
        ∀ j, (Scheme.ΓSpecIso (.of k)).hom (w.appTop (t j)) = σ (c j) := by
  let A := Γ(X.S,D.U)
  let R := MvPolynomial J A
  have : IsDomain A := IsIntegral.component_integral D.U
  have : Algebra.FiniteType k A := ⟨D.S,D.generate⟩
  have : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := A)
    (inferInstanceAs (Algebra.FiniteType k A)) (inferInstanceAs (Algebra.FiniteType A R))
  let a := Spec.map (CommRingCat.ofHom (algebraMap A R))
  let f := a ≫ D.affine.fromSpec
  have hf : f ≫ X.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    unfold f a
    rw [Category.assoc,← D.over,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k A R).symm)
  let ρ (σ : k ≃ₐ[K] k) := MvPolynomial.aevalTower (q σ) (σ ∘ c)
  have ha (σ) : a (pointEval (ρ σ)) = pointEval (q σ) := by
    unfold a pointEval
    erw [← Scheme.Hom.comp_apply,← Spec.map_comp]
    have hx : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom (ρ σ).toRingHom =
        CommRingCat.ofHom (q σ).toRingHom :=
      CommRingCat.hom_ext (aevalTower_comp_algebraMap _ _)
    rw [hx]
  have hd : DenseRange fun σ => f (pointEval (ρ σ)) := by
    have h : (fun σ => f (pointEval (ρ σ))) =
        (fun σ => D.affine.fromSpec (pointEval (q σ))) := funext fun σ =>
      congrArg D.affine.fromSpec (ha σ)
    rw [h]
    exact D.denseConjugates e he q hq
  let α : D.S ⊕ J → k := Sum.elim (e ∘ D.generators) c
  let T : D.S ⊕ J → R := Sum.elim
    (fun i => MvPolynomial.C (D.generators i)) MvPolynomial.X
  have hρ (σ) (i) : ρ σ (T i) = σ (α i) := by
    cases i with
    | inl i => exact (aevalTower_C _ _ _).trans (hq σ i).symm
    | inr i => exact aevalTower_X _ _ _
  have hu (e e' : R →ₐ[k] k) (h : ∀ i, e (T i) = e' (T i)) : e = e' :=
    MvPolynomial.algHom_ext' (D.ext fun i => h (.inl i)) (fun j => h (.inr j))
  obtain ⟨B,g,hg,hd,h⟩ := orbitBase (X := X) T α ρ hρ hu f hf hd
  let t (j : J) := g.appTop ((Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j))
  refine ⟨B,g ≫ f,t,by rw [Category.assoc,hf,hg],hd,h.imp ?_⟩
  rintro _ ⟨w,σ,hw,rfl,he⟩
  refine ⟨w,σ,hw,rfl,?_,fun j => ?_⟩
  · erw [← Scheme.Hom.comp_apply,← Category.assoc,he,Scheme.Hom.comp_apply]
    rw [show genericPoint (Spec (.of k)) = (⊥ : PrimeSpectrum k) from Subsingleton.elim (α := PrimeSpectrum k) _ _]
    exact congrArg D.affine.fromSpec (ha σ)
  let r := CommRingCat.ofHom (ρ σ).toRingHom
  let y := (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.X j)
  have hx : r (MvPolynomial.X j) = σ (c j) := aevalTower_X _ _ _
  have hj : (Scheme.ΓSpecIso (.of k)).inv (σ (c j)) =
      (Spec.map r).appTop y := by
    rw [← hx]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality r)) (MvPolynomial.X j)
  change (Scheme.ΓSpecIso (.of k)).hom ((w ≫ g).appTop y) = _
  rw [he]
  change (Scheme.ΓSpecIso (.of k)).hom ((Spec.map r).appTop y) = _
  rw [← hj,← CommRingCat.comp_apply,Iso.inv_hom_id]
  rfl

end Coordinates
end BCHM.NV
end
