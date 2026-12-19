module

public import BCHM.Session5.MovRows
public import BCHM.Session5.IncidenceOpen
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The closed locus cut out by rows of equations with varying coefficients.
Over a closed parameter the projection onto X is injective, and a
parametrization of the image gives a parametrization of the entire fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U B : Variety k} {π : X.S ⟶ U.S}

theorem universalFamily (hπ : ProjectiveOver π) (β : B.S ⟶ U.S)
    (hk : β ≫ U.toSpec = B.toSpec) {m : ℕ} (D : Fin m → Row X)
    (c : ∀ i, Fin (D i).n → Γ(B.S,⊤)) :
    ∃ Z : Set (pullback π β : Scheme.{u}), IsClosed Z ∧
      ∀ b : Spec (.of k) ⟶ B.S, b ≫ B.toSpec = 𝟙 _ → ∀ w,
        pullback.snd π β w = b (genericPoint _) →
        (w ∈ Z ↔ pullback.fst π β w ∈ Row.closedSet D
          (fun i j => (Scheme.ΓSpecIso (.of k)).hom (b.appTop (c i j)))) := by
  let Y : Scheme.{u} := pullback π β
  let f := pullback.fst π β
  let g := pullback.snd π β
  let O (i) := Y.basicOpen ((D i).family f g (c i))
  have he : f ≫ X.toSpec = g ≫ B.toSpec := by
    unfold f g
    rw [← hπ.2,← hk,← Category.assoc,pullback.condition,Category.assoc]
  refine ⟨(⋃ i, (O i : Set Y))ᶜ,(isOpen_iUnion fun i => (O i).isOpen).isClosed_compl,?_⟩
  intro b hb w hw
  simp only [Row.closedSet,Set.mem_compl_iff,Set.mem_iUnion]
  exact not_congr (exists_congr fun i => (D i).preimage f g (c i) he b hb w hw)

open Scheme.IdealSheafData in
theorem factorReduced {S T Y : Scheme.{u}} [IsReduced S] (i : T ⟶ Y) [IsClosedImmersion i]
    (f : S ⟶ Y) (h : Set.range f ⊆ Set.range i) : ∃ q : S ⟶ T, q ≫ i = f := by
  have he : i.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact h.trans i.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac i f he⟩

set_option maxHeartbeats 1500000 in
theorem pointSection [IsAlgClosed k] (B : Variety k) (b : B.S) (hb : IsClosed ({b} : Set B.S)) :
    ∃ s : Spec (.of k) ⟶ B.S, s ≫ B.toSpec = 𝟙 _ ∧ ∀ u, s u = b := by
  have := NR.varietyFiniteType B
  let r := B.S.fromSpecResidueField b
  have : IsIso (r ≫ B.toSpec) := by
    rw [show r ≫ B.toSpec = _ from (SpecMap_residueFieldIsoBase_inv B.toSpec b hb).symm]
    infer_instance
  exact ⟨inv (r ≫ B.toSpec) ≫ r,by rw [Category.assoc,IsIso.inv_hom_id],
    fun y => by
      rw [Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _⟩

theorem injectiveOverClosed [IsAlgClosed k] (π : X.S ⟶ U.S) (β : B.S ⟶ U.S)
    (hk : β ≫ U.toSpec = B.toSpec) (b : B.S) (hb : IsClosed ({b} : Set B.S)) :
    Set.InjOn (pullback.fst π β) (pullback.snd π β ⁻¹' {b}) := by
  obtain ⟨s,hs,hb'⟩ := pointSection B b hb
  let f := pullback.fst π β
  let g := pullback.snd π β
  have hsec : (s ≫ β) ≫ U.toSpec = 𝟙 _ := by rw [Category.assoc,hk,hs]
  have hi := isClosedImmersion_of_comp_eq_id U.toSpec (s ≫ β) hsec
  have inj : Set.InjOn f (g ⁻¹' {b}) := by
    let i := pullback.snd s g
    have H := (IsPullback.of_hasPullback s g).paste_vert
      (IsPullback.of_hasPullback π β).flip
    have : IsClosedImmersion (i ≫ f) := MorphismProperty.of_isPullback H hi
    have hr : g ⁻¹' {b} ⊆ Set.range i := by
      intro w hw
      obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := s) (g := g) (genericPoint _) w ((hb' _).trans (show g w = b from hw).symm)
      exact ⟨z,hz⟩
    intro w hw t ht h
    obtain ⟨w,rfl⟩ := hr hw
    obtain ⟨t,rfl⟩ := hr ht
    exact congrArg i ((i ≫ f).isClosedEmbedding.injective h)
  exact inj

theorem overClosedParameter [IsAlgClosed k] (hπ : ProjectiveOver π) (β : B.S ⟶ U.S)
    (hk : β ≫ U.toSpec = B.toSpec) (Z : Set (pullback π β : Scheme.{u})) (b : B.S)
    (hb : IsClosed ({b} : Set B.S)) (C : Curve X)
    (hc : Set.range C.f = pullback.fst π β '' (Z ∩ (pullback.snd π β ⁻¹' {b}))) :
    ∃ j : C.T.S ⟶ pullback π β, j ≫ pullback.fst π β = C.f ∧
      Set.range j = Z ∩ (pullback.snd π β ⁻¹' {b}) := by
  obtain ⟨s,hs,hb'⟩ := pointSection B b hb
  let f := pullback.fst π β
  let g := pullback.snd π β
  have he (w : (pullback π β : Scheme.{u})) : π (f w) = β (g w) :=
    congrArg (fun l : pullback π β ⟶ U.S => l w) pullback.condition
  have hsec : (s ≫ β) ≫ U.toSpec = 𝟙 _ := by rw [Category.assoc,hk,hs]
  have hi := isClosedImmersion_of_comp_eq_id U.toSpec (s ≫ β) hsec
  have hf : Set.range (C.f ≫ π) ⊆ Set.range (s ≫ β) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨w,⟨_,hw⟩,hw'⟩ := hc.le (Set.mem_range_self x)
    refine ⟨genericPoint _,?_⟩
    change β (s _) = π (C.f x)
    rw [hb',← hw']
    exact (congrArg β (show g w = b from hw).symm).trans (he w).symm
  obtain ⟨u,hu⟩ := factorReduced (s ≫ β) (C.f ≫ π) hf
  let j := pullback.lift C.f (u ≫ s) (by rw [Category.assoc,hu] : C.f ≫ π = (u ≫ s) ≫ β)
  have hj : j ≫ f = C.f := pullback.lift_fst _ _ _
  have hj' : j ≫ g = u ≫ s := pullback.lift_snd _ _ _
  have eq₁ (x : C.T.S) : f (j x) = C.f x := congrArg (fun l : C.T.S ⟶ X.S => l x) hj
  have eq₂ (x : C.T.S) : g (j x) = b :=
    (congrArg (fun l : C.T.S ⟶ B.S => l x) hj').trans (hb' _)
  have inj := injectiveOverClosed π β hk b hb
  refine ⟨j,hj,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨w,hw,he'⟩ := hc.le (Set.mem_range_self x)
    exact (inj hw.2 (show j x ∈ g ⁻¹' {b} from eq₂ x)
      (he'.trans (eq₁ x).symm)) ▸ hw
  · intro w hw
    obtain ⟨x,hx⟩ := hc.ge (Set.mem_image_of_mem f hw)
    exact ⟨x,inj (show j x ∈ g ⁻¹' {b} from eq₂ x) hw.2 ((eq₁ x).trans hx)⟩

end BCHM.NV
end
