module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeNeTop

/-! Global sections of a proper scheme over an affine base and its relation of pairs. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.ConeStein

variable {k : Type u} [Field k] {P E T D : Scheme.{u}}

/-- The algebra structure induced by the morphism to the ground field. -/
def baseMap (b : P ⟶ Spec (.of k)) (f : E ⟶ P) : k →+* Γ(E,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ b).appTop).hom

theorem overBase (b : P ⟶ Spec (.of k)) (f : E ⟶ P) :
    E.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseMap b f)) = f ≫ b := by
  unfold baseMap
  rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  simp

theorem baseMap_eq (b : P ⟶ Spec (.of k)) (f : E ⟶ P) (v : E ⟶ T)
    (h : ∃ a : T ⟶ Spec (.of k), v ≫ a = f ≫ b) :
    (pullback.fst v v).appTop.hom.comp (baseMap b f) =
      (pullback.snd v v).appTop.hom.comp (baseMap b f) := by
  obtain ⟨a,ha⟩ := h
  unfold baseMap
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Category.assoc, Category.assoc,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
    ← ha, ← Category.assoc (pullback.fst v v), pullback.condition, Category.assoc]

private theorem finiteAppTop (f : E ⟶ P) [IsProper f] [IsAffine P] [IsLocallyNoetherian P] :
    f.appTop.hom.Finite :=
  Stacks.SteinFactorization.finite_app_of_isProper f ⊤ (isAffineOpen_top _)

private theorem stein (f : E ⟶ P) [IsProper f] [IsAffine P] [IsLocallyNoetherian P] :
    IsProper E.toSpecΓ ∧ GeometricallyConnected E.toSpecΓ := by
  let g := f.toNormalization
  have : IsFinite f.fromNormalization := Stacks.SteinFactorization.isFinite_fromNormalization f
  have : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  have : IsProper g := Stacks.SteinFactorization.isProper_toNormalization f
  have hg : GeometricallyConnected g := Stacks.SteinFactorization.geometricallyConnected_toNormalization f
  have : IsIso g.appTop := by
    have : IsIso g.c := Stacks.SteinFactorization.isIso_c_toNormalization_of_isProper f
    change IsIso (g.c.app (Opposite.op ⊤))
    infer_instance
  let e := f.normalization.toSpecΓ ≫ inv (Spec.map g.appTop)
  have he : g ≫ e = E.toSpecΓ := by
    rw [Scheme.toSpecΓ_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  have : IsIso e := by unfold e; infer_instance
  rw [← he]
  have h : IsPullback (𝟙 E) (g ≫ e) g (inv e) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact ⟨inferInstance,MorphismProperty.of_isPullback h hg⟩

variable (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine P] (f : E ⟶ P) [IsProper f]
include b f

theorem finiteType : (baseMap b f).FiniteType := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have hb : b.appTop.hom.FiniteType := by
    have h := b.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (le_refl _)
    change (b.appLE ⊤ (b ⁻¹ᵁ ⊤) (le_refl _)).hom.FiniteType at h
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h
  unfold baseMap
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact ((finiteAppTop f).to_finiteType.comp hb).comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2).to_finiteType

theorem noetherian : IsNoetherianRing Γ(E,⊤) := by
  let := (baseMap b f).toAlgebra
  have : Algebra.FiniteType k Γ(E,⊤) := finiteType b f
  exact Algebra.FiniteType.isNoetherianRing k _

theorem dim_ne_top : ringKrullDim Γ(E,⊤) ≠ ⊤ := by
  let := (baseMap b f).toAlgebra
  have : Algebra.FiniteType k Γ(E,⊤) := finiteType b f
  exact ringKrullDim_ne_top_of_finiteType (κ := k)

theorem finiteDim [Nontrivial Γ(E,⊤)] : FiniteRingKrullDim Γ(E,⊤) :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨fun e => zero_ne_one ((ringKrullDim_eq_bot_iff_subsingleton.mp e).elim _ _),dim_ne_top b f⟩

theorem proper : IsProper E.toSpecΓ := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  exact (stein f).1

theorem connected : GeometricallyConnected E.toSpecΓ := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  exact (stein f).2

theorem surjective : Surjective E.toSpecΓ := by
  have := connected b f
  infer_instance

/-- Finiteness over the smaller ring of sections of the base already suffices. -/
theorem finiteApp (h : D ⟶ E) [IsProper h] : h.appTop.hom.Finite := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have H := finiteAppTop (h ≫ f)
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at H
  exact H.of_comp_finite

theorem finiteFst (v : E ⟶ T) [IsFinite v] :
    (pullback.fst v v).appTop.hom.Finite :=
  finiteApp b f _

theorem finiteSnd (v : E ⟶ T) [IsFinite v] :
    (pullback.snd v v).appTop.hom.Finite :=
  finiteApp b f _

variable {K : Type u} [Field K]

omit b f in
theorem flip (v : E ⟶ T) (φ : Γ(pullback v v,⊤) →+* K) :
    ∃ ψ : Γ(pullback v v,⊤) →+* K,
      ψ.comp (pullback.fst v v).appTop.hom = φ.comp (pullback.snd v v).appTop.hom ∧
      ψ.comp (pullback.snd v v).appTop.hom = φ.comp (pullback.fst v v).appTop.hom := by
  refine ⟨φ.comp (pullbackSymmetry v v).hom.appTop.hom,?_,?_⟩ <;>
    rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop] <;> simp

variable [IsAlgClosed K]

/-- Every geometric point of the affine Stein factor lifts. Use a closed
point in the fibre, which is of finite type over an algebraically closed field. -/
theorem liftSpec (φ : Γ(E,⊤) →+* K) :
    ∃ s : Spec (.of K) ⟶ E, s ≫ E.toSpecΓ = Spec.map (CommRingCat.ofHom φ) := by
  have := proper b f
  have := surjective b f
  let u := Spec.map (CommRingCat.ofHom φ)
  let W := pullback E.toSpecΓ u
  let p : W ⟶ Spec (.of K) := pullback.snd E.toSpecΓ u
  have : Nonempty W := by
    obtain ⟨x,_⟩ := p.surjective (Nonempty.some inferInstance)
    exact ⟨x⟩
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := W)) isOpen_univ.isLocallyClosed
  let r := W.fromSpecResidueField x
  have : IsIso (r ≫ p) := by
    rw [show r ≫ p = _ from (SpecMap_residueFieldIsoBase_inv p x hx).symm]
    infer_instance
  refine ⟨inv (r ≫ p) ≫ r ≫ pullback.fst E.toSpecΓ u,?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc r,
    IsIso.inv_hom_id_assoc]

theorem lift (φ : Γ(E,⊤) →+* K) :
    ∃ s : Spec (.of K) ⟶ E, s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom φ := by
  obtain ⟨s,hs⟩ := liftSpec b f φ
  refine ⟨s,?_⟩
  have he := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← hs, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Category.assoc] at he
  exact (cancel_epi _).mp he

end BCHM.BPF.ConeStein
end
