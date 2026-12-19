module

public import BCHM.Session1.BoundedResolveCharts
import BCHM.Session1.BoundedDescent
import BCHM.Session1.BoundedGraphChange
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
/-! When coordinate ratios generate the ambient field, the projective
model of a tuple has exactly that field as its function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Resolve GraphChange
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {X : Variety k}
    {n : ℕ} {s : Fin n → F}

set_option maxHeartbeats 1300000 in
private theorem chart_range {w : Fin n → F} {b : Spec (.of F) ⟶ X.S}
    (C : Resolve.Chart k w b) (hb : b (closedPoint F) = genericPoint X.S)
    (ρ : X.F →ₐ[k] F)
    (hρ : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) = b) :
    Set.range w ⊆ Set.range ρ := by
  let i : Spec (.of X.F) ⟶ X.S := X.S.fromSpecStalk (genericPoint X.S)
  have hr : Set.range i ⊆ Set.range C.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (closedPoint X.F)]
    refine ⟨Spec.map (CommRingCat.ofHom C.f) (closedPoint F),?_⟩
    change (Spec.map (CommRingCat.ofHom C.f) ≫ C.ι) (closedPoint F) = _
    rw [C.generic,hb]
    exact Scheme.fromSpecStalk_closedPoint.symm
  obtain ⟨f,hf⟩ := Spec.map_surjective (IsOpenImmersion.lift C.ι i hr)
  have hh : f ≫ CommRingCat.ofHom ρ.toRingHom = CommRingCat.ofHom C.f := by
    apply Spec.map_injective
    apply (cancel_mono C.ι).mp
    erw [Spec.map_comp,Category.assoc,hf,IsOpenImmersion.lift_fac,C.generic]
    exact hρ
  intro x hx
  obtain ⟨a,rfl⟩ := C.image.ge (Algebra.subset_adjoin hx)
  exact ⟨f a,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) a⟩

set_option maxHeartbeats 1300000 in
theorem atlas_equiv (B : Atlas X s) (hb : B.b ≫ X.toSpec = Spec.map
    (CommRingCat.ofHom (algebraMap k F))) (hg : IntermediateField.adjoin k (ratios (Set.range s)) = ⊤) :
    ∃ e : F ≃ₐ[k] X.F,
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ B.b =
        X.S.fromSpecStalk (genericPoint X.S) := by
  obtain ⟨ρ,hρ⟩ := from_generic B.b B.gen
  have h : CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom ρ =
      CommRingCat.ofHom (algebraMap k F) := by
    apply Spec.map_injective
    rw [Spec.map_comp,← generic_map X,← Category.assoc,hρ,hb]
  let f : X.F →ₐ[k] F :=
    { ρ with commutes' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) }
  have hf : ⊤ ≤ f.fieldRange := by
    rw [← hg]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,_,rfl⟩
    exact chart_range (B.chart i) B.gen f hρ (Set.mem_range_self j)
  let e := AlgEquiv.ofBijective f ⟨f.injective,fun x => hf IntermediateField.mem_top⟩
  have he : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom e.symm.toRingEquiv.toRingHom =
      𝟙 X.S.functionField :=
    CommRingCat.hom_ext (RingHom.ext fun x => e.symm_apply_apply x)
  exact ⟨e.symm,by rw [← hρ,← Category.assoc,← Spec.map_comp,he];erw [Spec.map_id,Category.id_comp]⟩
theorem transport_atlas (B : Atlas X s) (e : F ≃ₐ[k] X.F)
    (he : Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ B.b =
        X.S.fromSpecStalk (genericPoint X.S)) :
    ∃ B' : Atlas X (e ∘ s), B'.b = X.S.fromSpecStalk (genericPoint X.S) := by
  let chart (j : Fin n) : Resolve.Chart k (fun l => e (s l) / e (s j))
      (X.S.fromSpecStalk (genericPoint X.S)) := by
    let C := B.chart j
    refine ⟨C.A,C.ι,C.openMap,e.toRingEquiv.toRingHom.comp C.f,e.injective.comp C.inj,?_,?_⟩
    · change Spec.map (CommRingCat.ofHom C.f ≫ CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _ = _
      rw [Spec.map_comp,Category.assoc,C.generic,he]
    change Set.range (e ∘ C.f) = _
    rw [Set.range_comp,C.image]
    have h : (fun l => e (s l) / e (s j)) = e.toAlgHom ∘ (fun l => s l / s j) :=
      funext fun l => (map_div₀ e (s l) (s j)).symm
    rw [h,Set.range_comp,Algebra.adjoin_image]
    rfl
  exact ⟨⟨_,Scheme.fromSpecStalk_closedPoint,chart,B.cover⟩,rfl⟩

theorem projective_model (k : Type u) [Field k] [Algebra k F]
    (s : Fin n → F) (hs : ∀ i, s i ≠ 0)
    (hg : IntermediateField.adjoin k (ratios (Set.range s)) = ⊤)
    (hn : 0 < n) :
    ∃ (X : Variety k) (e : F ≃ₐ[k] X.F) (H : Divisor X),
      IsHProjective X.toSpec ∧ Embedding H (e ∘ s) := by
  cases n with
  | zero => exact False.elim ((lt_irrefl 0) hn)
  | succ n =>
    obtain ⟨X,hX,B,hb⟩ := Resolve.coordinate_atlas_over k s hs
    obtain ⟨e,he⟩ := atlas_equiv B hb hg
    obtain ⟨B',hb'⟩ := transport_atlas B e he
    obtain ⟨H,hH⟩ := Resolve.embedded (fun i => (map_ne_zero_iff e e.injective).mpr (hs i)) B' hb'
    exact ⟨X,e,H,hX,hH⟩
end BCHM.Bounded.Index
end
