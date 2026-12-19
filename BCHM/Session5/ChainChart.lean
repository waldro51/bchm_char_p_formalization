module

public import BCHM.Session5.ChainPath
public import BCHM.Session5.FieldModel
public import BCHM.Session5.MovActions
public import BCHM.Session5.Universal
import BCHM.Session5.FieldGeometry
import BCHM.Session2.ResolutionGraph

/-! An integral chart for a finite diagram of function-field points.
Taking the reduced closure in products works without separability. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X Y : Variety k}
attribute [local instance] Variety.scalars

theorem fieldScalars (x : X.F →ₐ[k] Ω) :
    fieldPoint x ≫ X.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
  rw [fieldPoint,Category.assoc,genericScalars,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun t => x.commutes t)

theorem denseField (x : X.F →ₐ[k] Ω) : DenseRange (fieldPoint x) := by
  intro w
  apply (genericPoint_specializes w).mem_closed isClosed_closure
  exact subset_closure ⟨IsLocalRing.closedPoint Ω,fieldPoint_apply x _⟩

theorem denseProjection {D : Variety k} {δ : Spec (.of Ω) ⟶ D.S}
    {p : D.S ⟶ X.S} {x : X.F →ₐ[k] Ω} (h : δ ≫ p = fieldPoint x) : DenseRange p := by
  intro w
  have hd := denseField x w
  rw [← h] at hd
  exact closure_mono (by rintro _ ⟨a,rfl⟩; exact ⟨δ a,rfl⟩) hd

theorem quasiClosed {S T Z : Scheme.{u}} (i : T ⟶ S) [IsClosedImmersion i]
    (p : S ⟶ Z) (hp : Stacks.HProjective.IsHQuasiProjective p) :
    Stacks.HProjective.IsHQuasiProjective (i ≫ p) := by
  obtain ⟨n,j,hj,hqc,rfl⟩ := hp
  rw [← Category.assoc]
  apply Stacks.HProjective.isHQuasiProjective_comp_of_isHProjective (i ≫ j)
    (Stacks.HProjective.isHProjective_over n Z)
  rw [Category.assoc]
  infer_instance

set_option maxHeartbeats 900000 in
theorem join {D : Variety k} (δ : Spec (.of Ω) ⟶ D.S)
    (hδ : δ ≫ D.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (x : X.F →ₐ[k] Ω) :
    ∃ (T : Variety k) (a : Spec (.of Ω) ⟶ T.S) (p : T.S ⟶ D.S) (q : T.S ⟶ X.S),
      DenseRange a ∧ p ≫ D.toSpec = T.toSpec ∧ q ≫ X.toSpec = T.toSpec ∧
      a ≫ p = δ ∧ a ≫ q = fieldPoint x := by
  let f := pullback.lift (fieldPoint x) δ ((fieldScalars x).trans hδ.symm)
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range f))
  let i := I.subschemeι
  have hi : Set.range i = closure (Set.range f) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hir : IsIrreducible (Set.range i) := by
    rw [hi,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ f.continuous.continuousOn).closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ hir
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let r := pullback.snd X.toSpec D.toSpec
  have := varietyFiniteType X
  have := varietyFiniteType D
  have : IsLocallyNoetherian (pullback X.toSpec D.toSpec) := LocallyOfFiniteType.isLocallyNoetherian r
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have hr := (isQuasiProjective_iff_hProjectiveIsQuasiProjective r).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective _
      (ScalarExtension.quasiProjectivePull X.toSpec X.quasiProjective D.toSpec))
  have hd := (isQuasiProjective_iff_hProjectiveIsQuasiProjective D.toSpec).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective _ D.quasiProjective)
  have hp := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform _
    ((isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mp
      (IsQuasiProjective.comp _ _ hr hd))
  let T : Variety k := ⟨I.subscheme,i ≫ r ≫ D.toSpec,quasiClosed i _ hp⟩
  obtain ⟨a,ha⟩ := factorReduced i f (subset_closure.trans hi.ge)
  refine ⟨T,a,i ≫ r,i ≫ pullback.fst _ _,?_,Category.assoc _ _ _,?_,?_,?_⟩
  · intro w
    rw [i.isClosedEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    change i w ∈ closure (Set.range (a ≫ i))
    rw [ha,← hi]
    exact Set.mem_range_self _
  · rw [Category.assoc,pullback.condition]
  · rw [← Category.assoc,ha]
    exact pullback.lift_snd _ _ _
  · rw [← Category.assoc,ha]
    exact pullback.lift_fst _ _ _

theorem realize {ι : Type*} [Finite ι] (V : ι → Variety k)
    (v : ∀ i, (V i).F →ₐ[k] Ω) (x : X.F →ₐ[k] Ω) :
    ∃ (D : Variety k) (δ : Spec (.of Ω) ⟶ D.S), DenseRange δ ∧
      δ ≫ D.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
      ∀ i, ∃ p : D.S ⟶ (V i).S, p ≫ (V i).toSpec = D.toSpec ∧ δ ≫ p = fieldPoint (v i) := by
  suffices h : ∀ s : Set ι, s.Finite →
      ∃ (D : Variety k) (δ : Spec (.of Ω) ⟶ D.S), DenseRange δ ∧
        δ ≫ D.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ∧
        ∀ i ∈ s, ∃ p : D.S ⟶ (V i).S, p ≫ (V i).toSpec = D.toSpec ∧ δ ≫ p = fieldPoint (v i) by
    obtain ⟨D,δ,hd,hk,hp⟩ := h Set.univ (Set.finite_univ)
    exact ⟨D,δ,hd,hk,fun i => hp i (Set.mem_univ _)⟩
  intro s hs
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨X,fieldPoint x,denseField x,fieldScalars x,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨B,b,_,hb,hp⟩ := ih
    obtain ⟨D,δ,p,q,hd,hk,hq,he,he'⟩ := join b hb (v i)
    refine ⟨D,δ,hd,by rw [← hk,← Category.assoc,he,hb],fun j hj => ?_⟩
    rcases Set.mem_insert_iff.mp hj with rfl|hj
    · exact ⟨q,hq,he'⟩
    obtain ⟨u,hu,hu'⟩ := hp j hj
    exact ⟨p ≫ u,by rw [Category.assoc,hu,hk],by rw [← Category.assoc,he,hu']⟩

end BCHM.NR.Links
end
