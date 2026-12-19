module

public import BCHM.Session2.ResolutionPencilDiagram
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.FlipPositivity
import BCHM.Session3.OpenDiscrepancy
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Work over the given affine chart. The chart map is an open
immersion of schemes, so we put the induced structure morphism on its
source and on the finite normalization lying over the chart. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {X Y Z W U R : Variety k}

theorem normal (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hx : IsNormal X.S) :
    IsNormal Y.S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro x
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsDomain (Y.S.presheaf.stalk x) :=
    Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

theorem affine (j : Z.S ⟶ W.S) [IsOpenImmersion j] {O : W.S.affineOpens}
    (ho : Set.range j = (O.1 : Set W.S)) : IsAffine Z.S := by
  have he : j.opensRange = O.1 := SetLike.coe_injective ho
  have : IsAffine j.opensRange.toScheme := by rw [he]; exact O.2
  exact IsAffine.of_isIso j.isoOpensRange.hom

abbrev chart (j : Z.S ⟶ W.S) [IsOpenImmersion j] : Variety k := by
  have := Z.compact
  have : AlgebraicGeometry.IsNoetherian Z.S := {}
  have : QuasiCompact j := quasiCompact_of_compactSpace _
  refine ⟨Z.S,j ≫ W.toSpec,?_⟩
  obtain ⟨n,i,hi,hq,he⟩ := W.quasiProjective
  exact ⟨n,j ≫ i,inferInstance,inferInstance,by rw [Category.assoc,he]⟩

abbrev overSource (f : U.S ⟶ Z.S) (hf : IsProjectiveMorphism f) : Variety k :=
  ⟨U.S,f ≫ Z.toSpec,Resolution.quasiProjective_comp (X := Z) f hf⟩

theorem base (π : X.S ⟶ W.S) (hp : ProjectiveOver π)
    (j : Z.S ⟶ W.S) [IsOpenImmersion j] (hj : j ≫ W.toSpec = Z.toSpec)
    (h : π (genericPoint X.S) ∈ Set.range j) :
    ∃ (R : Variety k) (i : R.S ⟶ X.S) (q : R.S ⟶ Z.S), IsOpenImmersion i ∧
      i ≫ X.toSpec = R.toSpec ∧ ProjectiveOver q ∧ i ≫ π = q ≫ j ∧
      Set.range i = π ⁻¹' Set.range j := by
  let i := pullback.fst π j
  let q := pullback.snd π j
  have hi : IsOpenImmersion i := inferInstance
  have hr : Set.range i = π ⁻¹' Set.range j := Scheme.Pullback.range_fst _ _
  have hm : genericPoint X.S ∈ Set.range i := by rw [hr]; exact h
  have hn : Nonempty (pullback π j : Scheme.{u}) := ⟨hm.choose⟩
  have := isIntegral_of_isOpenImmersion i
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have hq : IsProjectiveMorphism q := IsProjectiveMorphism.baseChange hp.1 j
  let R : Variety k := ⟨pullback π j,q ≫ Z.toSpec,Resolution.quasiProjective_comp q hq⟩
  refine ⟨R,i,q,hi,?_,⟨hq,rfl⟩,pullback.condition,hr⟩
  change i ≫ X.toSpec = q ≫ Z.toSpec
  rw [← hp.2,← hj,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ W.toSpec) pullback.condition

theorem openRestriction (i : Y.S ⟶ X.S) [IsOpenImmersion i] {H : Divisor X}
    (hh : QCartier H) {G : Divisor Y} (hg : ∀ Q, G Q = H (Open.prime i Q)) :
    Restriction i H G := by
  have := Open.dominant i
  obtain ⟨m,hm,hc⟩ := hh
  have h : Open.divisor i (m • H) = m • G := by
    ext Q
    simp only [Open.coeff,Finsupp.nsmul_apply,hg]
  refine ⟨m,hm,hc,h ▸ Open.cartier i hc,fun Q => ?_⟩
  obtain ⟨V,t,hv,ht,he⟩ := hc (i Q.val)
  refine ⟨t,dominantFunctionFieldMap i t,⟨V,hv,ht,he⟩,restrictsDominant i _,
    (map_ne_zero _).mpr ht,?_⟩
  rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,hg]
  have he' := he (Open.prime i Q) hv
  rw [Finsupp.nsmul_apply,nsmul_eq_mul] at he'
  exact he'

variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
  {G : Cut C} {B : Pencil J} {T : PencilModel B G}

theorem overBase (ht : T.Compares) {j : Z.S ⟶ B.V.S} [IsOpenImmersion j]
    (a : Modification Y Z) (e : B.Y.F ≃+* Y.F)
    (he : ∀ t, RestrictsFunction (a.f ≫ j) t (e (B.f.pull t)))
    {L : Prime Y} (hl : B.f.f B.E.val = j (a.f L.val)) (ν : Normalization L U)
    (σ : T.U.F ≃+* U.F)
    (hσ : ∀ t s, RestrictsFunction T.ν.ι t s → RestrictsFunction ν.ι (e t) (σ s))
    (i : R.S ⟶ T.R.T.S) [IsOpenImmersion i] [IsDominant i]
    (q : R.S ⟶ Z.S) (hq : ProjectiveOver q) (h : i ≫ T.π = q ≫ j) :
    ∃ (F : Variety k) (c : Modification F R) (d : Modification F U),
      IsNormal F.S ∧ c.f ≫ q = d.f ≫ ν.ι ≫ a.f ∧
      ∀ s, c.pull (dominantFunctionFieldMap i (T.field s)) = d.pull (σ s) := by
  let p := ν.ι ≫ a.f
  have := ν.finite
  have hp : ProjectiveOver p :=
    ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective ν.ι) a.projective.1,
      by rw [show p = ν.ι ≫ a.f from rfl,Category.assoc,a.projective.2,ν.overK]⟩
  let ι : T.R.T.F ≃+* R.F := RingEquiv.ofBijective _ (Open.open_bijective i)
  let τ := (σ.symm.trans T.field).trans ι
  have heq : (i ≫ T.π) (genericPoint R.S) = (ν.ι ≫ a.f ≫ j) (genericPoint U.S) := by
    simp only [Scheme.Hom.comp_apply,genericPoint_eq_of_isOpenImmersion i,
      PencilRoots.generic ht,hl,ν.generic]
  have he' := spec (i ≫ T.π) (ν.ι ≫ a.f ≫ j) τ heq (restricted ht a e he hl ν σ hσ i)
  have hh : generic R ≫ q = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ generic U ≫ p := by
    apply (cancel_mono j).mp
    simp only [Category.assoc,p,← h]
    exact he'
  obtain ⟨F,c,d,hF,hcd,heq⟩ := common q p hq hp τ hh
  refine ⟨F,c,d,hF,hcd,fun s => ?_⟩
  have h' := heq (σ s)
  change c.pull (dominantFunctionFieldMap i (T.field (σ.symm (σ s)))) = _ at h'
  rwa [σ.symm_apply_apply] at h'

end BCHM.Comparison.PencilGraph
end
end
