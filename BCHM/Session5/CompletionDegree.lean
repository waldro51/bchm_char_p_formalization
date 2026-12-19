module

public import BCHM.Session5.FieldGeometry
public import BCHM.Types.NefReduction
public import BCHM.Foundations
import BCHM.Session5.ProductSections
import BCHM.Session5.MovClosed
import BCHM.Session5.DimCurve
import BCHM.Session1.BBRestriction
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

/-! Degrees along the complete curve in a product are constant. Apply
flat specialization to the actual generic fibre over the first factor,
and see that each closed cycle consists of just one reduced component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Completion
open NV Session1
open Foundations hiding Regular
variable {k : Type u} [Field k] {X Y W C : Variety k}

theorem normalOfRegular (h : Regular X) : IsNormal X.S :=
  isNormal_of_isRegular _ (((isRegular_tfae X.S).out 1 2 rfl rfl).mpr ⟨inferInstance,h⟩)

theorem productRegular [PerfectField k] (P : Product X Y) (hx : Regular X) (hy : Regular Y) :
    Regular P.W := by
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType Y
  have : Smooth X.toSpec := smooth_of_isRegular_over_perfectField X.toSpec
    (((isRegular_tfae X.S).out 1 2 rfl rfl).mpr ⟨inferInstance,hx⟩)
  have : Smooth Y.toSpec := smooth_of_isRegular_over_perfectField Y.toSpec
    (((isRegular_tfae Y.S).out 1 2 rfl rfl).mpr ⟨inferInstance,hy⟩)
  have : Smooth P.fst := MorphismProperty.of_isPullback P.square.flip inferInstance
  have : Smooth P.W.toSpec := by rw [← P.overK]; infer_instance
  exact (((isRegular_tfae P.W.S).out 1 2 rfl rfl).mp
    (isRegular_of_smooth_over_field P.W.toSpec)).2

theorem firstProjective (P : Product X C) (hp : IsHProjective C.toSpec) :
    ProjectiveOver P.fst :=
  ⟨IsProjectiveMorphism.of_iso P.square.flip.isoPullback.symm (Iso.refl _)
    (by simp) (IsProjectiveMorphism.baseChange hp X.toSpec),P.overK⟩

attribute [local instance] Variety.scalars
open ScalarExtension

theorem genericCurve [IsAlgClosed k] (P : Product X C)
    (hs : Regular C) (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec) :
    Nonempty (GenericCurve P.fst) := by
  let f := X.S.fromSpecStalk (genericPoint X.S)
  let Z := extend X.F C
  have he : f ≫ X.toSpec = specMap (k:=k) X.F := by
    unfold f specMap
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc];simp]
    rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
    rfl
  have h : IsPullback (proj X.F C) Z.toSpec C.toSpec (f ≫ X.toSpec) := by
    rw [he]; exact square _ _
  let i := P.square.lift (Z.toSpec ≫ f) (proj X.F C) (by rw [Category.assoc,h.w])
  have hi : IsPullback i Z.toSpec P.fst f := (h.flip.of_bot' P.square).flip
  exact ⟨Z,i,hi,(dimExtend X.F C).trans hd,normalOfRegular (regularExtend X.F hs),
    IsProjectiveMorphism.of_iso hi.isoPullback.symm (Iso.refl _) (by simp)
      (IsProjectiveMorphism.baseChange (firstProjective P hp).1 f)⟩

theorem genericTrace {π : X.S ⟶ Y.S} (G : GenericCurve π) (D : Divisor X) :
    ∃ E, G.traces D E := by
  have : Mono G.i := G.cartesian.mono_fst_of_mono
  let a (P : Prime G.C) : ℝ :=
    if h : Order.coheight (G.i P.val) = 1 then D ⟨_,h⟩ else 0
  have ha (P : Prime G.C) (Q : Prime X) (he : G.i P.val = Q.val) : a P = D Q := by
    have h := he.symm ▸ Q.property
    unfold a
    rw [dite_eq_left h]
    exact congrArg D (Subtype.ext he)
  have hfin : (Function.support a).Finite := by
    let u : Prime G.C → X.S := fun P => G.i P.val
    have hi : Function.Injective u := G.i.injective.comp Subtype.val_injective
    refine ((D.support.finite_toSet.image Subtype.val).preimage hi.injOn).subset ?_
    intro P hp
    change a P ≠ 0 at hp
    unfold a at hp
    split at hp
    · exact ⟨_,Finsupp.mem_support_iff.mpr hp,rfl⟩
    contradiction
  exact ⟨Finsupp.ofSupportFinite a hfin,ha⟩

theorem degreeThrough [IsAlgClosed k] (hx : IsNormal X.S) (hc : IsNormal C.S)
    (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec)
    (j : C.S ⟶ X.S) [IsClosedImmersion j] (hjk : j ≫ X.toSpec = C.toSpec)
    (R : Curve X) (hr : AlgebraicGeometry.IsFinite R.f)
    (he : R.f (genericPoint R.T.S) = j (genericPoint C.S))
    (hb : ∀ z : R.T.F, ∃ f : X.F, RestrictsFunction R.f f z)
    {D : Divisor X} {E : Divisor C} (hj : RestrictsCartier j D E) :
    degree R D = E.sum (fun _ t => t) := by
  have him : Set.range R.f ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    have h := (genericPoint_specializes z).map R.f.continuous
    rw [he] at h
    exact h.mem_closed j.isClosedEmbedding.isClosed_range (Set.mem_range_self _)
  obtain ⟨g,hg⟩ := closedFactor j him
  have : AlgebraicGeometry.IsFinite g :=
    have : AlgebraicGeometry.IsFinite (g ≫ j) := by rw [hg]; exact hr
    AlgebraicGeometry.IsFinite.of_comp g j
  let η := genericPoint R.T.S
  have he' : g η = genericPoint C.S := j.isClosedEmbedding.injective
    ((congrArg (fun t : R.T.S ⟶ X.S => t η) hg).trans he)
  have hgs : Function.Surjective g := by
    intro x
    exact (genericPoint_specializes x).mem_closed
      (g.isClosedMap.isClosed_range) ⟨η,he'⟩
  have hs : Function.Surjective (g.stalkMap η) := by
    have hs : Function.Surjective ((g ≫ j).stalkMap η) := by
      rw [hg]
      intro z
      obtain ⟨_,a,_,ha⟩ := hb z
      exact ⟨a,ha⟩
    rw [Scheme.Hom.stalkMap_comp] at hs
    exact Function.Surjective.of_comp hs
  have hex (x : C.S) (h : g η = x) :
      ∃ e : C.S.presheaf.stalk x →+* R.T.F, Function.Surjective e ∧
        R.T.S.fromSpecStalk η ≫ g = Spec.map (CommRingCat.ofHom e) ≫ C.S.fromSpecStalk x := by
    subst x
    exact ⟨(g.stalkMap η).hom,hs,(Scheme.SpecMap_stalkMap_fromSpecStalk g).symm⟩
  obtain ⟨e,hes,hec⟩ := hex _ he'
  have hgk : g ≫ C.toSpec = R.T.toSpec := by rw [← hjk,← Category.assoc,hg,R.overK]
  obtain ⟨G,hG⟩ := restrictCartier_exists hx R.f hj.1
  have hdeg := finiteCurveDegree hc R.normal hd R.dim hp R.proper g inferInstance hgs hgk e hec
    E G (restrictCartierThrough hx hj (by rw [hg]; exact hG))
  let := e.toAlgebra
  have hfin : Module.finrank C.F R.T.F = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨e.injective,hes⟩
  rw [hfin,Nat.cast_one,one_mul,Dimension.CurveTheory.degreeTotal R.proper R.dim,
    Dimension.CurveTheory.degreeTotal hp hd] at hdeg
  exact ((degreeRestriction R D (realCartier hj.1) hx).2 G
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,by simp,by simp⟩).trans hdeg

theorem degreeOfCycle [IsAlgClosed k] (P : Product X C)
    (hs : Regular C) (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec)
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) (hi : IsIso (P.fst.fiberι x ≫ P.snd))
    {n : ℕ} (F : FibreCycle P.fst x n) (D : Divisor P.W) (hD : Cartier D) :
    ∃ E, P.atFirst D x E ∧ E.sum (fun _ t => t) = F.total D := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let f := P.fst.fiberι x
  have : IsClosedImmersion f :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback P.fst (X.S.fromSpecResidueField x)).flip
      inferInstance
  let q := f ≫ P.snd
  let j := inv q ≫ f
  have : AlgebraicGeometry.IsIntegral (P.fst.fiber x) := AlgebraicGeometry.IsIntegral.of_isIso (inv q)
  have hj : j ≫ P.snd = 𝟙 _ := by rw [show j = _ from rfl,Category.assoc]; exact IsIso.inv_hom_id q
  have hjx (t) : P.fst (j t) = x := by
    change j t ∈ P.fst ⁻¹' {x}
    rw [← P.fst.range_fiberι]
    exact Set.mem_range_self _
  have hjk : j ≫ P.W.toSpec = C.toSpec := by
    rw [← P.overK,P.square.w,← Category.assoc,hj,Category.id_comp]
  have h := F.components
  rw [irreducibleComponents_eq_singleton] at h
  have hη (i) : F.pt i = genericPoint (P.fst.fiber x) := by
    have he : closure ({F.pt i} : Set (P.fst.fiber x)) = Set.univ :=
      (Set.mem_singleton_iff.mp (h ▸ Set.mem_range_self i))
    exact ((specializes_iff_mem_closure.mpr (show genericPoint _ ∈ closure {F.pt i} from
      he.symm ▸ Set.mem_univ _)).antisymm (genericPoint_specializes _)).eq
  obtain ⟨i,_⟩ := (show Set.univ ∈ Set.range (fun i => closure ({F.pt i} : Set (P.fst.fiber x))) by
    rw [h]; exact Set.mem_singleton _)
  obtain ⟨E,hE⟩ := restrictCartier_exists P.normal j hD
  refine ⟨E,⟨j,hj,hjx,hE⟩,?_⟩
  unfold FibreCycle.total
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun l _ hne =>
    (hne (F.distinct ((hη l).trans (hη i).symm))).elim)]
  have hlen : Module.length ((P.fst.fiber x).presheaf.stalk (F.pt i))
      ((P.fst.fiber x).presheaf.stalk (F.pt i)) = 1 := by
    rw [hη]
    exact Module.length_eq_one (P.fst.fiber x).functionField (P.fst.fiber x).functionField
  dsimp only
  rw [hlen,ENat.toNat_one,Nat.cast_one,one_mul]
  refine (degreeThrough P.normal (normalOfRegular hs) hd hp j hjk (F.curves i) (F.finite i)
    ?_ (F.birational i) hE).symm
  rw [F.generic,hη]
  exact congrArg f (genericPoint_eq_of_isOpenImmersion (inv q)).symm

theorem constantDegree [IsAlgClosed k] (P : Product X C)
    (hs : Regular C) (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec)
    (D : Divisor P.W) (hD : Cartier D) :
    ∃ d : ℝ, ∀ x : X.S, IsClosed ({x} : Set X.S) →
      ∃ E, P.atFirst D x E ∧ E.sum (fun _ t => t) = d := by
  have : Surjective C.toSpec := ⟨fun _ => ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  have hf : Flat P.fst := MorphismProperty.of_isPullback P.square.flip inferInstance
  have hs' : Surjective P.fst := MorphismProperty.of_isPullback P.square.flip inferInstance
  obtain ⟨G⟩ := genericCurve P hs hd hp
  obtain ⟨E,he⟩ := genericTrace G D
  refine ⟨curveDegree E,fun x hx => ?_⟩
  obtain ⟨n,F,hF⟩ := flatDegree P.normal (firstProjective P hp) hf hs'.surj G D E hD he x hx
  obtain ⟨A,hA,heq⟩ := degreeOfCycle P hs hd hp hx (P.fibreSnd x hx) F D hD
  exact ⟨A,hA,heq.trans hF.symm⟩

end BCHM.NR.Completion
end
