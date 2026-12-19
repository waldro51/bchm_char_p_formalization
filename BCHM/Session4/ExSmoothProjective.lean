module

public import BCHM.Types.Effective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.Weil
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Y W U : Variety k}
attribute [local instance] Variety.scalars

/- The valuative chart argument and proper-image argument are local
versions of NV.VeryAmple.projective and NV.projectiveImage from
BCHM.Session5.DropProjective. -/
private theorem veryAmpleValuationCentre {D : Divisor X} (h : NV.VeryAmple D)
    (A : ValuationSubring X.F) (ha : ∀ c : k, algebraMap k X.F c ∈ A) :
    ∃ l : Spec (.of A) ⟶ X.S, Spec.map (CommRingCat.ofHom (algebraMap A X.F)) ≫ l =
      X.S.fromSpecStalk (genericPoint X.S) := by
  obtain ⟨_,n,s,hs,hc,hg⟩ := h
  obtain ⟨b,_⟩ := hc (genericPoint X.S)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => A.valuation (s j))
    ⟨b,Finset.mem_univ _⟩
  obtain ⟨O,hO,ho,_,he⟩ := hg i
  let C : Subalgebra k X.F := { A.toSubring with algebraMap_mem' := ha }
  have hle : Algebra.adjoin k (Set.range fun j => s j / s i) ≤ C := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    change s j / s i ∈ A
    rw [← A.valuation_le_one_iff,map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr (hs i).1)]
    exact hi j (Finset.mem_univ j)
  have hm (t : Γ(X.S,O)) : X.S.germToFunctionField O t ∈ A := by
    apply hle
    exact he.le (Set.mem_range_self t)
  let v := CommRingCat.ofHom ((X.S.germToFunctionField O).hom.codRestrict A.toSubring hm)
  refine ⟨Spec.map v ≫ ho.fromSpec,?_⟩
  rw [← Spec.map_comp_assoc]
  have hη : genericPoint X.S ∈ O := (genericPoint_spec X.S).mem_open_set_iff O.isOpen
    |>.mpr (by obtain ⟨x,hx⟩ := hO; exact ⟨x,trivial,hx⟩)
  exact ho.fromSpecStalk_eq_fromSpecStalk hη

set_option backward.isDefEq.respectTransparency.types false in
private theorem veryAmpleImageClosed {D : Divisor X} (h : NV.VeryAmple D)
    {T : Scheme.{u}} [T.IsSeparated] (i : X.S ⟶ T)
    (g : T ⟶ Spec (.of k)) (he : i ≫ g = X.toSpec) :
    IsClosed (Set.range i) := by
  apply isClosed_of_closure_subset
  intro y hy
  let η := genericPoint X.S
  have hη : i η ⤳ y := specializes_iff_mem_closure.mpr
    (closure_minimal (s := Set.range i) (by
      rintro _ ⟨x,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map i.continuous))
      isClosed_closure hy)
  let f : T.presheaf.stalk y ⟶ X.S.functionField :=
    T.presheaf.stalkSpecializes hη ≫ i.stalkMap η
  obtain ⟨A,hA,hlocal⟩ := exists_factor_valuationRing f.hom
  have ha (c : k) : algebraMap k X.F c ∈ A := by
    let r := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
    change X.S.germToFunctionField ⊤ (X.toSpec.appTop r) ∈ A
    rw [← he]
    have h' := hA (T.presheaf.germ ⊤ y trivial (g.appTop r))
    change (T.presheaf.germ ⊤ y trivial ≫ T.presheaf.stalkSpecializes hη ≫
      i.stalkMap η) (g.appTop r) ∈ A at h'
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc,Scheme.Hom.germ_stalkMap] at h'
    exact h'
  let v : T.presheaf.stalk y ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (f.hom.codRestrict A.toSubring hA)
  let b := CommRingCat.ofHom (algebraMap A X.F)
  have hd : IsDominant (Spec.map b) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap A X.F))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le
  obtain ⟨l,hl⟩ := veryAmpleValuationCentre h A ha
  have hv : Spec.map v ≫ T.fromSpecStalk y = l ≫ i := by
    apply ext_of_isDominant (Spec.map b)
    rw [← Category.assoc (Spec.map b) l,hl,← Spec.map_comp_assoc,
      show v ≫ b = f from rfl]
    unfold f
    rw [Spec.map_comp_assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hv' := congrArg (fun j : Spec (.of A) ⟶ T => j (closedPoint A)) hv
  change T.fromSpecStalk y (Spec.map v (closedPoint A)) = i (l (closedPoint A)) at hv'
  have hlocal' : IsLocalHom v.hom := hlocal
  erw [Spec_closedPoint,Scheme.fromSpecStalk_closedPoint] at hv'
  exact ⟨_,hv'.symm⟩

private theorem projectiveOfVeryAmpleCharts {D : Divisor X} (h : NV.VeryAmple D) : IsHProjective X.toSpec := by
  obtain ⟨n,i,hi,_,he⟩ := X.quasiProjective
  let g := (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k))
  have : IsProper g := isProper_projectiveSpaceOver n (Spec (.of k))
  have : (projectiveSpaceOver n (Spec (.of k))).IsSeparated := by
    rw [Scheme.isSeparated_iff,← CategoryTheory.Limits.terminal.comp_from g]
    infer_instance
  exact ⟨n,i,IsClosedImmersion.of_isPreimmersion i (veryAmpleImageClosed h i g he),he⟩

private theorem projectiveOfSurjectiveImage {f : X.S ⟶ Y.S} (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hp : IsHProjective X.toSpec) : IsHProjective Y.toSpec := by
  have : Surjective f := ⟨hs⟩
  have := isProper_of_isProjectiveMorphism _ hp
  have : UniversallyClosed (f ≫ Y.toSpec) := by rw [hf.2]; infer_instance
  have := UniversallyClosed.of_comp_surjective f Y.toSpec
  have := Y.quasiProjective.isSeparated
  have := Y.locallyFiniteType
  have := Y.compact
  have : QuasiCompact Y.toSpec := quasiCompact_of_compactSpace _
  have : IsProper Y.toSpec := {}
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨Y.quasiProjective,this⟩


/-- The absolute very ample chart condition in `SmoothInput` forces
projectivity of the variety and of every image under a modification. -/
theorem smoothInputProjective (a : Modification W X) (π : W.S ⟶ U.S)
    (L G N : Divisor W) (h : SmoothInput π L G N) : IsHProjective X.toSpec := by
  obtain ⟨_, _, _, _, _, _, A, G₀, γ, hA, _⟩ := h
  exact projectiveOfSurjectiveImage a.projective (Resolution.surjective a)
    (projectiveOfVeryAmpleCharts hA)

end BCHM.Session4
end
end
