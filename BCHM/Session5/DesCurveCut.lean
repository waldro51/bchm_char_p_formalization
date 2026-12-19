module

import Mathlib.Tactic.Linarith
import BCHM.Session5.MovStrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import BCHM.Session5.AffineProjection
public import BCHM.Session5.DesFlattenBase
import Mathlib.Topology.JacobsonSpace
public import BCHM.Session5.DesCurveBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import BCHM.Session2.DilutionRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import BCHM.Session5.DesCurvePole

/-! From prime ideals in a chart to specialized points of a curve
and its closed intersection with a second divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y Z V : Variety k}
attribute [local instance] Variety.scalars

lemma affinePoint {X : Scheme.{u}} {U : X.Opens} (hu : IsAffineOpen U)
    (P : Ideal Γ(X,U)) [hp : P.IsPrime] :
    ∃ x : U, (hu.primeIdealOf x).asIdeal = P := by
  let p : PrimeSpectrum Γ(X,U) := ⟨P,hp⟩
  have h : hu.fromSpec p ∈ U := hu.range_fromSpec.le (Set.mem_range_self p)
  let x : U := ⟨_,h⟩
  have hP : hu.primeIdealOf x = p :=
    hu.fromSpec.isOpenEmbedding.injective (hu.fromSpec_primeIdealOf x)
  exact ⟨x,by rw [hP]⟩

lemma affineSpecializes {X : Scheme.{u}} {U : X.Opens} (hu : IsAffineOpen U)
    (x y : U) : x.val ⤳ y.val ↔ (hu.primeIdealOf x).asIdeal ≤ (hu.primeIdealOf y).asIdeal := by
  change _ ↔ hu.primeIdealOf x ≤ hu.primeIdealOf y
  rw [PrimeSpectrum.le_iff_specializes]
  have h := hu.fromSpec.isEmbedding.isInducing.specializes_iff
    (x:=hu.primeIdealOf x) (y:=hu.primeIdealOf y)
  rw [hu.fromSpec_primeIdealOf,hu.fromSpec_primeIdealOf] at h
  exact h

lemma affineClosed {U : X.S.Opens} (hu : IsAffineOpen U) (x : U)
    (hx : (hu.primeIdealOf x).asIdeal.IsMaximal) : IsClosed ({x.val} : Set X.S) := by
  have := NR.varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hh : hu.primeIdealOf x ∈ closedPoints (Spec Γ(X.S,U)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hx
  rw [← hu.fromSpec.isOpenEmbedding.preimage_closedPoints] at hh
  change hu.fromSpec (hu.primeIdealOf x) ∈ closedPoints X.S at hh
  rw [hu.fromSpec_primeIdealOf] at hh
  exact hh

def pullChart {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    {U : X.S.Opens} {O : V.S.Opens} (hle : U ≤ f ⁻¹ᵁ O) :
    letI := (Row.scalar X U).toAlgebra
    letI := (Row.scalar V O).toAlgebra
    Γ(V.S,O) →ₐ[k] Γ(X.S,U) := by
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar V O).toAlgebra
  refine { (f.appLE O U hle).hom with commutes' := fun c => ?_ }
  have h : V.toSpec.appLE ⊤ O (by simp) ≫ f.appLE O U hle = X.toSpec.appLE ⊤ U (by simp) := by
    rw [← hk]
    exact Scheme.Hom.appLE_comp_appLE f V.toSpec ⊤ O U (by simp) hle
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((Scheme.ΓSpecIso (.of k)).inv c)

lemma pullChart_open {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    {U : X.S.Opens} {O : V.S.Opens} (hle : U ≤ f ⁻¹ᵁ O) (a : Γ(V.S,O)) (x : U) :
    x.val ∈ X.S.basicOpen (pullChart hk hle a) ↔ f x.val ∈ V.S.basicOpen a := by
  rw [X.S.mem_basicOpen' _ x,V.S.mem_basicOpen _ _ (hle x.property)]
  change IsUnit (X.S.presheaf.germ U _ _ (f.appLE _ _ _ a)) ↔ _
  rw [Scheme.Hom.appLE,CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply,
    ← f.germ_stalkMap_apply O x.val (show f x.val ∈ O from hle x.property) a]
  exact isUnit_map_iff (f.stalkMap x.val).hom _

lemma pullChart_mem {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    {U : X.S.Opens} {O : V.S.Opens} (hle : U ≤ f ⁻¹ᵁ O) (hu : IsAffineOpen U)
    (ho : IsAffineOpen O) (x : U) (a : Γ(V.S,O)) :
    pullChart hk hle a ∈ (hu.primeIdealOf x).asIdeal ↔
      a ∈ (ho.primeIdealOf ⟨f x.val,hle x.property⟩).asIdeal := by
  rw [← not_iff_not,← hu.mem_basicOpen_iff_notMem_primeIdealOf,
    ← ho.mem_basicOpen_iff_notMem_primeIdealOf,pullChart_open]

lemma primeGeneric {U : X.S.Opens} (hu : IsAffineOpen U) (x : U)
    (hx : x.val = genericPoint X.S) (a : Γ(X.S,U))
    (ha : a ∈ (hu.primeIdealOf x).asIdeal) : a = 0 := by
  have : Nonempty U := ⟨x⟩
  have hn := mt (hu.mem_basicOpen_iff_notMem_primeIdealOf _ a).mp (not_not.mpr ha)
  rw [hx,X.S.mem_basicOpen _ _ (show genericPoint X.S ∈ U from hx ▸ x.property)] at hn
  have hz : X.S.germToFunctionField U a = 0 :=
    not_ne_iff.mp (mt (isUnit_iff_ne_zero (G₀:=X.F)).mpr hn)
  have := functionField_isFractionRing_of_isAffineOpen X.S _ hu
  exact (FaithfulSMul.algebraMap_eq_zero_iff Γ(X.S,U) X.F).mp hz

lemma reachesPrime {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    {U : X.S.Opens} {O : V.S.Opens} (hle : U ≤ f ⁻¹ᵁ O) (hu : IsAffineOpen U)
    (ho : IsAffineOpen O) (x : U) (hx : f (genericPoint X.S) = f x.val)
    (P : Ideal Γ(X.S,U)) (hp : P ≤ (hu.primeIdealOf x).asIdeal) :
    letI := (Row.scalar X U).toAlgebra
    letI := (Row.scalar V O).toAlgebra
    ∀ z ∈ (pullChart hk hle).range, z ∈ P → z = 0 := by
  intro z hz ha
  obtain ⟨a,rfl⟩ := hz
  have hx' : genericPoint X.S ∈ U := (genericPoint_specializes x.val).mem_open U.isOpen x.property
  have he : (⟨f (genericPoint X.S),hle hx'⟩ : O) = ⟨f x.val,hle x.property⟩ := Subtype.ext hx
  refine primeGeneric hu ⟨_,hx'⟩ rfl _ ?_
  change pullChart hk hle a ∈ (hu.primeIdealOf ⟨_,hx'⟩).asIdeal
  rw [pullChart_mem hk hle hu ho,show (⟨f _,_⟩ : O) = _ from he]
  exact (pullChart_mem hk hle hu ho x a).mp (hp ha)

lemma quotientLift {R K : Type u} [CommRing R] [Field K] [Algebra k R] [Algebra k K]
    (φ : R →ₐ[k] K) (q : Ideal R) (h : ∀ x, φ x = 0 ↔ x ∈ q) :
    ∃ f : (R ⧸ q) →ₐ[k] K, Function.Injective f ∧ ∀ x, f (Ideal.Quotient.mk q x) = φ x := by
  let f := Ideal.Quotient.liftₐ q φ fun x hx => (h _).mpr hx
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_,fun _ => rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact fun h₀ => Ideal.Quotient.eq_zero_iff_mem.mpr ((h x).mp h₀)

lemma closedImage {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    {U : X.S.Opens} {O : V.S.Opens} (hle : U ≤ f ⁻¹ᵁ O) (hu : IsAffineOpen U)
    (ho : IsAffineOpen O) (x : U) {K : Type u} [Field K] [Algebra k K]
    (φ : letI := (Row.scalar X U).toAlgebra; Γ(X.S,U) →ₐ[k] K)
    (hφ : ∀ t, φ t = 0 ↔ t ∈ (hu.primeIdealOf x).asIdeal)
    (ha : letI := (Row.scalar X U).toAlgebra
          letI := (Row.scalar V O).toAlgebra
          ∀ t ∈ (pullChart hk hle).range, _root_.IsIntegral k (φ t)) :
    IsClosed ({f x.val} : Set V.S) := by
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar V O).toAlgebra
  let y : O := ⟨f x.val,hle x.property⟩
  let p := (ho.primeIdealOf y).asIdeal
  let g := φ.comp (pullChart hk hle)
  obtain ⟨e,hi,he⟩ := quotientLift g p
    (fun a => (hφ _).trans (pullChart_mem hk hle hu ho x a))
  have : Algebra.IsIntegral k (Γ(V.S,O) ⧸ p) := by
    constructor
    intro b
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← isIntegral_algHom_iff e hi,he]
    exact ha _ ⟨a,rfl⟩
  exact affineClosed ho y (Ideal.Quotient.maximal_of_isField p
    (isField_of_isIntegral_of_isField' (Field.toIsField k)))

lemma chartRange {R T : Type u} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    [Algebra.FiniteType k R] (f : R →ₐ[k] T) :
    ∃ s : Finset T, Algebra.adjoin k (s : Set T) = f.range := by
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k R).1
  refine ⟨s.image f,?_⟩
  rw [Finset.coe_image,Algebra.adjoin_image,hs]
  ext x
  simp [Subalgebra.mem_map,AlgHom.mem_range]


lemma genericOfRange {f : Y.S ⟶ X.S} {x : X.S} (h : Set.range f = closure {x}) :
    f (genericPoint Y.S) = x := by
  obtain ⟨y,hy⟩ := h.ge (subset_closure (Set.mem_singleton x))
  exact (Specializes.antisymm (show f (genericPoint Y.S) ⤳ x from
    hy ▸ (genericPoint_specializes y).map f.continuous)
    (specializes_iff_mem_closure.mpr (h.le (Set.mem_range_self _)))).eq

lemma closedAbove {f : Y.S ⟶ X.S} {x : X.S} (h : x ∈ Set.range f)
    (hc : IsClosed ({x} : Set X.S)) :
    ∃ y : Y.S, f y = x ∧ IsClosed ({y} : Set Y.S) := by
  have := NR.varietyFiniteType Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  obtain ⟨u,hu⟩ := h
  obtain ⟨y,hy,hh⟩ := nonempty_inter_closedPoints (show (f ⁻¹' {x}).Nonempty from ⟨u,hu⟩)
    (hc.preimage f.continuous).isLocallyClosed
  exact ⟨y,hy,mem_closedPoints_iff.mp hh⟩

lemma evaluationAt {f : Y.S ⟶ X.S} (hk : f ≫ X.toSpec = Y.toSpec)
    {U : X.S.Opens} (hu : IsAffineOpen U) (x : U) (y : Y.S) (hy : f y = x.val) :
    letI := (Row.scalar X U).toAlgebra
    letI := Flatten.residueScalar Y y
    ∃ ψ : Γ(X.S,U) →ₐ[k] Y.S.residueField y,
      ∀ t, ψ t = 0 ↔ t ∈ (hu.primeIdealOf x).asIdeal := by
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar Y (f ⁻¹ᵁ U)).toAlgebra
  letI := Flatten.residueScalar Y y
  have h : f y ∈ U := hy.symm ▸ x.property
  let e : Γ(Y.S,f ⁻¹ᵁ U) →ₐ[k] Y.S.residueField y :=
    { (Y.S.evaluation (f ⁻¹ᵁ U) y h).hom with
      commutes' c := congrArg (Y.S.residue y) (Y.S.presheaf.germ_res_apply
        (homOfLE (show (f ⁻¹ᵁ U) ≤ ⊤ from le_top)) y h
          (Y.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) }
  refine ⟨e.comp (pullChart hk (O:=U) le_rfl),fun t => ?_⟩
  change Y.S.residue y (Y.S.presheaf.germ (f ⁻¹ᵁ U) y h (pullChart hk _ t)) = 0 ↔ _
  rw [← not_iff_not,← hu.mem_basicOpen_iff_notMem_primeIdealOf]
  refine Iff.trans ?_ ((pullChart_open hk (O:=U) le_rfl t ⟨y,h⟩).trans
    (show f y ∈ X.S.basicOpen t ↔ _ by rw [hy]))
  rw [Y.S.mem_basicOpen' _ ⟨y,h⟩]
  exact IsLocalRing.residue_ne_zero_iff_isUnit _

lemma genericEvaluation {f : Y.S ⟶ X.S} (hk : f ≫ X.toSpec = Y.toSpec)
    {U : X.S.Opens} (hu : IsAffineOpen U) (x : U)
    (hy : f (genericPoint Y.S) = x.val) [Nonempty (f ⁻¹ᵁ U)] (t : Γ(X.S,U)) :
    onModel hk U t = 0 ↔ t ∈ (hu.primeIdealOf x).asIdeal := by
  rw [← not_iff_not]
  exact (onModel_nonzero hk (show f (genericPoint Y.S) ∈ U from hy.symm ▸ x.property) t).trans
    (by rw [hy,hu.mem_basicOpen_iff_notMem_primeIdealOf])

end BCHM.NV.Cutting
end

/-! Normalizing the curve cut out in an affine chart and evaluating
the regular coordinates on the resulting projective curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.NV.Cutting
open Session1 NR.Projection
variable {k : Type u} [Field k] {X Y T V : Variety k}
attribute [local instance] Variety.scalars

lemma oneDimensional (T : Variety k) {z : T.F} (h : Transcendental k z)
    {d : ℕ} (hs : Small k z d) : topologicalKrullDim T.S = 1 := by
  let A := Algebra.adjoin k ({z} : Set T.F)
  let B := IntermediateField.adjoin k ({z} : Set T.F)
  have : Module.Finite B T.F := (hs.resolve_left h).1
  have : Algebra.IsAlgebraic A B := IsLocalization.isAlgebraic B A⁰
  have : Algebra.IsAlgebraic A T.F := Algebra.IsAlgebraic.trans A B T.F
  have hle : Algebra.trdeg k T.F ≤ 1 := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({z} : Set T.F)
  have hn : Algebra.trdeg k T.F ≠ 0 :=
    fun e => h ((trdeg_eq_zero_iff.mp e).isAlgebraic z)
  rw [Flatten.dimensionField,le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr hn),map_one]
  rfl

lemma fractionsOnModel {i : Y.S ⟶ X.S} [IsClosedImmersion i] (hk : i ≫ X.toSpec = Y.toSpec)
    (a : Modification T Y) {U : X.S.Opens} (hu : IsAffineOpen U)
    [Nonempty ((a.f ≫ i) ⁻¹ᵁ U)] :
    letI := (Row.scalar X U).toAlgebra
    Fractions (onModel (show (a.f ≫ i) ≫ X.toSpec = T.toSpec by
      rw [Category.assoc,hk,a.projective.2]) U) := by
  letI := (Row.scalar X U).toAlgebra
  intro z
  by_cases hz : z = 0
  · exact ⟨0,1,by simp,by simp [hz]⟩
  obtain ⟨b,c,h⟩ := fractions hk a hu z
  exact ⟨b,c,fun he => hz (by rw [← h,he,div_zero]),h.symm⟩

lemma onCurvePrime (C : Curve X) {x : C.T.S} (hc : IsClosed ({x} : Set C.T.S)) :
    Order.coheight x = 1 := by
  have hne : x ≠ genericPoint C.T.S := by
    intro h
    rw [h] at hc
    obtain ⟨a,b,hne⟩ := C.nonconstant
    have hh (y) : y = genericPoint C.T.S := (genericPoint_specializes y).mem_closed hc rfl
    exact hne (congrArg C.f ((hh _).trans (hh _).symm))
  have hlt : x < genericPoint C.T.S :=
    ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h =>
      hne ((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes _)).eq⟩
  have hle : (Order.coheight x : WithBot ℕ∞) ≤ 1 := by
    rw [← C.dim,topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact le_antisymm (by exact_mod_cast hle) (le_trans le_add_self (Order.coheight_add_one_le hlt))

set_option maxHeartbeats 2000000 in
lemma normalizedCut {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    (hp : IsHProjective X.toSpec) {U : X.S.Opens} {O : V.S.Opens}
    (hle : U ≤ f ⁻¹ᵁ O) (hu : IsAffineOpen U) (ho : IsAffineOpen O)
    (q m : U) (hqm : q.val ⤳ m.val) (hne : q.val ≠ m.val)
    (hm : IsClosed ({m.val} : Set X.S))
    {ι : Type*} (z : Γ(X.S,U)) (y : ι → Γ(X.S,U)) (d : ℕ)
    (hb : letI := (Row.scalar X U).toAlgebra
          letI := (Row.scalar V O).toAlgebra
          Projection (pullChart hk hle).range (fun i : Option ι => i.elim z y)
            (hu.primeIdealOf q).asIdeal (hu.primeIdealOf m).asIdeal d)
    (hz : letI := (Row.scalar X U).toAlgebra
          Transcendental k (Ideal.Quotient.mk (hu.primeIdealOf q).asIdeal z)) :
    ∃ (C : Curve X) (P : Prime C.T), IsAffineHom C.f ∧ C.Vertical f ∧
      C.f (genericPoint C.T.S) = q.val ∧ C.f P.val = m.val ∧
      ∀ i, ∃ b : C.T.F, Small k b (d * fieldDegree C.T P) ∧
        ∀ h : C.f (genericPoint C.T.S) ∈ U, C.f.stalkMap (genericPoint C.T.S)
          (X.S.presheaf.germ U _ h (y i)) = b := by
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar V O).toAlgebra
  obtain ⟨Y,j,hj,hc,he⟩ := pointClosure q.val
  obtain ⟨T,a,ht,hfin⟩ := Resolution.normalization Y
  let g := a.f ≫ j
  have hg : g ≫ X.toSpec = T.toSpec := by unfold g; rw [Category.assoc,hj.2,a.projective.2]
  have hη : g (genericPoint T.S) = q.val := by
    unfold g
    rw [Scheme.Hom.comp_apply,GeneralFibre.generic,genericOfRange he]
  have hgu : g (genericPoint T.S) ∈ U := hη.symm ▸ q.property
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨_,hgu⟩⟩
  have hm' : m.val ∈ Set.range g := by
    obtain ⟨u,hu⟩ := he.ge (specializes_iff_mem_closure.mp hqm)
    obtain ⟨v,rfl⟩ := Resolution.surjective a u
    exact ⟨v,hu⟩
  obtain ⟨p,hp',hcl⟩ := closedAbove hm' hm
  letI := Flatten.residueScalar T p
  have := NR.varietyFiniteType T
  have : Module.Finite k (T.S.residueField p) := residueFinite T p hcl
  obtain ⟨ψ,hψ⟩ := evaluationAt hg hu m p hp'
  let φ := onModel hg U
  have hφ := genericEvaluation hg hu q hη
  obtain ⟨ha,hs⟩ := hb φ ψ (fractionsOnModel hj.2 a hu) hφ hψ
  obtain ⟨e,hi,he'⟩ := quotientLift φ (hu.primeIdealOf q).asIdeal hφ
  have htr : Transcendental k (φ z) := fun h =>
    hz ((isAlgebraic_algHom_iff e hi).mp (by rw [he'];exact h))
  have hdim : topologicalKrullDim T.S = 1 := oneDimensional T htr (hs none)
  have hpT : IsHProjective T.toSpec := by
    rw [← a.projective.2,← hj.2]
    exact IsProjectiveMorphism.comp a.projective.1 (IsProjectiveMorphism.comp hj.1 hp)
  let C : Curve X := ⟨T,ht,hdim,hpT,g,hg,_,p,by rw [hη,hp']; exact hne⟩
  let P : Prime C.T := ⟨p,onCurvePrime C hcl⟩
  refine ⟨C,P,show IsAffineHom (a.f ≫ j) by infer_instance,?_,hη,hp',fun i => ?_⟩
  · have hcl' := closedImage hk hle hu ho q φ hφ ha
    have eq (x : T.S) : f (g x) = f q.val :=
      (((genericPoint_specializes x).map g.continuous).map f.continuous).mem_closed hcl'
        (congrArg f hη)
    exact fun x y => (eq x).trans (eq y).symm
  · refine ⟨φ (y i),hs (some i),fun h => ?_⟩
    exact g.germ_stalkMap_apply U _ h _

end BCHM.NV.Cutting
end

/-! Restricting an equation of a second prime to the first one,
and restricting a rational transition function to a curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1
variable {k : Type u} [Field k] {X Y Z : Variety k}

lemma primeEquation (hx : Regular X) (T : Prime X) (x : X.S) :
    ∃ (U : X.S.Opens) (a : Γ(X.S,U)), x ∈ U ∧
      ∀ y ∈ U, y ∈ X.S.basicOpen a ↔ y ∉ T.locus := by
  have hn := normalOfRegular hx
  obtain ⟨U,f,hu,hf,he⟩ := Dilution.primeCartierOnRegular hn hx T x
  have : Nonempty U := ⟨⟨x,hu⟩⟩
  obtain ⟨a,ha,_⟩ := regularInCodimensionOne hn U f (by
    intro P hp
    have h : 0 ≤ T.divisor P := by simp [Prime.divisor,Finsupp.single_apply];split <;> norm_num
    rw [he _ hp] at h
    exact_mod_cast h)
  refine ⟨U,a,hu,fun y hy => ⟨fun h hs => ?_,fun h => ?_⟩⟩
  · have h' := (specializes_iff_mem_closure.mpr hs).mem_open (X.S.basicOpen a).isOpen h
    have ht := (specializes_iff_mem_closure.mpr hs).mem_open U.isOpen hy
    have hz := (X.S.mem_basicOpen _ _ ht).mp h'
    have hT := he T ht
    rw [ord,← ha,← X.S.algebraMap_germ_eq_germToFunctionField ht,
      Scheme.ord_algebraMap_eq_zero_of_isUnit hz] at hT
    simp [Prime.divisor] at hT
  let O : X.S.Opens := ⟨T.locusᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨b,hb,hb'⟩ := germ_unit_of_order_zero hn (V:=U ⊓ O) (x:=y) ⟨hy,h⟩ f hf (by
    intro P hp
    have hn : P ≠ T := fun e => hp.2 (e.symm ▸ subset_closure (Set.mem_singleton _))
    have h0 := (he P hp.1).symm
    simp [Prime.divisor,hn] at h0
    exact h0)
  rw [X.S.mem_basicOpen _ _ hy]
  have h' : X.S.presheaf.germ U y hy a = b :=
    FaithfulSMul.algebraMap_injective _ X.S.functionField
      ((X.S.algebraMap_germ_eq_germToFunctionField hy a).trans (ha.trans hb'.symm))
  rwa [h']

lemma chartOnPrime (hx : Regular X) {F T : Prime X} (hne : F ≠ T)
    {j : Y.S ⟶ X.S} (hk : j ≫ X.toSpec = Y.toSpec) (hj : j (genericPoint Y.S) = F.val)
    (x : Y.S) (ht : j x ∈ T.locus) (O : Y.S.Opens) (ho : x ∈ O) :
    ∃ (U : Y.S.Opens) (_ : IsAffineOpen U) (z : Γ(Y.S,U)), z ≠ 0 ∧ x ∈ U ∧ U ≤ O ∧
      ∀ y ∈ U, y ∉ Y.S.basicOpen z ↔ j y ∈ T.locus := by
  obtain ⟨V,a,hv,ha⟩ := primeEquation hx T (j x)
  obtain ⟨U,hu,hx,hU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (j ⁻¹ᵁ V) ⊓ O from ⟨hv,ho⟩)
  have hle : U ≤ j ⁻¹ᵁ V := hU.trans inf_le_left
  let z := pullChart hk hle a
  have he (y) (hy : y ∈ U) : y ∈ Y.S.basicOpen z ↔ j y ∉ T.locus :=
    (pullChart_open hk hle a ⟨y,hy⟩).trans (ha _ (hle hy))
  refine ⟨U,hu,z,?_,hx,hU.trans inf_le_right,fun y hy => by rw [he _ hy,not_not]⟩
  have hη : genericPoint Y.S ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
  have hn : F.val ∉ T.locus := by
    intro h
    have hs := specializes_iff_mem_closure.mpr h
    have hlt : F.val < T.val := ⟨Scheme.le_iff_specializes.mpr hs,
      fun h => hne (Subtype.ext ((Scheme.le_iff_specializes.mp h).antisymm hs).eq)⟩
    have hf := Order.coheight_add_one_le hlt
    rw [F.property,T.property] at hf
    norm_num at hf
  have h := (he _ hη).mpr (by rw [hj];exact hn)
  intro e
  rw [Y.S.mem_basicOpen _ _ hη,e,map_zero] at h
  exact not_isUnit_zero h

lemma restrictFraction {j : Y.S ⟶ X.S} {g : Z.S ⟶ Y.S} {t : X.F} {r : Y.F}
    (ht : RestrictsFunction j t r) (hr : r ≠ 0)
    {U : Y.S.Opens} [Nonempty U] (hq : g (genericPoint Z.S) ∈ U)
    {a b : Γ(Y.S,U)} (ha : Y.S.germToFunctionField U a / Y.S.germToFunctionField U b = r)
    {v w : Z.F}
    (hv : g.stalkMap (genericPoint Z.S) (Y.S.presheaf.germ U _ hq a) = v)
    (hw : g.stalkMap (genericPoint Z.S) (Y.S.presheaf.germ U _ hq b) = w)
    (hw' : w ≠ 0)
    {u : X.S.presheaf.stalk (j (g (genericPoint Z.S)))}
    (hu : IsUnit u) (he : algebraMap _ X.S.functionField u = t) :
    RestrictsFunction (g ≫ j) t (v/w) ∧ v/w ≠ 0 := by
  let q := g (genericPoint Z.S)
  have hr' := restrict_germ j q u
  rw [he] at hr'
  have h₁ : Y.S.germToFunctionField U b ≠ 0 := fun e => hr (by rw [← ha,e,div_zero])
  have heq : j.stalkMap q u * Y.S.presheaf.germ U q hq b = Y.S.presheaf.germ U q hq a := by
    apply FaithfulSMul.algebraMap_injective _ Y.S.functionField
    rw [map_mul,restrict_unique hr' ht,Y.S.algebraMap_germ_eq_germToFunctionField hq,
      Y.S.algebraMap_germ_eq_germToFunctionField hq,← ha,div_mul_cancel₀ _ h₁]
  let φ := g.stalkMap (genericPoint Z.S)
  have hh : φ (j.stalkMap q u) = v/w := (eq_div_iff hw').mpr
    (by rw [← hw,← hv]; exact (map_mul φ.hom _ _).symm.trans (congrArg φ heq))
  refine ⟨⟨u,he,?_⟩,hh ▸ ((hu.map (j.stalkMap q).hom).map φ.hom).ne_zero⟩
  rw [Scheme.Hom.stalkMap_comp]
  exact hh

end BCHM.NV.Cutting
end

/-! A family of vertical curves meeting the given divisor. The
coordinate degree bound does not depend on the chosen generic open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1
variable {k : Type u} [Field k] {X Y V : Variety k} {ι : Type u} [Fintype ι]
attribute [local instance] Variety.scalars

def Evaluates {U : X.S.Opens} (C : Curve X) (P : Prime C.T) (y : ι → Γ(X.S,U)) (d : ℕ) : Prop :=
  ∀ i, ∃ b : C.T.F, Small k b (d * fieldDegree C.T P) ∧
    ∀ h : C.f (genericPoint C.T.S) ∈ U, C.f.stalkMap (genericPoint C.T.S)
      (X.S.presheaf.germ U _ h (y i)) = b

set_option maxHeartbeats 2000000 in
lemma curvesThrough {f : X.S ⟶ V.S} (hk : f ≫ V.toSpec = X.toSpec)
    (hp : IsHProjective X.toSpec) {U : X.S.Opens} {O : V.S.Opens}
    (hle : U ≤ f ⁻¹ᵁ O) (hu : IsAffineOpen U) (ho : IsAffineOpen O)
    (x : U) (hx : f (genericPoint X.S) = f x.val) (z : Γ(X.S,U))
    (hz : z ≠ 0) (hzx : x.val ∉ X.S.basicOpen z) (y : ι → Γ(X.S,U)) :
    ∃ d : ℕ, ∀ W : X.S.Opens, genericPoint X.S ∈ W →
      ∃ (C : Curve X) (P : Prime C.T), IsAffineHom C.f ∧ C.Vertical f ∧
        C.f (genericPoint C.T.S) ∈ U ⊓ W ∧ C.f P.val ∈ U ∧
        C.f P.val ∉ X.S.basicOpen z ∧ Evaluates C P y d := by
  have : Nonempty U := ⟨x⟩
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar V O).toAlgebra
  have : Algebra.FiniteType k Γ(X.S,U) := Row.scalarFinite _ hu
  have : Algebra.FiniteType k Γ(V.S,O) := Row.scalarFinite _ ho
  have hzx' : z ∈ (hu.primeIdealOf x).asIdeal :=
    by_contra (fun h => hzx ((hu.mem_basicOpen_iff_notMem_primeIdealOf _ _).mpr h))
  obtain ⟨P,hP,hPx⟩ := Ideal.exists_minimalPrimes_le
    ((hu.primeIdealOf x).asIdeal.span_singleton_le_iff_mem.mpr hzx')
  have := hP.1.1
  obtain ⟨s,hs⟩ := chartRange (pullChart hk hle)
  obtain ⟨d,hd⟩ := chooseCurve _ s hs P (reachesPrime hk hle hu ho x hx P hPx) z hz hP y
  refine ⟨d,fun W hw => ?_⟩
  have hη : genericPoint X.S ∈ U := (genericPoint_specializes x.val).mem_open U.isOpen x.property
  obtain ⟨w,hwW,hwη⟩ := hu.exists_basicOpen_le ⟨genericPoint X.S,hw⟩ hη
  have hw' : w ≠ 0 := fun h => by
    rw [X.S.mem_basicOpen _ _ hη,h,map_zero] at hwη
    exact not_isUnit_zero hwη
  obtain ⟨q,M,hq,hM,hqM,hPM,hq',hB,hz'⟩ := hd w hw'
  obtain ⟨u,rfl⟩ := affinePoint hu q
  obtain ⟨m,rfl⟩ := affinePoint hu M
  have hne : u.val ≠ m.val := fun h => hqM.ne (congrArg (fun t => (hu.primeIdealOf t).asIdeal)
    (Subtype.ext h))
  obtain ⟨C,B,hf,hv,he,he',hbound⟩ := normalizedCut hk hp hle hu ho u m
    ((affineSpecializes hu u m).mpr hqM.le) hne (affineClosed hu m hM) z y d hB hz'
  refine ⟨C,B,hf,hv,?_,?_,?_,fun i => hbound i⟩
  · rw [he]
    exact ⟨u.property,hwW ((hu.mem_basicOpen_iff_notMem_primeIdealOf _ _).mpr hq')⟩
  · rw [he']; exact m.property
  · rw [he']
    exact fun h => (hu.mem_basicOpen_iff_notMem_primeIdealOf m _).mp h
      (hPM (P.span_singleton_le_iff_mem.mp hP.1.2))

lemma ratios {D : Divisor X} {q : X.S} {U : Y.S.Opens} [Nonempty U] (hu : IsAffineOpen U)
    (A : Atlas D q) {j : Y.S ⟶ X.S} (hj : j (genericPoint Y.S) = q) (hx : IsNormal X.S) :
    ∃ (a b : A.ι → Γ(Y.S,U)), (∀ i, b i ≠ 0) ∧
      ∀ i, ∃ r : Y.F, RestrictsFunction j (A.t i / A.frame) r ∧ r ≠ 0 ∧
        Y.S.germToFunctionField U (a i) / Y.S.germToFunctionField U (b i) = r := by
  have := functionField_isFractionRing_of_isAffineOpen Y.S U hu
  have aux (i : A.ι) : ∃ (a b : Γ(Y.S,U)), b ≠ 0 ∧
      ∃ r : Y.F, RestrictsFunction j (A.t i / A.frame) r ∧ r ≠ 0 ∧
        Y.S.germToFunctionField U a / Y.S.germToFunctionField U b = r := by
    obtain ⟨r,h,h'⟩ := restrict_ratio (f:=j) hx (D:=D) (a:=A.t i) (t:=A.frame)
      (by rw [hj];exact ⟨A.U i,A.contains i,A.eqn i⟩) (by rw [hj];exact A.trivial)
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective Γ(Y.S,U) r
    exact ⟨a,b,nonZeroDivisors.ne_zero hb,r,h,h',he⟩
  choose a b hb h using aux
  exact ⟨a,b,hb,h⟩

end BCHM.NV.Cutting
end
