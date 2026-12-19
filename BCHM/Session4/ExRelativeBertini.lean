module

public import BCHM.Session1.KleimanSheaf
public import BCHM.Session4.ExCutIntersections
public import BCHM.Session4.ExResolvedBoundary
public import BCHM.Session4.ExTwistOrders
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Reduced
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionAssociatedPoints
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneralPosition
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniJacobianDivisor
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniPullbackFamily
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.SectionExtension.AmpleConsumers
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Ample

/-! Simultaneous Bertini for a relatively ample Cartier divisor. -/
universe u

set_option maxHeartbeats 1200000

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Bertini Stacks.ProjectiveFromSections Stacks.ImmersionEvaluationSurjective
open scoped Classical Stacks.ModuleStalk

namespace BCHM.Session4

private theorem evalAtFieldStalk (D : FamilyDivisors.{u,u}) (hgen : D.Generates)
    (x : D.X) (hx : IsField (D.X.presheaf.stalk x)) :
    maximalSqSmul D.L x = Stacks.ModuleStalk.maximalSmul D.L x ∧ D.evalVector x ≠ 0 := by
  have hzero : IsLocalRing.maximalIdeal (D.X.presheaf.stalk x) = ⊥ := by
    letI := hx.toField
    exact IsLocalRing.maximalIdeal_eq_bot
  have he : maximalSqSmul D.L x = Stacks.ModuleStalk.maximalSmul D.L x := by
    simp [maximalSqSmul, Stacks.ModuleStalk.maximalSmul, hzero]
  refine ⟨he,?_⟩
  obtain ⟨v,hv⟩ := exists_mem_nvCover_of_generatesStalks D.sectionOf hgen x
  rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hv
  rw [← he,D.notMem_maximalSqSmul_iff_evalVector_ne_zero] at hv
  exact fun hz => hv (DFunLike.congr_fun hz v)

/-- A single member of a generating immersive family cuts each
member of a finite family of smooth immersions smoothly and is
nonzero at prescribed points with field stalks. -/
theorem commonSmoothAvoiding (D : FamilyDivisors.{u,u}) [IsAlgClosed D.k] {n : ℕ}
    (b : Module.Basis (Fin (n+1)) D.k D.V) (hgen : D.Generates)
    (himm : D.IsImmersive b (D.generatesBy_basis hgen b))
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    (T : ι → Scheme.{u}) (g : ∀ j, T j ⟶ D.X) (hImm : ∀ j, IsImmersion (g j))
    (hSmooth : ∀ j, Smooth ((g j) ≫ D.toBase))
    (hQC : ∀ j, QuasiCompact ((g j) ≫ D.toBase))
    (i : κ → ι) (x : ∀ a, T (i a))
    (hx : ∀ a, IsField ((T (i a)).presheaf.stalk (x a))) :
    ∃ v : D.V, (∀ j, Smooth (((D.divisor v).comap (g j)).subschemeι ≫ g j ≫ D.toBase)) ∧
      ∀ a, (((D.pullbackAlong (g (i a))).L.presheaf.Γgerm (x a)).hom
        ((D.pullbackAlong (g (i a))).sectionOf v)) ∉
          Stacks.ModuleStalk.maximalSmul (D.pullbackAlong (g (i a))).L (x a) := by
  let E (j : ι) := D.pullbackAlong (g j)
  have hGen (j : ι) : (E j).Generates := D.generates_pullbackAlong (g j) hgen
  have := D.irreducibleSpace_parameterBase
  have hS (j : ι) : (E j).ForGeneral (fun K _ _ w =>
      ∀ a : Fin (Module.finrank (E j).k (E j).V) → K,
        w = ∑ l, TensorProduct.tmul (E j).k ((E j).basis l) (a l) →
          Smooth (((E j).specializedDivisor K a).subschemeι ≫ (E j).baseChangeToSpec K)) := by
    letI : IsAlgClosed (E j).k := ‹IsAlgClosed D.k›
    letI : IsImmersion (g j) := hImm j
    letI : Smooth (E j).toBase := hSmooth j
    letI : QuasiCompact (E j).toBase := hQC j
    exact (E j).forGeneral_smooth_specializedDivisor_of_generates_pointwise_of_basis (hGen j) b
      (D.isImmersive_pullbackAlong_basis (g j) himm hgen n b)
  unfold FamilyDivisors.ForGeneral at hS
  choose O hO hOs using hS
  have hIdeals (a : κ) := (evalAtFieldStalk (E (i a)) (hGen _) (x a) (hx a)).1
  have hEval (a : κ) := (evalAtFieldStalk (E (i a)) (hGen _) (x a) (hx a)).2
  have hG (a : κ) := (E (i a)).exists_nonempty_opens_notMem_maximalSqSmul_of_evalVector_ne_zero (hEval a)
  choose V hV hVs using hG
  let O₁ : ι → D.parameterBase.Opens := O
  let V₁ : κ → D.parameterBase.Opens := V
  let W := (Finset.univ.inf O₁) ⊓ (Finset.univ.inf V₁)
  have hη {A : D.parameterBase.Opens} (hA : A.carrier.Nonempty) :
      genericPoint D.parameterBase ∈ A :=
    ((genericPoint_spec D.parameterBase).mem_open_set_iff A.isOpen).mpr (by simpa using hA)
  have hW : W.carrier.Nonempty := by
    refine ⟨genericPoint D.parameterBase,?_,?_⟩
    · exact Finset.inf_induction (p := fun A : D.parameterBase.Opens => genericPoint _ ∈ A)
        (Set.mem_univ _) (fun _ h₁ _ h₂ => ⟨h₁,h₂⟩) (fun j _ => hη (hO j))
    · exact Finset.inf_induction (p := fun A : D.parameterBase.Opens => genericPoint _ ∈ A)
        (Set.mem_univ _) (fun _ h₁ _ h₂ => ⟨h₁,h₂⟩) (fun a _ => hη (hV a))
  have hR : 0 < Module.finrank D.k D.V := by
    rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
    exact Nat.succ_pos n
  obtain ⟨c,_,hc⟩ := D.exists_parameterPoint_mem hR W hW
  let v := ∑ l, c l • D.basis l
  refine ⟨v,?_,?_⟩
  · intro j
    have hIn (p : Spec (.of D.k)) : D.parameterPoint c p ∈ O j :=
      (Finset.inf_le (f := O₁) (Finset.mem_univ j)) (show _ ∈ Finset.univ.inf O₁ from (hc p).1)
    rw [← D.divisor_pullbackAlong (g j) v]
    exact (E j).smooth_divisor_of_smooth_specializedDivisor c (hOs j (E j).k c hIn c rfl)
  · intro a
    have hIn (p : Spec (.of D.k)) : D.parameterPoint c p ∈ V a :=
      (Finset.inf_le (f := V₁) (Finset.mem_univ a)) (show _ ∈ Finset.univ.inf V₁ from (hc p).2)
    have h := hVs a c hIn
    rw [(E (i a)).constCoeffSection_eq_sectionOf c,hIdeals a] at h
    exact h

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.ProjectiveFromSections Stacks.AmplePullbackPart1
open Stacks.AmpleProjectiveImmersion
open scoped Classical

namespace BCHM.Session4

theorem twistInvertible {X S : Scheme.{u}} (q : X ⟶ S) (L : X.Modules) (M : S.Modules)
    [IsInvertibleModule X L] [IsInvertibleModule S M] (a : ℕ) :
    IsInvertibleModule X (tensorPullbackPowModule q L M a) := by
  letI := isInvertibleModule_tensorPowModule S M (a : ℤ)
  letI := Stacks.InvertiblePullback.isInvertibleModule_pullback q (tensorPowModule S M (a : ℤ))
  exact isInvertibleModule_tensorModules X L ((Scheme.Modules.pullback q).obj (tensorPowModule S M (a : ℤ)))

/-- The hyperplane module of an immersion of a quasi-projective variety
is ample as an invertible module even when the variety is nonproper. -/
theorem ampleBaseModule {k : Type u} [Field k] (U : Variety k) :
    ∃ (M : U.S.Modules) (_ : IsInvertibleModule U.S M), IsAmple U.S M := by
  obtain ⟨n,i,hi,hqc,_⟩ := U.quasiProjective
  let N := Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k))
  have hN : IsAmple _ N := Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n (Spec (.of k))
  refine ⟨Stacks.AmpleLocallyClosed.pullbackModule i N,
    Stacks.InvertiblePullback.isInvertibleModule_pullback i N,?_⟩
  exact Stacks.NonvanishingPullback.isAmple_modulePullback' i N hN
    (.inl ⟨hqc,hi⟩) (Stacks.SectionExtension.isBasisNonvanishing_of_isAmple _ N hN)

/-- Twisting a relative Cartier polarization by a pullback from the
quasi-projective base gives a projective immersion for a high power. -/
theorem absoluteTwistImmersion {k : Type u} [Field k] {W U : Variety k} {q : W.S ⟶ U.S}
    (hq : ProjectiveOver q) (hw : IsNormal W.S) (A : Divisor W) (hA : AmpleCartier q A)
    (n₀ : ℕ) :
    ∃ (M : U.S.Modules) (hM : IsInvertibleModule U.S M), letI := hM
      letI : IsInvertibleModule W.S (Foundations.Rational.sheaf hw A) :=
        Foundations.Rational.invertible hw A hA.1
      ∃ (a m n : ℕ) (i : W.S ⟶ projectiveSpaceOver n (Spec (.of k))),
        letI := twistInvertible q (Foundations.Rational.sheaf hw A) M a
        n₀ ≤ m ∧ 0 < m ∧ IsImmersion i ∧
        i ≫ pullback.fst (terminal.from (Spec (.of k)))
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = W.toSpec ∧
        Nonempty ((ProjectiveSubscheme.family i).L ≅
          tensorPowModule W.S (tensorPullbackPowModule q (Foundations.Rational.sheaf hw A) M a) m) := by
  let L := Foundations.Rational.sheaf hw A
  letI : IsInvertibleModule W.S L := Foundations.Rational.invertible hw A hA.1
  have hL := (Session1.Kleiman.relatively_ample hw A hq hA.1).mpr hA
  obtain ⟨M,hMinv,hM⟩ := ampleBaseModule U
  letI := hMinv
  obtain ⟨a,ha⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple q L M hL hM
  let P := tensorPullbackPowModule q L M a
  letI : IsInvertibleModule W.S P := twistInvertible q L M a
  have := W.locallyFiniteType
  obtain ⟨c,hc,hc'⟩ :=
    Stacks.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple
      W.toSpec P (ha a le_rfl)
  let m := max n₀ c
  obtain ⟨n,i,hi,hOver,⟨e⟩⟩ := hc' m (le_max_right _ _)
  have hm : 0 < m := hc.trans (le_max_right _ _)
  refine ⟨M,hMinv,a,m,n,i,le_max_left _ _,hm,hi,hOver,⟨?_⟩⟩
  exact ((Scheme.Modules.pullbackComp i (projectiveSpaceOver.toIntegralAtUniverse n
    (Spec (.of k)))).app (twistingSheafAtUniverse n)).symm ≪≫ e.symm

/-- The elevated absolute twist is the rational sheaf of the
Cartier multiple tensored by a pulled-back base module. -/
def absolutePowerTwistIso {k : Type u} [Field k] {W U : Variety k}
    (q : W.S ⟶ U.S) (hw : IsNormal W.S) (A : Divisor W) (hA : Cartier A)
    (M : U.S.Modules) [IsInvertibleModule U.S M] (a m : ℕ) (hm : 0 < m) :
    letI : IsInvertibleModule W.S (Foundations.Rational.sheaf hw A) :=
      Foundations.Rational.invertible hw A hA
    letI := twistInvertible q (Foundations.Rational.sheaf hw A) M a
    tensorPowModule W.S (tensorPullbackPowModule q (Foundations.Rational.sheaf hw A) M a) m ≅
      Stacks.RelativeVeryAmple.tensorModules W.S (Foundations.Rational.sheaf hw (m • A))
        ((Scheme.Modules.pullback q).obj (tensorPowModule U.S M ((a : ℤ)*(m : ℤ)))) := by
  let L := Foundations.Rational.sheaf hw A
  letI : IsInvertibleModule W.S L := Foundations.Rational.invertible hw A hA
  have he : ((a*m : ℕ) : ℤ) = (a : ℤ)*(m : ℤ) := by norm_cast
  refine tensorPullbackPowIso q L M a m ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso W.S (Session1.Kleiman.powerIso hw A hA m hm) ?_
  rw [← he]
  exact (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso q M (a*m)).symm

end BCHM.Session4
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.Bertini Stacks.Divisors Stacks.ProjectiveFromSections
open scoped Classical Stacks.ModuleStalk

namespace BCHM.Session4

private theorem nonzeroOfAvoidingGerm (D : FamilyDivisors.{u,u})
    (x : D.X) (v : D.V)
    (h : (D.L.presheaf.Γgerm x).hom (D.sectionOf v) ∉ Stacks.ModuleStalk.maximalSmul D.L x) :
    D.sectionOf v ≠ 0 := by
  intro he
  rw [he,map_zero] at h
  exact h (Submodule.zero_mem _)

private theorem cartierOfNonvanishingGenericPoints {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsReduced Y] (L : Y.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : Γ(L,⊤)) (hs : ∀ x ∈ genericPoints Y,
      (L.presheaf.Γgerm x).hom s ∉ Stacks.ModuleStalk.maximalSmul L x) :
    Stacks.Divisors.IsEffectiveCartierDivisor (AlgebraicGeometry.zeroScheme Y L s) := by
  let t : L.sections := L.val.sectionsMk
    (fun U => L.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      change L.presheaf.map f (L.presheaf.map (homOfLE le_top).op s) =
        L.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
      rfl)
  have he : t.eval (op ⊤) = s := by
    change L.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  rw [← he]
  apply (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y L t).mpr
  apply (isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul L t).mpr
  intro x hx
  rw [he]
  apply hs x
  rw [← weaklyAssociatedPointsOfScheme_eq_genericPoints Y]
  exact associatedPoints_subset_weaklyAssociatedPoints (structureModule Y) hx

private theorem notMemEffectiveAtGeneric {Y : Scheme.{u}} [IsReduced Y] {J : Y.IdealSheafData}
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) (x : Y) (hx : x ∈ genericPoints Y) :
    x ∉ J.support := by
  letI := (isField_stalk_of_closure_mem_irreducibleComponents Y x hx).toField
  obtain ⟨f,hf,hEq⟩ := cutIsRegularStalkGenerator J hJ x
  apply (IdealSheafData.stalk_eq_top_iff_not_mem_support J x).mp
  rw [hEq]
  exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_ne_zero.mpr hf.ne_zero)

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}

/-- A sufficiently high relative Cartier multiple admits a reduced
smooth cut transverse to every stratum of an SNC divisor, disjoint
from its prime support and numerically equivalent over the base. -/
theorem relativeCrossingCut (q : X.S ⟶ U.S) (hq : ProjectiveOver q)
    (hx : IsNormal X.S) (B A : Divisor X) (hB : ∀ x, SNCAt B x)
    (hA : AmpleCartier q A) (n₀ : ℕ) :
    ∃ (m : ℕ) (H : Divisor X), n₀ ≤ m ∧
      (∀ P, H P = 0 ∨ H P = 1) ∧ (∀ P, H P ≠ 0 → B P = 0) ∧
      (∀ x, SNCAt (B+H) x) ∧ NumEq q H (m • A) := by
  letI : IsInvertibleModule X.S (Foundations.Rational.sheaf hx A) :=
    Foundations.Rational.invertible hx A hA.1
  obtain ⟨M,hM,a,m,n,j,hm,hmPos,hImm,hOver,⟨e⟩⟩ := absoluteTwistImmersion hq hx A hA n₀
  letI := hM
  letI := hImm
  let D := ProjectiveSubscheme.family j
  let L := D.L
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L := D.isInvertible
  have hDBase : D.toBase = X.toSpec := hOver
  let b := Pi.basisFun k (Fin (n+1))
  have hGen : D.Generates := ProjectiveSubscheme.family_generates j
  have hImmersive := ProjectiveSubscheme.family_isImmersive j n b
  let I := Option (↥B.support.powerset)
  let T : I → Scheme.{u}
    | none => X.S
    | some F => (crossingIntersection F.val).subscheme
  let g : ∀ i : I, T i ⟶ D.X
    | none => 𝟙 _
    | some F => (crossingIntersection F.val).subschemeι
  have hClosed (i : I) : IsClosedImmersion (g i) := by cases i <;> infer_instance
  have hSm (i : I) : Smooth (g i ≫ D.toBase) := by
    cases i with
    | none =>
      rw [show g none ≫ D.toBase = X.toSpec from (Category.id_comp _).trans hDBase]
      have := X.locallyFiniteType
      apply InfinitesimalLifting.smooth_of_forall_smoothAt
      intro x
      refine (smoothAt_iff_isRegularLocalRing_stalk X.toSpec x ?_).mpr (hB x).1
      letI : Algebra k (X.S.residueField x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
      exact Algebra.isTranscendentalSeparable_of_perfectField _ _
    | some F =>
      rw [hDBase]
      exact crossingIntersectionSmooth hx B hB F.val (Finset.mem_powerset.mp F.property)
  have hRed (i : I) : IsReduced (T i) := by
    letI := hSm i
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    have := isRegularLocalRing_stalk_of_smooth_over_field (g i ≫ D.toBase) x
    have := IsRegularLocalRing.isDomain ((T i).presheaf.stalk x)
    infer_instance
  have hCompact (i : I) : CompactSpace (T i) := by
    letI := hClosed i
    haveI := X.compact
    apply isCompact_univ_iff.mp
    have hc : IsCompact (Set.univ : Set (T i)) := by
      apply (g i).isClosedEmbedding.isEmbedding.isCompact_iff.mpr
      simpa only [Set.image_univ] using (g i).isClosedEmbedding.isClosed_range.isCompact
    exact hc
  have hFinite (i : I) : (genericPoints (T i)).Finite := by
    letI := hClosed i
    letI := hCompact i
    letI : IsLocallyNoetherian (T i) := LocallyOfFiniteType.isLocallyNoetherian (g i)
    letI : AlgebraicGeometry.IsNoetherian (T i) := ⟨⟩
    exact genericPoints.finite (NoetherianSpace.finite_irreducibleComponents)
  let C := Σ i : I, genericPoints (T i)
  letI (i : I) : Fintype (genericPoints (T i)) := (hFinite i).fintype
  have hField (c : C) : IsField ((T c.1).presheaf.stalk c.2.val) := by
    letI := hRed c.1
    exact isField_stalk_of_closure_mem_irreducibleComponents _ _ c.2.property
  obtain ⟨v,hCut,hAvoid⟩ := commonSmoothAvoiding D _ hGen hImmersive T g
    (fun i => by letI := hClosed i; infer_instance) hSm (fun i => by
      letI := hCompact i
      exact quasiCompact_of_compactSpace _) (fun c : C => c.1) (fun c : C => c.2.val) hField
  let I₀ := D.divisor v
  have hCs (i : I) : Stacks.Divisors.IsEffectiveCartierDivisor (I₀.comap (g i)) := by
    letI := hClosed i
    letI : IsLocallyNoetherian (T i) := LocallyOfFiniteType.isLocallyNoetherian (g i)
    letI := hRed i
    rw [← D.divisor_pullbackAlong (g i) v]
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible (T i).sheaf.obj (T i).ringCatSheaf.property
        (D.pullbackAlong (g i)).L := (D.pullbackAlong (g i)).isInvertible
    exact cartierOfNonvanishingGenericPoints (Y := T i) (D.pullbackAlong (g i)).L _ (fun x hx => hAvoid ⟨i,⟨x,hx⟩⟩)
  let v₀ := D.sectionOf v
  have hv₀ : v₀ ≠ 0 := by
    intro hz
    have hη : genericPoint X.S ∈ genericPoints X.S := by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _
    have hAvoid0 := hAvoid (⟨none,⟨genericPoint X.S,hη⟩⟩ : C)
    apply nonzeroOfAvoidingGerm (D.pullbackAlong (g none)) (genericPoint X.S) v hAvoid0
    rw [FamilyDivisors.pullbackAlong_sectionOf,show D.sectionOf v = 0 from hz,map_zero] <;> rfl
  have hSm0 : Smooth (I₀.subschemeι ≫ X.toSpec) := by
    have hy : Smooth ((I₀.comap (𝟙 D.X)).subschemeι ≫ 𝟙 D.X ≫ D.toBase) := hCut none
    rwa [Scheme.IdealSheafData.comap_id,Category.id_comp,hDBase] at hy
  obtain ⟨H,hIH,hH,hSupp,hRedH⟩ := divisorOfSmoothSection hx L v₀ hv₀ hSm0
  refine ⟨m,H,hm,hRedH,?_,?_,?_⟩
  · intro P hP
    by_contra hBP
    let F : ↥B.support.powerset :=
      ⟨{P},Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hBP))⟩
    let i : I := some F
    let S := crossingIntersection F.val
    have hS : S.support = Closeds.closure {P.val} := by
      ext z
      change z ∈ (crossingIntersection F.val).support ↔ z ∈ P.locus
      rw [memCrossingIntersectionSupport]
      simp [F]
    have hRange : P.val ∈ Set.range S.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι,hS]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨y,hy⟩ := hRange
    have hyGen : y ∈ genericPoints S.subscheme := by
      have hclosure : closure {y} = Set.univ := by
        have hmap := S.subschemeι.isClosedEmbedding.closure_image_eq ({y} : Set S.subscheme)
        rw [Set.image_singleton,hy,← show (S.support : Set X.S) = closure {P.val} from congrArg SetLike.coe hS,
          ← Scheme.IdealSheafData.range_subschemeι,← Set.image_univ] at hmap
        exact Set.image_injective.mpr S.subschemeι.isClosedEmbedding.injective hmap.symm
      have hirr : IrreducibleSpace S.subscheme :=
        (irreducibleSpace_def _).mpr (by rw [Set.top_eq_univ,← hclosure]; exact isIrreducible_singleton.closure)
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton_iff.mpr ((show IsGenericPoint y Set.univ from hclosure).eq (genericPoint_spec _))
    letI := hRed i
    have hno := notMemEffectiveAtGeneric (hCs i) y hyGen
    apply hno
    rw [Scheme.IdealSheafData.support_comap]
    have hPH : P.val ∈ support H :=
      Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP,subset_closure (Set.mem_singleton _)⟩
    exact hSupp.subset (hy.symm ▸ hPH)
  · intro x
    have hStrict := strictSupportOfBertiniCut hx B hB I₀
      (AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero L v₀ hv₀) hSm0
      (fun F hF => ⟨hCs (some ⟨F,Finset.mem_powerset.mpr hF⟩),
        by simpa only [Category.assoc,hDBase] using hCut (some ⟨F,Finset.mem_powerset.mpr hF⟩)⟩)
    refine sncAtOfStrictAt hx _ _ ?_ x (hStrict x)
    change support (B+H) ⊆ support B ∪ (I₀.support : Set X.S)
    change support H = (I₀.support : Set X.S) at hSupp
    rw [← hSupp]
    intro y hy
    obtain ⟨P,hP,hyP⟩ := Set.mem_iUnion₂.mp hy
    by_cases hb : B P = 0
    · have hH' : H P ≠ 0 := by
        simpa [Finsupp.mem_support_iff, hb] using hP
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hH',hyP⟩)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hb,hyP⟩)
  · exact numericalOfTwistedCartierSection q hx (m • A) H
      (Session1.Kleiman.multiple_cartier A hA.1 m) hH
      (tensorPowModule U.S M ((a : ℤ)*(m : ℤ))) L
      (e ≪≫ absolutePowerTwistIso q hx A hA.1 M a m hmPos)
      v₀ hv₀ hIH

end BCHM.Session4
end
