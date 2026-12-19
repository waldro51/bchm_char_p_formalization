module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionProduct
public import BCHM.Session2.AdjunctionRestriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! To test a discrepancy upstairs on a branch, take the closure of its
generic point in the base change of the ambient modification. The resulting
normal modification simultaneously sees the given valuation and the strict
transform, without any normality assumption on the branch downstairs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y W T : Variety k}

private theorem liftPoint (a : Modification W X) (w : W.S) (x : X.S) (he : a.f w = x)
    (h : IsIso (a.f.stalkMap w)) {B : CommRingCat.{u}} (φ : X.S.presheaf.stalk x ⟶ B) :
    ∃ i : Spec B ⟶ W.S, i ≫ a.f = Spec.map φ ≫ X.S.fromSpecStalk x := by
  subst x
  refine ⟨Spec.map (inv (a.f.stalkMap w) ≫ φ) ≫ W.S.fromSpecStalk w,?_⟩
  rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,
    ← Spec.map_comp,IsIso.hom_inv_id_assoc]

private theorem graphIntegral {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    (i : A ⟶ B) [QuasiCompact i] : AlgebraicGeometry.IsIntegral i.image := by
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A).image i.toImage
        i.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem liftToAmbientAux (a : Modification W X) (hx : IsNormal X.S)
    (f : Y.S ⟶ X.S) (P : Prime X) (hP : f (genericPoint Y.S) = P.val) :
    ∃ (U : Variety k) (b : Modification U Y) (g : U.S ⟶ W.S),
      IsNormal U.S ∧ g ≫ a.f = b.f ≫ f ∧
      (AlgebraicGeometry.IsFinite f → AlgebraicGeometry.IsFinite g) := by
  obtain ⟨E,hE,_⟩ := a.primeOver hx P
  obtain ⟨i,hi⟩ := liftPoint a E.val _ (hE.trans hP.symm)
    (a.stalkIsoOverPrime hx E P hE) (f.stalkMap (genericPoint Y.S))
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk] at hi
  let j := pullback.lift i (Y.S.fromSpecStalk (genericPoint Y.S)) hi
  have hp : IsProjectiveMorphism (pullback.snd a.f f) :=
    IsProjectiveMorphism.baseChange a.projective.1 f
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd a.f f)
  have : QuasiCompact j := inferInstance
  have := graphIntegral j
  let c := j.imageι ≫ pullback.snd a.f f
  have hc : IsProjectiveMorphism c :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion j.imageι hp
  have := isProper_of_isProjectiveMorphism _ hc
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let V : Variety k := ⟨j.image, c ≫ Y.toSpec, Resolution.quasiProjective_comp (X := Y) c hc⟩
  have hb : IsBirational (j.toImage ≫ c) := by
    rw [show j.toImage ≫ c = Y.S.fromSpecStalk (genericPoint Y.S) by simp [c,j]]
    have h : genericPoint (Spec Y.S.functionField) = IsLocalRing.closedPoint Y.S.functionField :=
      Subsingleton.elim (α := PrimeSpectrum Y.S.functionField) _ _
    apply Resolution.generic_birational
    · rw [h]; exact Scheme.fromSpecStalk_closedPoint
    · rw [h]; exact isIso_stalkMap_fromSpecStalk_closedPoint _ _
  obtain ⟨v,hv⟩ := Resolution.modification_of_birational (T := V) (X := Y) c ⟨hc,rfl⟩
    (Resolution.birational_of_section j.toImage c hb)
  obtain ⟨U,u,hu,hfin⟩ := Resolution.normalization V
  refine ⟨U,Resolution.compose v u,u.f ≫ j.imageι ≫ pullback.fst a.f f,hu,?_,?_⟩
  · change _ = (u.f ≫ v.f) ≫ f
    rw [hv]
    simp only [c,Category.assoc,pullback.condition]
  · intro hf
    infer_instance

theorem liftToAmbient (a : Modification W X) (hx : IsNormal X.S)
    (f : Y.S ⟶ X.S) (P : Prime X) (hP : f (genericPoint Y.S) = P.val) :
    ∃ (U : Variety k) (b : Modification U Y) (g : U.S ⟶ W.S),
      IsNormal U.S ∧ g ≫ a.f = b.f ≫ f := by
  obtain ⟨U,b,g,hu,he,_⟩ := liftToAmbientAux a hx f P hP
  exact ⟨U,b,g,hu,he⟩

theorem liftToAmbientFinite (a : Modification W X) (hx : IsNormal X.S)
    (f : Y.S ⟶ X.S) (hf : AlgebraicGeometry.IsFinite f) (P : Prime X) (hP : f (genericPoint Y.S) = P.val) :
    ∃ (U : Variety k) (b : Modification U Y) (g : U.S ⟶ W.S),
      IsNormal U.S ∧ g ≫ a.f = b.f ≫ f ∧ AlgebraicGeometry.IsFinite g := by
  obtain ⟨U,b,g,hu,he,h⟩ := liftToAmbientAux a hx f P hP
  exact ⟨U,b,g,hu,he,h hf⟩

theorem mapGeneric (a : Modification W X) : a.f (genericPoint W.S) = genericPoint X.S := by
  have hp := a.birational.bijOn.mapsTo (show genericPoint W.S ∈ genericPoints W.S by
    rw [genericPoints_eq_singleton];rfl)
  rwa [genericPoints_eq_singleton,Set.mem_singleton_iff] at hp

theorem genericSurjective (b : Modification T Y) {f : Y.S ⟶ X.S}
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) :
    Function.Surjective ((b.f ≫ f).stalkMap (genericPoint T.S)) := by
  have := b.birational.isIso_stalkMap (genericPoint T.S)
    (by rw [genericPoints_eq_singleton];rfl)
  rw [Scheme.Hom.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso (b.f.stalkMap (genericPoint T.S))).2.comp
    (show Function.Surjective (f.stalkMap (b.f (genericPoint T.S))) by
      rw [mapGeneric]; exact hf)

theorem strictImage (a : Modification W X) (hx : IsNormal X.S)
    (g : T.S ⟶ W.S) (P : Prime X) (h : a.f (g (genericPoint T.S)) = P.val) :
    ∃ E : Prime W, a.f E.val = P.val ∧ g (genericPoint T.S) = E.val := by
  obtain ⟨E,hE,_⟩ := a.primeOver hx P
  obtain ⟨V,hV,hi⟩ := a.isoAtPrime hx P
  let y : a.f ⁻¹ᵁ V := ⟨g (genericPoint T.S),show a.f _ ∈ V by rw [h];exact hV⟩
  let z : a.f ⁻¹ᵁ V := ⟨E.val,show a.f E.val ∈ V by rw [hE];exact hV⟩
  have he : (a.f ∣_ V) y = (a.f ∣_ V) z := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe a.f V y).trans
      ((h.trans hE.symm).trans (morphismRestrict_base_coe a.f V z).symm)
  exact ⟨E,hE,congrArg Subtype.val ((a.f ∣_ V).homeomorph.injective he)⟩

theorem restrictionAlong (b : Modification T Y) {f : Y.S ⟶ X.S} {t : X.F} {s : Y.F}
    (h : RestrictsFunction f t s) : RestrictsFunction (b.f ≫ f) t (b.pull s) := by
  obtain ⟨z,hz,rfl⟩ := h
  have he (u : Y.S.functionField) : Graphs.germ Y (genericPoint Y.S) u = u := by
    change Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) u = u
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [← he (f.stalkMap (genericPoint Y.S) z)]
  have aux (y : Y.S) (u : X.S.presheaf.stalk (f y))
      (hy : b.f (genericPoint T.S) = y) (hu : Graphs.germ X (f y) u = t) :
      RestrictsFunction (b.f ≫ f) t (b.pull (Graphs.germ Y y (f.stalkMap y u))) := by
    subst y
    refine ⟨u,hu,?_⟩
    rw [Scheme.Hom.stalkMap_comp,Graphs.germ,← b.pull_stalk]
    change _ = T.S.presheaf.stalkSpecializes (specializes_refl (genericPoint T.S)) _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  exact aux _ z (mapGeneric b) hz

theorem restrictionSquare (b : Modification T Y) (a : Modification W X)
    {f : Y.S ⟶ X.S} {g : T.S ⟶ W.S} (he : g ≫ a.f = b.f ≫ f)
    {t : X.F} {s : Y.F} (h : RestrictsFunction f t s) :
    RestrictsFunction g (a.pull t) (b.pull s) := by
  have ht := restrictionAlong b h
  rw [← he] at ht
  obtain ⟨z,hz,hz'⟩ := ht
  refine ⟨a.f.stalkMap (g (genericPoint T.S)) z,?_,?_⟩
  · exact (a.pull_stalk _ z).trans (congrArg a.pull hz)
  · rw [Scheme.Hom.stalkMap_comp] at hz'
    exact hz'

private theorem pullLocal {r : ℕ} (a : Modification W X) (Q : Prime W) (x : X.S)
    (hq : a.f Q.val ⤳ x) (c : Fin r → ℝ) (A : Fin r → Divisor X) (t : Fin r → X.F)
    (h : ∀ i, LocalEquation (A i) x (t i)) :
    PullbackCoeff a (∑ i, c i • A i) Q (∑ i, c i * (ord Q (a.pull (t i)) : ℝ)) := by
  choose V hv he using h
  let U : X.S.Opens := ⟨⋂ i, (V i : Set X.S),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
  apply PullbackCoeff.of_finite a Q U (hq.mem_open U.isOpen (Set.mem_iInter.mpr hv)) c t
    (fun i => (he i).1)
  intro P hp
  rw [Finset.sum_apply']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.smul_apply,smul_eq_mul,(he i).2 P (Set.mem_iInter.mp hp i)]

theorem pullSquare {r : ℕ} (b : Modification T Y) (a : Modification W X)
    (hx : IsNormal X.S) {f : Y.S ⟶ X.S} {g : T.S ⟶ W.S} (he : g ≫ a.f = b.f ≫ f)
    (E : Prime T) (c : Fin r → ℝ) (A : Fin r → Divisor X) (H : Fin r → Divisor Y)
    (h : ∀ (y : Y.S) (i : Fin r), ∃ (t : X.F) (s : Y.F),
      LocalEquation (A i) (f y) t ∧ RestrictsFunction f t s ∧ LocalEquation (H i) y s)
    {D : Divisor W} (hd : PullsTo a (∑ i, c i • A i) D) :
    ∃ (u : Fin r → W.F) (v : Fin r → T.F),
      (∀ i, u i ≠ 0 ∧ RestrictsFunction g (u i) (v i) ∧ v i ≠ 0) ∧
      (∀ Q : Prime W, Q.val ⤳ g E.val → D Q = ∑ i, c i * (ord Q (u i) : ℝ)) ∧
      PullbackCoeff b (∑ i, c i • H i) E (∑ i, c i * (ord E (v i) : ℝ)) := by
  choose t s ht hs hu using h (b.f E.val)
  refine ⟨a.pull ∘ t,b.pull ∘ s,fun i => ?_,fun Q hQ => ?_,
    pullLocal b E _ (specializes_refl _) c H s hu⟩
  · obtain ⟨_,_,ht',_⟩ := ht i
    obtain ⟨_,_,hu',_⟩ := hu i
    exact ⟨(map_ne_zero a.pull).mpr ht',restrictionSquare b a he (hs i),(map_ne_zero b.pull).mpr hu'⟩
  · have he' : a.f (g E.val) = f (b.f E.val) := congrArg (fun u : T.S ⟶ X.S => u E.val) he
    exact (hd Q).unique (pullLocal a Q _ ((hQ.map a.f.continuous).trans
      (specializes_of_eq he')) c A t ht) hx

end BCHM.Adjunction
end
