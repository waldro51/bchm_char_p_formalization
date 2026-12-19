module
public import BCHM.Session2.ChartOpen
public import BCHM.Session2.CutCentre
public import BCHM.Session2.FloorPrime
import BCHM.Session1.Restriction
import BCHM.Session2.AdjunctionSmall

/-! Evaluation at the old crossing factors through each of the
normalizations. We use the base stalk to compare the two residue maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Cuts
open Resolution
variable {k : Type u} [Field k] {X Y T W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D}

def atMap (f : Y.S ⟶ X.S) (y : Y.S) {x : X.S} (h : f y = x) :
    X.S.presheaf.stalk x →+* Y.S.presheaf.stalk y := by
  subst x
  exact (f.stalkMap y).hom

theorem atMap_comp (f : Y.S ⟶ X.S) (g : T.S ⟶ Y.S) (t : T.S) {y : Y.S} {x : X.S}
    (hg : g t = y) (hf : f y = x) :
    atMap (g ≫ f) t (show (g ≫ f) t = x by rw [Scheme.Hom.comp_apply,hg,hf]) =
      (atMap g t hg).comp (atMap f y hf) := by
  subst y x
  change ((g ≫ f).stalkMap t).hom = (g.stalkMap t).hom.comp (f.stalkMap (g t)).hom
  rw [Scheme.Hom.stalkMap_comp]
  rfl

theorem atMap_congr {f g : Y.S ⟶ X.S} (h : f = g) (y : Y.S) {x : X.S}
    (hf : f y = x) (hg : g y = x) : atMap f y hf = atMap g y hg := by
  subst g
  rfl

theorem atMap_onto (f : Y.S ⟶ X.S) (y : Y.S) {x : X.S} (h : f y = x) :
    Function.Surjective (atMap f y h) ↔ Function.Surjective (f.stalkMap y) := by
  subst x
  rfl

abbrev value (X : Variety k) (x : X.S) : X.S.presheaf.stalk x →+* X.F :=
  algebraMap (X.S.presheaf.stalk x) X.S.functionField

theorem restrict_at (f : Y.S ⟶ X.S) (y : Y.S) {x : X.S} (h : f y = x)
    (z : X.S.presheaf.stalk x) :
    RestrictsFunction f (value X x z) (value Y y (atMap f y h z)) := by
  subst x
  exact Session1.restrict_germ f y z

theorem restrict_at_generic (f : Y.S ⟶ X.S) {x : X.S} (h : f (genericPoint Y.S) = x)
    (z : X.S.presheaf.stalk x) : RestrictsFunction f (value X x z) (atMap f _ h z) := by
  subst x
  exact ⟨z,rfl,rfl⟩

theorem pull_at (a : Modification T Y) (t : T.S) {y : Y.S}
    (e : a.f t = y) (z : Y.S.presheaf.stalk y) :
    a.pull (value Y y z) = value T t (atMap a.f t e z) := by
  subst y
  exact stalk_comm a t z

theorem pull_generic (a : Modification T Y) (z : Y.F) :
    a.pull z = atMap a.f _ (Refinement.generic a) z := by
  have h := pull_at a _ (Refinement.generic a) z
  change a.pull (Y.S.presheaf.stalkSpecializes (specializes_refl (genericPoint Y.S)) z) =
    T.S.presheaf.stalkSpecializes (specializes_refl (genericPoint T.S)) _ at h
  rw [TopCat.Presheaf.stalkSpecializes_refl,TopCat.Presheaf.stalkSpecializes_refl] at h
  exact h

theorem baseIso (ht : Retained C) : Function.Bijective (D.f.f.stalkMap C.x).hom := by
  obtain ⟨V,hV,hi⟩ := Adjunction.isoSmall D.f D.contr.2.1 D.small _ (.inl ht.le)
  let y : D.f.f ⁻¹ᵁ V := ⟨C.x,hV⟩
  have : IsIso (D.f.f.stalkMap C.x) :=
    (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap D.f.f V y)).mp (((isIso_iff_isIso_stalkMap _).mp hi).2 y)
  exact ConcreteCategory.bijective_of_isIso _

def back (ht : Retained C) :=
  (RingEquiv.ofBijective (D.f.f.stalkMap C.x).hom (baseIso ht)).symm

theorem back_eq (ht : Retained C) (z : X.S.presheaf.stalk C.x) :
    D.f.f.stalkMap C.x (back ht z) = z :=
  (RingEquiv.ofBijective _ (baseIso ht)).apply_symm_apply z

variable (R : Side C L) {E : Prime R.T}

theorem overPoint (ht : Retained C) (he : R.π E.val = D.f.f C.x)
    (v : R.V.S) (hv : R.s.f v = E.val) : R.ν.ι (R.r.f v) = C.x := by
  symm
  apply FloorInput.smallInjective D _ _ ht.le
  change D.f.f C.x = (R.r.f ≫ R.ν.ι ≫ D.f.f) v
  rw [R.comm,Scheme.Hom.comp_apply,hv,he]

theorem square (he : R.π E.val = D.f.f C.x)
    (v : R.V.S) (hv : R.s.f v = E.val) (hy : R.ν.ι (R.r.f v) = C.x)
    (w : W.S.presheaf.stalk (D.f.f C.x)) :
    R.r.f.stalkMap v (atMap R.ν.ι _ hy (D.f.f.stalkMap C.x w)) =
      atMap R.s.f v hv (atMap R.π E.val he w) := by
  have h₁ := atMap_comp D.f.f R.ν.ι (R.r.f v) hy rfl
  have h₂ := atMap_comp (R.ν.ι ≫ D.f.f) R.r.f v rfl
    (show (R.ν.ι ≫ D.f.f) (R.r.f v) = D.f.f C.x from congrArg D.f.f hy)
  have h₃ := atMap_comp R.π R.s.f v hv he
  have h := atMap_congr R.comm v (x := D.f.f C.x)
    (congrArg D.f.f hy) ((congrArg R.π hv).trans he)
  rw [h₂,h₁,h₃] at h
  exact DFunLike.congr_fun h w

theorem ontoFloor (ht : Retained C) (he : R.π E.val = D.f.f C.x)
    (hl : (D.S.divisor+D.A.divisor+D.B) L ≠ 0) :
    Function.Surjective (R.π.stalkMap E.val) := by
  obtain ⟨P,hp,_⟩ := R.s.primeOver R.normal E
  have hy := overPoint R ht he _ hp
  have hc := FloorInput.primeUnder R.ν.ι R.ν.finite
    (by rw [R.ν.generic];exact L.property) (R.r.f P.val) (by rw [hy];exact C.codim)
  have hu := (atMap_onto R.ν.ι _ hy).mpr
    (ontoSnc R.ν _ hl (by rw [hy];exact C.snc))
  have hr := bijective_stalkMap R.r R.ν.normal P.val hc
  have hs : Function.Injective (atMap R.s.f _ hp) := by
    have h : ∀ (t : R.T.S) (e : R.s.f P.val = t), Function.Injective (atMap R.s.f _ e) := by
      rintro _ rfl
      exact (bijective_stalkMap R.s R.normal P.val (by rw [hp];exact E.property)).1
    exact h _ hp
  apply (atMap_onto _ _ he).mp
  intro z
  obtain ⟨a,ha⟩ := hr.2 (atMap R.s.f _ hp z)
  obtain ⟨b,rfl⟩ := hu a
  obtain ⟨w,rfl⟩ := (baseIso ht).2 b
  exact ⟨w,hs ((square R he _ hp hy w).symm.trans ha)⟩

theorem evaluate (ht : Retained C) (he : R.π E.val = D.f.f C.x)
    (ν : Normalization E T) (z : X.S.presheaf.stalk C.x) :
    ∃ c : R.U.F, RestrictsFunction R.ν.ι (value X C.x z) c ∧
      RestrictsFunction ν.ι (R.field c)
        (atMap (ν.ι ≫ R.π) _ ((congrArg R.π ν.generic).trans he) (back ht z)) := by
  obtain ⟨P,hp,_⟩ := R.s.primeOver R.normal E
  have hy := overPoint R ht he _ hp
  refine ⟨_,restrict_at R.ν.ι _ hy z,?_⟩
  have h : R.field (value R.U (R.r.f P.val) (atMap R.ν.ι _ hy z)) =
      value R.T E.val (atMap R.π _ he (back ht z)) := by
    apply R.s.pull.injective
    rw [Side.field,RingEquiv.trans_apply,RingEquiv.apply_symm_apply,
      pull_at R.s P.val hp,show R.r.pull _ = _ from stalk_comm R.r P.val (atMap R.ν.ι _ hy z)]
    have e := square R he _ hp hy (back ht z)
    rw [back_eq] at e
    rw [e]
  rw [h,atMap_comp R.π ν.ι _ ν.generic he]
  exact restrict_at_generic ν.ι ν.generic _

end BCHM.Comparison.Cuts
end
