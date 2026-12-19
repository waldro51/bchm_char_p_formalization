module

public import BCHM.Bridge
public import BCHM.Session5.BigBase
public import BCHM.Session5.MovDegrees
public import BCHM.Session5.CanonicalTarget
public import BCHM.Session5.Cancellation
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Abel

/-! Positivity under passage to the intermediate base and strict
transform. Only one perturbation direction is needed to test
pseudo-effectivity, and this direction need not remain ample under
the strict transform. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X U V : Variety k}
variable {π : X.S ⟶ U.S} {g : X.S ⟶ V.S} {β : V.S ⟶ U.S}

theorem projectiveCompose (hg : ProjectiveOver g) (hb : ProjectiveOver β) :
    ProjectiveOver (g ≫ β) :=
  ⟨IsProjectiveMorphism.comp hg.1 hb.1,by rw [Category.assoc,hb.2,hg.2]⟩

def composeModel (φ : BirationalContraction g) (hb : ProjectiveOver β) :
    BirationalContraction (g ≫ β) where
  Y := φ.Y
  normal := φ.normal
  ρ := φ.ρ ≫ β
  projective := projectiveCompose φ.projective hb
  W := φ.W
  normalW := φ.normalW
  a := φ.a
  b := φ.b
  overBase := by rw [← Category.assoc,φ.overBase,Category.assoc]
  noExtraction := φ.noExtraction

variable [IsAlgClosed k] {D A B : Divisor X}

theorem bigOverIntermediate (hg : ProjectiveOver g) (hb : ProjectiveOver β)
    (hx : IsNormal X.S) (h : Big (g ≫ β) D) : Big g D := by
  have hsub : Cone g ⊆ Cone (g ≫ β) := by
    apply closure_mono
    rintro α ⟨n,C,t,hC,rfl⟩
    exact ⟨n,C,t,fun i => ⟨fun x y => congrArg β ((hC i).1 x y),(hC i).2⟩,rfl⟩
  obtain ⟨L,hl,hL⟩ := h
  refine ⟨L,(ampleConeCriterion g hg hx _ (ampleReal hl)).mpr ?_,hL⟩
  exact fun α hα => (ampleConeCriterion _ (projectiveCompose hg hb) hx _ (ampleReal hl)).mp
    hl α (hsub hα)

theorem pseudoFromEffective (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (ha : RCartier A)
    (h : ∀ t : ℝ, 0 < t → EffectiveOver π (D + t • A)) :
    PseudoEffective π D := by
  refine ⟨hd,fun H hH ε hε => ?_⟩
  obtain ⟨δ,hδ,hopen⟩ := ampleOpen π hπ hx _ _ (Session5.scaleAmple hH hε) ha
  obtain ⟨t,ht,ht'⟩ := exists_between hδ
  obtain ⟨E,hE,he⟩ := h t ht
  have ha' := hopen (-t) (by rwa [abs_neg,abs_of_pos ht])
  refine ⟨D + ε • H - E,Session5.ampleTransfer hπ hx ha' (he.congrDiff ?_),sub_le_self _ hE⟩
  rw [neg_smul]
  abel

theorem pseudoOverIntermediate (hg : ProjectiveOver g) (hb : ProjectiveOver β)
    (hx : IsNormal X.S) (h : PseudoEffective (g ≫ β) D) : PseudoEffective g D := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx (projectiveCompose hg hb)
  exact pseudoFromEffective hg hx h.1 (realCartier hH.1) fun t ht =>
    Session5.bigEffective hx (bigOverIntermediate hg hb hx (h.2 H (ampleOfCartier hH) t ht))

theorem pseudoOfLinear (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (he : RelLinEq π D A) (h : PseudoEffective π A) :
    PseudoEffective π D := by
  refine ⟨hd,fun H ha t ht => ?_⟩
  exact bigOfNumerical _ hπ hx _ _ (numericalOfLinear _ hπ hx _ _
    (he.symm.add (RelLinEq.refl _ _))) (h.2 H ha t ht)

theorem pseudoMonotone (hd : PseudoEffective π D) (ha : RCartier A) (he : D ≤ A) :
    PseudoEffective π A := by
  refine ⟨ha,fun H hh t ht => ?_⟩
  obtain ⟨L,hl,hL⟩ := hd.2 H hh t ht
  exact ⟨L,hl,hL.trans (add_le_add he le_rfl)⟩

theorem pseudoTransform (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (φ : BirationalContraction π) (hf : QFactorial φ.Y) {G : Divisor φ.Y}
    (hd : PseudoEffective π D) (h : TransformsTo φ D G) : PseudoEffective φ.ρ G := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
  obtain ⟨M,hM,_⟩ := transformUnique hx φ H
  apply pseudoFromEffective φ.projective φ.normal (realCartierOfFactorial hf G)
    (realCartierOfFactorial hf M)
  intro t ht
  apply Session5.bigEffective φ.normal
  apply bigTransform hπ hx φ _ _ (hd.2 H (ampleOfCartier hH) t ht)
  intro E P Q ha hb
  rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    h E P Q ha hb,hM E P Q ha hb]

end BCHM.NV
end
