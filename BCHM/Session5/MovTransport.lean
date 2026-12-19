module

public import BCHM.Session5.MovActions
public import BCHM.Session5.DesModels
public import BCHM.Session5.MovConcavity
public import BCHM.Session5.MovLifts
import BCHM.Session2.ResolutionGraph

/-! Transport of null curves under automorphisms of the ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y U : Variety k}

theorem projectiveIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] : IsHProjective f := by
  refine ⟨0,f ≫ (projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,?_⟩
  rw [Category.assoc,projectiveSpaceOver.zeroIsoBase_inv_comp_over,Category.comp_id]

theorem fixedRestriction (hy : IsNormal Y.S) (f : Y.S ⟶ Y.S) [IsIso f]
    {A : Divisor Y} (ha : RCartier A) (h : ∀ E ∈ A.support, f E.val = E.val)
    {B : Divisor X} (g : X.S ⟶ Y.S) (hr : Restricts g A B) :
    Restricts (g ≫ f) A B := by
  let T : Variety k := ⟨Y.S,inv f ≫ Y.toSpec,
    Resolution.quasiProjective_comp (X := Y) (inv f) (projectiveIso _)⟩
  have hbir : IsBirational (inv f) := by
    rw [isBirational_iff,genericPoints_eq_singleton,
      Set.bijOn_singleton]
    refine ⟨IsGenericPoint.eq ?_ (genericPoint_spec _),fun _ _ => inferInstance⟩
    have hs : Function.Surjective (inv f) := (inv f).homeomorph.surjective
    simpa only [Set.image_univ,hs.range_eq,closure_univ] using
      (genericPoint_spec Y.S).image (inv f).continuous
  obtain ⟨a,he⟩ := Resolution.modification_of_birational (T := T) (X := Y)
    (inv f) ⟨projectiveIso _,rfl⟩ hbir
  obtain ⟨D,hd,-,-⟩ := pullbackExists hy (show IsNormal T.S from hy) a A ha
  have he' : D = (show Divisor T from A) := by
    ext E
    have e := ringKrullDim_eq_of_ringEquiv
      (asIso ((inv f).stalkMap E.val)).commRingCatIsoToRingEquiv
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,E.property] at e
    let P : Prime Y := ⟨inv f E.val,WithBot.coe_injective e⟩
    have hp : f P.val = E.val := by
      change f (inv f E.val) = _
      rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id]
      rfl
    rw [pullPush _ hy hd P E (by rw [he])]
    change A P = A E
    by_cases hE : A E = 0
    · rw [hE]
      by_contra hn
      have e' : P = E := Subtype.ext ((h P (Finsupp.mem_support_iff.mpr hn)).symm.trans hp)
      exact hn (by rw [e'];exact hE)
    congr 1
    exact Subtype.ext (f.homeomorph.injective (hp.trans (h _ (Finsupp.mem_support_iff.mpr hE)).symm))
  rw [he'] at hd
  apply pullRestricts (a := a) hy (show IsNormal T.S from hy) hd (g ≫ f)
  rw [he,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  exact hr

variable {π : X.S ⟶ U.S}

structure Twisting (G : MapGraph π) (f : X.S ⟶ X.S) where
  g : G.W.S ⟶ G.W.S
  j : G.Y.S ⟶ G.Y.S
  iso : IsIso j
  left : g ≫ G.a.f = G.a.f ≫ f
  right : g ≫ G.b = G.b ≫ j
  O : X.S.Opens
  «over» : IsIso (G.a.f ∣_ O)
  stable : ∀ x ∈ O, f x ∈ O

variable {σ : Spec (.of k) ⟶ Spec (.of k)} [IsIso σ]
variable {f : X.S ⟶ X.S} [IsIso f]

def twistCurve (hf : f ≫ X.toSpec = X.toSpec ≫ σ) (C : Curve X) : Curve X where
  T := ⟨C.T.S,C.T.toSpec ≫ σ,(IsProjectiveMorphism.comp C.proper
    (projectiveIso σ)).isHQuasiProjective⟩
  normal := C.normal
  dim := C.dim
  proper := IsProjectiveMorphism.comp C.proper (projectiveIso σ)
  f := C.f ≫ f
  overK := by rw [Category.assoc,hf,← Category.assoc,C.overK]
  nonconstant := by
    obtain ⟨x,y,hxy⟩ := C.nonconstant
    exact ⟨x,y,fun he => hxy (f.homeomorph.injective he)⟩

variable (hf : f ≫ X.toSpec = X.toSpec ≫ σ)
variable {C : Curve X} {x : X.S}

theorem Twisting.lift {G : MapGraph π} (T : Twisting G f)
    (hx : x ∈ T.O) (hm : Meets C x)
    {l : C.T.S ⟶ G.W.S} (hl : Lifts G C l) :
    Lifts G (twistCurve hf C) (l ≫ T.g) := by
  refine ⟨?_,T.O,?_,T.over⟩
  · change (l ≫ T.g) ≫ G.a.f = C.f ≫ f
    rw [Category.assoc,T.left,← Category.assoc,hl.1]
  obtain ⟨y,rfl⟩ := hm
  exact ((genericPoint_specializes y).map (C.f ≫ f).continuous).mem_open T.O.isOpen
    (T.stable _ hx)

theorem Twisting.degree {G : Polarized π} (T : Twisting G.toMapGraph f)
    (h : ∀ E ∈ G.L.support, T.j E.val = E.val)
    (hx : x ∈ T.O) (hm : Meets C x) {d : ℝ} (hd : GraphDegree G C d) :
    GraphDegree G (twistCurve hf C) d := by
  obtain ⟨l,hl,B,hB,e⟩ := hd
  refine ⟨_,T.lift hf hx hm hl,B,?_,e⟩
  change Restricts ((l ≫ T.g) ≫ G.b) G.L (show Divisor C.T from B)
  rw [Category.assoc,T.right,← Category.assoc]
  have := T.iso
  obtain ⟨n,c,A,hA,hL⟩ := G.ample
  exact fixedRestriction G.normalY T.j ⟨n+1,c,A,fun i => (hA i).2.1,hL⟩ h (l ≫ G.b) hB

theorem Twisting.notContracted {G : MapGraph π} (T : Twisting G f)
    (hx : x ∈ T.O) (hm : Meets C x) (hn : ¬ Contracted G C) :
    ¬ Contracted G (twistCurve hf C) := by
  rintro ⟨l,hl,h⟩
  obtain ⟨y,rfl⟩ := hm
  have := T.over
  have := isProper_of_isProjectiveMorphism G.a.f G.a.projective.1
  have ho := ((genericPoint_specializes y).map C.f.continuous).mem_open T.O.isOpen hx
  obtain ⟨g,hg⟩ := liftCurveOverOpen C G.a.f _ ho
  have hg' : Lifts G C g := ⟨hg,T.O,ho,T.over⟩
  rw [hl.unique (T.lift hf hx ⟨_,rfl⟩ hg')] at h
  have := T.iso
  apply hn
  refine ⟨g,hg',fun a b => T.j.homeomorph.injective ?_⟩
  specialize h a b
  change (T.g ≫ G.b) (g a) = (T.g ≫ G.b) (g b) at h
  rw [T.right] at h
  exact h

end BCHM.NV
end

/-! Simultaneous equivariance for the countable list of graphs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem markGraph (hp : ProjectiveOver π) (Q : MapGraph π) (R : Set Q.Y.S)
    (hR : R.Countable) :
    ∃ (O : X.S.Opens) (S : Set X.F) (T : Set k),
      (O : Set X.S).Nonempty ∧ S.Countable ∧ T.Countable ∧
      ∀ (σ : k ≃+* k) (A : FieldAction σ X),
      (∀ z ∈ S, A.τ z = z) → (∀ c ∈ T, σ c = c) →
      ∃ u : Twisting Q A.f, u.O = O ∧ ∀ y ∈ R, u.j y = y := by
  have := isProper_of_isProjectiveMorphism Q.a.f Q.a.projective.1
  obtain ⟨O,hO,hiso⟩ := isoOpenOfBirational Q.a.f Q.a.birational
  have hb : Q.b ≫ Q.Y.toSpec = Q.W.toSpec := by
    rw [← Q.projective.2,← Category.assoc,Q.compatible,Category.assoc,hp.2,Q.a.projective.2]
  obtain ⟨P,hP,h⟩ := markOpen (X := X) O
  obtain ⟨S,T,hS,hT,ha⟩ := markMorphism Q.a.f Q.a.projective.2
  obtain ⟨V,W,hV,hW,hb'⟩ := markMorphism Q.b hb
  have : Countable R := hR.to_subtype
  choose Y hY hey using fun y : R => markPoint (X := Q.Y) y.val
  obtain ⟨c,hc,hc'⟩ := actionWithMarks Q.W (S ∪ V) (hS.union hV)
  obtain ⟨d,hd,hd'⟩ := actionWithMarks Q.Y (W ∪ ⋃ y, Y y) (hW.union (Set.countable_iUnion hY))
  refine ⟨O,P ∪ T,c ∪ d,hO,hP.union hT,hc.union hd,fun σ A hA hσ => ?_⟩
  obtain ⟨B,hB⟩ := hc' σ fun z hz => hσ z (.inl hz)
  obtain ⟨C,hC⟩ := hd' σ fun z hz => hσ z (.inr hz)
  let u : Twisting Q A.f := {
    g := B.f
    j := C.f
    iso := C.iso
    left := ha σ B A (fun z hz => hB z (.inl hz)) (fun z hz => hA z (.inr hz))
    right := hb' σ B C (fun z hz => hB z (.inr hz)) (fun z hz => hC z (.inl hz))
    O := O
    «over» := hiso
    stable := fun x hx => (h σ A (fun z hz => hA z (.inl hz)) x).mpr hx }
  exact ⟨u,rfl,fun y hy => hey ⟨y,hy⟩ σ C fun z hz =>
    hC z (.inr (Set.mem_iUnion.mpr ⟨_,hz⟩))⟩

def Wanted (G : ℕ → Polarized π) (Q : MapGraph π) (p : Prop) (C : Curve X) : Prop :=
  NullCurve G C ∧ (p → ¬ Contracted Q C)

theorem transportWanted (hp : ProjectiveOver π) (G : ℕ → Polarized π)
    (Q : MapGraph π) (p : Prop) (R : Set X.F) (hR : R.Countable) :
    ∃ T : Set k, T.Countable ∧ VeryGeneral X fun x => ∀ C : Curve X,
      Meets C x → Wanted G Q p C → ∀ σ : k ≃+* k, (∀ c ∈ T, σ c = c) →
      ∃ (A : FieldAction σ X) (D : Curve X), (∀ z ∈ R, A.τ z = z) ∧
        Wanted G Q p D ∧ Meets D (A.f x) ∧ Set.range D.f = A.f '' Set.range C.f := by
  obtain ⟨O,S,T,hO,hS,hT,h⟩ := markGraph hp Q ∅ Set.countable_empty
  let Y (i) : Set (G i).Y.S := (fun E : Prime (G i).Y => E.val) '' ((G i).L.support : Set (Prime (G i).Y))
  choose V H M hV hH hM hh using fun i =>
    markGraph hp (G i).toMapGraph (Y i) ((G i).L.support.countable_toSet.image _)
  obtain ⟨L,N,hL,hN,hπ⟩ := markMorphism π hp.2
  obtain ⟨a,ha,ha'⟩ := actionWithMarks U N hN
  obtain ⟨b,hb,hb'⟩ := actionWithMarks X (R ∪ S ∪ L ∪ ⋃ i, H i)
    (((hR.union hS).union hL).union (Set.countable_iUnion hH))
  refine ⟨T ∪ a ∪ b ∪ ⋃ i, M i,((hT.union ha).union hb).union (Set.countable_iUnion hM),
    fun i => (O : Set X.S)ᶜ ∪ (V i : Set X.S)ᶜ,fun i => ?_,?_⟩
  · let x := genericPoint X.S
    obtain ⟨y,hy⟩ := hO
    obtain ⟨z,hz⟩ := hV i
    have hx : x ∈ O := (genericPoint_specializes y).mem_open O.isOpen hy
    have hx' : x ∈ V i := (genericPoint_specializes z).mem_open (V i).isOpen hz
    exact ⟨O.isOpen.isClosed_compl.union (V i).isOpen.isClosed_compl,
      fun e => (e.ge (Set.mem_univ x)).elim (fun h => h hx) (fun h => h hx')⟩
  intro x _ hx C hm hC σ hσ
  obtain ⟨A,hA⟩ := hb' σ fun z hz => hσ z (.inl (.inr hz))
  obtain ⟨B,hB⟩ := ha' σ fun z hz => hσ z (.inl (.inl (.inr hz)))
  have e := hπ σ A B (fun z hz => hA z (.inl (.inr hz))) hB
  obtain ⟨u,hu,-⟩ := h σ A (fun z hz => hA z (.inl (.inl (.inr hz))))
    (fun z hz => hσ z (.inl (.inl (.inl hz))))
  have hi : IsIso (CommRingCat.ofHom σ.toRingHom) := σ.toCommRingCatIso.isIso_hom
  let D := twistCurve A.base C
  refine ⟨A,D,fun z hz => hA z (.inl (.inl (.inl hz))),⟨?_,?_⟩,?_,?_⟩
  · obtain ⟨hv,d,hd,ht⟩ := hC.1
    refine ⟨?_,d,fun i => ?_,ht⟩
    · intro r s
      change (A.f ≫ π) (C.f r) = (A.f ≫ π) (C.f s)
      rw [e]
      exact congrArg B.f (hv r s)
    obtain ⟨v,hv,hfix⟩ := hh i σ A
      (fun z hz => hA z (.inr (Set.mem_iUnion.mpr ⟨i,hz⟩)))
      (fun z hz => hσ z (.inr (Set.mem_iUnion.mpr ⟨i,hz⟩)))
    have hx' : x ∈ v.O := by rw [hv];exact not_not.mp fun hn => hx i (.inr hn)
    exact v.degree A.base (fun E hE => hfix _ ⟨E,hE,rfl⟩) hx' hm (hd i)
  · have hx' : x ∈ u.O := by rw [hu]; exact not_not.mp fun hn => hx 0 (.inl hn)
    exact fun hp => u.notContracted A.base hx' hm (hC.2 hp)
  · obtain ⟨y,rfl⟩ := hm
    exact ⟨y,rfl⟩
  · exact Set.range_comp A.f C.f

end BCHM.NV
end
