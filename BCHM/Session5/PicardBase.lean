module

public import BCHM.Session5.PicardFibre
public import BCHM.Session5.Avoid
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Comparing a product in either order with the base changes of a curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Line
variable {k : Type u} [Field k] {X J C : Variety k}
  {Y : Over (Spec (.of k))}

abbrev RatPoint (Y : Over (Spec (.of k))) := Over.mk (𝟙 (Spec (.of k))) ⟶ Y

def atPoint (C : Variety k) (r : RatPoint Y) : C.S ⟶ pullback C.toSpec Y.hom :=
  pullback.lift (𝟙 _) (C.toSpec ≫ r.left) (by
    rw [Category.id_comp,Category.assoc,Over.w]
    exact (Category.comp_id _).symm)

def into (P : Product X C) (a : Over.mk X.toSpec ⟶ Y) :
    P.W.S ⟶ pullback C.toSpec Y.hom :=
  pullback.lift P.snd (P.fst ≫ a.left) (by
    rw [Category.assoc,Over.w]
    exact P.square.w.symm)

theorem into_factor {Q : Product X C} {P : Product J C}
    {a : Over.mk X.toSpec ⟶ Y} {i : Over.mk J.toSpec ⟶ Y}
    (f : X.S ⟶ J.S) (hf : f ≫ J.toSpec = X.toSpec) (hi : f ≫ i.left = a.left) :
    ∃ g : Q.W.S ⟶ P.W.S, g ≫ P.fst = Q.fst ≫ f ∧ g ≫ P.snd = Q.snd ∧
      g ≫ into P i = into Q a := by
  have he : (Q.fst ≫ f) ≫ J.toSpec = Q.snd ≫ C.toSpec := by
    rw [Category.assoc,hf,Q.square.w]
  let g := P.square.lift _ _ he
  have h₁ : g ≫ P.fst = Q.fst ≫ f := P.square.lift_fst _ _ _
  have h₂ : g ≫ P.snd = Q.snd := P.square.lift_snd _ _ _
  refine ⟨g,h₁,h₂,pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc,into,into,pullback.lift_fst,pullback.lift_fst,h₂]
  · rw [Category.assoc,into,into,pullback.lift_snd,pullback.lift_snd,← Category.assoc,h₁,
      Category.assoc,hi]

variable [IsAlgClosed k]

def closedPoint (X : Variety k) (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    RatPoint (Over.mk X.toSpec) := by
  have := varietyFiniteType X
  exact Over.homMk (pointOfClosedPoint X.toSpec x hx) (pointOfClosedPoint_comp _ _ _)

theorem closedPoint_apply (X : Variety k) (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (t : Spec (.of k)) : (closedPoint X x hx).left t = x := by
  have := varietyFiniteType X
  exact pointOfClosedPoint_apply X.toSpec x hx t

theorem fibre_over (P : Product X C) (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    fibre P x hx ≫ P.fst = C.toSpec ≫ (closedPoint X x hx).left := by
  have h : (C.toSpec ≫ (closedPoint X x hx).left) ≫ X.toSpec = 𝟙 C.S ≫ C.toSpec := by
    have e : (closedPoint X x hx).left ≫ X.toSpec = 𝟙 _ := Over.w _
    rw [Category.assoc,e,Category.id_comp]
    exact Category.comp_id _
  have eq : fibre P x hx = P.square.lift _ _ h := by
    refine Completion.firstUnique P hx (fibre_snd _ _ _) (fibre_fst _ _ _)
      (P.square.lift_snd _ _ _) (fun c => ?_)
    rw [← Scheme.Hom.comp_apply,P.square.lift_fst,Scheme.Hom.comp_apply,closedPoint_apply]
  rw [eq,P.square.lift_fst]

theorem fibre_into (P : Product X C) (a : Over.mk X.toSpec ⟶ Y)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    fibre P x hx ≫ into P a = atPoint C (closedPoint X x hx ≫ a) := by
  apply pullback.hom_ext
  · rw [Category.assoc,into,atPoint,pullback.lift_fst,pullback.lift_fst,fibre_snd]
  · rw [Category.assoc,into,atPoint,pullback.lift_snd,pullback.lift_snd,
      ← Category.assoc,fibre_over,Category.assoc,Over.comp_left]

theorem in_range (a : Over.mk X.toSpec ⟶ Y) (i : Over.mk J.toSpec ⟶ Y)
    [IsOpenImmersion i.left]
    (h : ∀ x hx, Set.range (closedPoint X x hx ≫ a).left ⊆ Set.range i.left) :
    Set.range a.left ⊆ Set.range i.left := by
  rintro _ ⟨z,rfl⟩
  have hs := (i.left.isOpenEmbedding.isOpen_range.preimage a.left.continuous).isClosed_compl
  refine not_not.mp (closed_detect X hs.isLocallyClosed (fun x hx hn => ?_) (z := z))
  apply hn
  have e := h x hx (Set.mem_range_self (IsLocalRing.closedPoint k))
  exact (closedPoint_apply X x hx (IsLocalRing.closedPoint k)).subst
    (motive := fun w => a.left w ∈ Set.range i.left) e

theorem factor_point (i : Over.mk J.toSpec ⟶ Y) [IsOpenImmersion i.left]
    (r : RatPoint Y) (hr : Set.range r.left ⊆ Set.range i.left) :
    ∃ j hj, closedPoint J j hj ≫ i = r := by
  have := varietyFiniteType J
  let p := IsOpenImmersion.lift i.left r.left hr
  have hp : p ≫ i.left = r.left := IsOpenImmersion.lift_fac _ _ _
  have hp' : p ≫ J.toSpec = 𝟙 _ := by
    change p ≫ (Over.mk J.toSpec).hom = _
    rw [← Over.w i,← Category.assoc,hp,Over.w]
    rfl
  let j := pointEquivClosedPoint J.toSpec ⟨p,hp'⟩
  have he : (closedPoint J j.val j.property).left = p :=
    ext_of_apply_closedPoint_eq J.toSpec (Over.w _) hp' (closedPoint_apply J _ _ _)
  refine ⟨j.val,j.property,?_⟩
  apply Over.OverMorphism.ext
  rw [Over.comp_left,he,hp]

theorem lift_into (a : Over.mk X.toSpec ⟶ Y) (i : Over.mk J.toSpec ⟶ Y)
    [IsOpenImmersion i.left] (h : Set.range a.left ⊆ Set.range i.left) :
    ∃ f : X.S ⟶ J.S, f ≫ J.toSpec = X.toSpec ∧ f ≫ i.left = a.left := by
  let f := IsOpenImmersion.lift i.left a.left h
  have e : f ≫ i.left = a.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f,?_,e⟩
  change f ≫ (Over.mk J.toSpec).hom = _
  rw [← Over.w i,← Category.assoc,e,Over.w]
  rfl

end BCHM.NR.Line
end
