module

public import BCHM.Session5.CurveRestrictions
import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Sections on product varieties and detection by closed points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.NR.Line
variable {k : Type u} [Field k] {X Y C : Variety k}

theorem closed_detect (X : Variety k) {s : Set X.S} (hs : IsLocallyClosed s)
    (h : ∀ x : X.S, IsClosed ({x} : Set X.S) → x ∉ s) {z : X.S} : z ∉ s := by
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  intro hz
  obtain ⟨x,hx,hc⟩ := nonempty_inter_closedPoints ⟨z,hz⟩ hs
  exact h x hc hx

theorem constant_of_closed (f : X.S ⟶ Y.S) {y : Y.S} (hy : IsClosed ({y} : Set Y.S))
    (h : ∀ x : X.S, IsClosed ({x} : Set X.S) → f x = y) (z : X.S) : f z = y :=
  not_not.mp (closed_detect X (hy.preimage f.continuous).isOpen_compl.isLocallyClosed
    (fun x hx hn => hn (h x hx)) (z := z))

variable [IsAlgClosed k]

theorem closed_image (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec)
    {x : X.S} (hx : IsClosed ({x} : Set X.S)) : IsClosed ({f x} : Set Y.S) := by
  have := varietyFiniteType X
  have := varietyFiniteType Y
  let p := pointOfClosedPoint X.toSpec x hx
  have hp : (p ≫ f) ≫ Y.toSpec = 𝟙 _ := by
    rw [Category.assoc,hf,pointOfClosedPoint_comp]
  have h := (pointEquivClosedPoint Y.toSpec ⟨p ≫ f,hp⟩).property
  change IsClosed ({f (p (IsLocalRing.closedPoint k))} : Set Y.S) at h
  rwa [show p (IsLocalRing.closedPoint k) = x from pointOfClosedPoint_apply _ _ _ _] at h

def fibre (P : Product X C) (x : X.S) (hx : IsClosed ({x} : Set X.S)) : C.S ⟶ P.W.S :=
  (P.firstSection x hx).choose

theorem fibre_snd (P : Product X C) (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    fibre P x hx ≫ P.snd = 𝟙 _ := (P.firstSection x hx).choose_spec.1

theorem fibre_fst (P : Product X C) (x : X.S) (hx : IsClosed ({x} : Set X.S)) (c : C.S) :
    P.fst (fibre P x hx c) = x := (P.firstSection x hx).choose_spec.2 c

theorem fibre_map {Q : Product X C} {P : Product Y C}
    {f : X.S ⟶ Y.S} (hf : f ≫ Y.toSpec = X.toSpec) {g : Q.W.S ⟶ P.W.S}
    (h₁ : g ≫ P.fst = Q.fst ≫ f) (h₂ : g ≫ P.snd = Q.snd)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    fibre Q x hx ≫ g = fibre P (f x) (closed_image f hf hx) := by
  refine Completion.firstUnique P (closed_image f hf hx) ?_ ?_ (fibre_snd _ _ _) (fibre_fst _ _ _)
  · rw [Category.assoc,h₂,fibre_snd]
  · intro c
    rw [Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h₁,Scheme.Hom.comp_apply,fibre_fst]

theorem fibre_factor {Q : Product X C} {P : Product Y C}
    {f : X.S ⟶ Y.S} {g : Q.W.S ⟶ P.W.S}
    (h₁ : g ≫ P.fst = Q.fst ≫ f) (h₂ : g ≫ P.snd = Q.snd)
    {y : Y.S} (hy : IsClosed ({y} : Set Y.S))
    (h : ∀ x : X.S, IsClosed ({x} : Set X.S) → f x = y) :
    g = Q.snd ≫ fibre P y hy := by
  refine Completion.overUnique P hy h₂ ?_ ?_ ?_
  · intro z
    rw [← Scheme.Hom.comp_apply,h₁,Scheme.Hom.comp_apply]
    exact constant_of_closed f hy h _
  · rw [Category.assoc,fibre_snd,Category.comp_id]
  · intro z
    exact fibre_fst P _ hy _

end BCHM.NR.Line
end
