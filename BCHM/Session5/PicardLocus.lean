module

public import BCHM.Session5.PicardFamilies
public import BCHM.Session5.PicardBase

/-! Restricting a universal class to the open locus determined by its classes on points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Line
open Stacks.Picard
variable {k : Type u} [Field k] {C J T : Variety k}
  {Y : Over (Spec (.of k))}

def pointClass (C : Variety k) (L : ofScheme (pullback C.toSpec Y.hom)) (r : RatPoint Y) :
    ofScheme C.S := schemePullbackClass (atPoint C r) L

variable [IsAlgClosed k]

theorem fibre_class (hn : IsNormal C.S) (ht : IsNormal T.S)
    (Q : Product T C) (a : Over.mk T.toSpec ⟶ Y)
    (L : ofScheme (pullback C.toSpec Y.hom)) (N : ofScheme T.S)
    (t : T.S) (h : IsClosed ({t} : Set T.S)) :
    value Q (schemePullbackClass (into Q a) L + schemePullbackClass Q.fst N) t h =
      pointClass C L (closedPoint T t h ≫ a) := by
  rw [value,schemePullbackClass_add,schemePullbackClass_comp,schemePullbackClass_comp,
    fibre_into,pull_constant ht hn _ _ N,add_zero]
  · rfl
  · intro x y
    simp only [Scheme.Hom.comp_apply,fibre_fst]

theorem classifier (hn : IsNormal C.S) {δ : ofScheme C.S → Prop}
    (hj : IsNormal J.S) (hp : IsHProjective J.toSpec) (P : Product J C)
    (i : Over.mk J.toSpec ⟶ Y) [IsOpenImmersion i.left]
    (L : ofScheme (pullback C.toSpec Y.hom))
    (hbij : Set.BijOn (pointClass C L) {r | Set.range r.left ⊆ Set.range i.left} {e | δ e})
    (hdeg : ∀ r, δ (pointClass C L r) → Set.range r.left ⊆ Set.range i.left)
    (hall : ∀ (T : Variety k) (Q : Product T C) (B : ofScheme Q.W.S),
        ∃ (a : Over.mk T.toSpec ⟶ Y) (N : ofScheme T.S),
          B = schemePullbackClass (into Q a) L + schemePullbackClass Q.fst N) :
    Nonempty (Classifier C δ) := by
  have ev (j : J.S) (h : IsClosed ({j} : Set J.S)) :
      value P (schemePullbackClass (into P i) L) j h =
      pointClass C L (closedPoint J j h ≫ i) := by
    rw [value,schemePullbackClass_comp,fibre_into]
    rfl
  have mem (j : J.S) (h : IsClosed ({j} : Set J.S)) :
      Set.range (closedPoint J j h ≫ i).left ⊆ Set.range i.left := by
    rintro _ ⟨t,rfl⟩
    exact ⟨(closedPoint J j h).left t,rfl⟩
  refine ⟨⟨J,hp,hj,P,schemePullbackClass (into P i) L,?_,?_,?_⟩⟩
  · intro j h
    rw [ev]
    exact hbij.mapsTo (mem _ _)
  · intro E hE
    obtain ⟨r,hr,eq⟩ := hbij.surjOn hE
    obtain ⟨j,hj',rfl⟩ := factor_point i r hr
    refine ⟨j,⟨hj',(ev _ _).trans eq⟩,?_⟩
    rintro z ⟨hz,he⟩
    have e := hbij.injOn (mem z hz) (mem j hj') (((ev z hz).symm.trans he).trans eq.symm)
    have e' := congrArg (fun r : RatPoint Y => r.left) e
    change (closedPoint J z hz).left ≫ i.left = (closedPoint J j hj').left ≫ i.left at e'
    have e'' := (cancel_mono i.left).mp e'
    let t := IsLocalRing.closedPoint k
    exact (closedPoint_apply J z hz t).symm.trans
      ((congrArg (fun u : Spec (.of k) ⟶ J.S => u t) e'').trans (closedPoint_apply J j hj' t))
  · intro T ht Q B h
    obtain ⟨a,N,rfl⟩ := hall T Q B
    have ha := in_range a i (fun t htc => hdeg _ (by
      rw [← fibre_class hn ht Q a L N t htc]
      exact h t htc))
    obtain ⟨f,hf,hi⟩ := lift_into a i ha
    obtain ⟨g,hg,hg',he⟩ := into_factor (P := P) (Q := Q) f hf hi
    exact ⟨f,hf,g,hg,hg',N,by rw [schemePullbackClass_comp,he]⟩

end BCHM.NR.Line
end
