module
public import BCHM.Session3.GenericTree
public import BCHM.Session3.ValBadContraction
public import BCHM.Session3.ValBadFailure
import BCHM.Session3.GenericOrders
import BCHM.Session3.GraphCut

/-! The base coordinates remain fixed throughout a tower. The character
and its target field may change each time the complement is localized. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T U : Variety k} {A : Subring T.F} {Z Y : Chart T}
  {p b n : ℕ}

structure Above (U : Variety k) (A : Subring T.F) (Z : Chart T) where
  g : Z.W.S ⟶ U.S
  overK : g ≫ U.toSpec = Z.W.toSpec
  dense : DenseRange g
  coords : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
    Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t)))
  Ω : Type u
  field : Field Ω
  χ : T.F → Ω
  bad : Bad A Z.C χ
  mark : Mark Z.base χ Z.x

attribute [instance] Above.field

def LiveOver (U : Variety k) (A : Subring T.F) (Z : Chart T) : Prop :=
  Nonempty (Above U A Z)

variable [IsAlgClosed k]

theorem above_of_nonfinite (C : Graphs.Chart T) (g : C.W.S ⟶ U.S)
    (hg : g ≫ U.toSpec = C.W.toSpec) (hd : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      C.ι.symm (C.a.pull (C.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hn : ¬ OverGeneric A (Localized C.C A)) :
    ∃ Z : Chart T, Z.base = C ∧ Tree.Live (LiveOver U A) Z := by
  obtain ⟨Ω,i,χ,x,h,hx⟩ := exists_bad_on C g hg hA hn
  exact ⟨⟨C,x,hx.floor⟩,rfl,C.failed_at x (hx.failure h),⟨⟨g,hg,hd,hA,Ω,i,χ,h,hx⟩⟩⟩

theorem start (C : GenericChart k) : ∃ Z : Chart C.X, Tree.Live (LiveOver C.U C.A) Z := by
  have := C.W.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace C.W.toSpec
  obtain ⟨w,hw,hc⟩ := nonempty_inter_closedPoints
    (show C.D.locus.Nonempty from ⟨C.D.val,subset_closure rfl⟩)
    isClosed_closure.isLocallyClosed
  obtain ⟨q,hq⟩ := C.slope
  let Z : Graphs.Chart C.X := ⟨C.X,C.W,C.a,C.affine,C.K,C.S,C.data,q,hq,C.D,C.image,
    RingEquiv.refl _,fun _ => rfl,w,hc,hw⟩
  obtain ⟨Y,_,hy⟩ := above_of_nonfinite (A := C.A) Z C.f C.overK C.dominant C.coords C.nonfinite
  exact ⟨Y,hy⟩

namespace Above

theorem contains (H : Above U A Z) : (A : Set T.F) ⊆ Z.A := by
  rw [H.coords]
  rintro _ ⟨t,rfl⟩
  right
  intro Q _
  rw [Z.ι.apply_symm_apply,Z.a.pull.symm_apply_apply]
  simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero,ord]
  by_cases h : H.g.appTop t = 0
  · rw [h,map_zero,Scheme.ord_zero]
    exact le_rfl
  exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨Q.val,trivial⟩ h

variable [IsAffine U.S]

theorem generic (H : Above U A Z) : H.g Z.x = genericPoint U.S :=
  H.mark.generic H.bad H.g H.dense H.coords

theorem trivial (H : Above U A Z) : TrivialOn A Z.v := by
  have h := negative_horizontal Z.S Z.data H.g Z.x H.generic (H.mark.failure H.bad)
  change ∀ f ∈ (A : Set T.F), Z.v f = 0
  rw [H.coords]
  rintro _ ⟨t,rfl⟩
  rw [Chart.v,Z.ι.apply_symm_apply]
  exact_mod_cast order_from_base Z.a Z.S h t

variable [CharP k p]

theorem closed (H : Above U A Z) (hp : p.Prime) (hd : InRange p Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) :
    ∀ y ∈ closure ({Z.x} : Set Z.W.S), H.g y = genericPoint U.S → y = Z.x :=
  H.mark.closed H.bad H.g H.dense H.coords hp hd H.overK hu n b hn hb hi

theorem algebraic (H : Above U A Z) (hp : p.Prime) (hd : InRange p Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (v : T.F → ℝ) (hv : Z.AtPoint v)
    (f : T.F) (hf : f ∈ Z.A) : AlgebraicResidue A v f := by
  have : LocallyOfFiniteType (H.g ≫ U.toSpec) := by rw [H.overK]; exact Z.W.locallyFiniteType
  have := locallyOfFiniteType_of_comp H.g U.toSpec
  exact H.mark.algebraic (Z := Z) H.bad H.g H.dense H.coords
    (H.closed hp hd hu hn hb hi) v hv f hf

theorem contracts (H : Above U A Z) (H' : Above U A Y)
    (hp : p.Prime) (hd : InRange p Z.Y) (hu : Regular U)
    (hn : topologicalKrullDim Z.Y.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) {s : T.F} (hs : s ∈ Z.C) (hz : s ≠ 0)
    (he : Y.C = Invert Z.C s) (ha : Z.A ⊆ Y.A) (hm : Z.m ⊆ Y.m) :
    Z.m = Z.A ∩ Y.m :=
  (marked_contraction (Z := Z) (Y := Y) H.g H.dense H.coords (H.closed hp hd hu hn hb hi)
    H.bad H.mark H'.bad H'.mark hs hz he ha hm).2.2

end Above
end BCHM.Graphs.Generic
end
