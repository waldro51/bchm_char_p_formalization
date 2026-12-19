module
public import BCHM.Session3.GenericDecrease
public import BCHM.Session3.GenericOrders
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.NegativeOpen
import BCHM.Session3.ExtraBase
import BCHM.Session3.GraphPrepare
import BCHM.Session3.CoordinateGraph
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionLocus

/-! The unmarked reduction on a generic fibre. Apply the graph
construction twice. The first application removes the background,
and the second tests any proposed finite list of generators over the
function field of the smooth base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session4 Reduction Discard
variable {k : Type u} [Field k] {X W U : Variety k} {n b p : ℕ}

/-- Inputs at a fixed total dimension. None asserts the prime-floor
flip or the existence of a generic chart. -/
structure ReductionData (k : Type u) [Field k] (p n : ℕ) : Prop where
  wall : GraphWallInput k p n
  zero : ZeroFloorInput k p n
  pencil : Input k p n
  stop : ∀ {V T : Variety k} (f : V.S ⟶ T.S) (z : T.S), FibreTermination f z p n
  restore : ∀ {T : Variety k} (Z : Graphs.Chart T),
    Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1

variable [IsAlgClosed k] [CharP k p]

theorem ReductionData.prepare (H : ReductionData k p n) (hp : p.Prime)
    (hd : InRange p X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty)
    (F : Finset X.F) (hF : (F : Set X.F) ⊆ Complement a D) :
    (∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P) ∧
    ∃ (G : Finset X.F) (R : CoordinateGraph a D G) (E : SlopeEquations a D G),
      F ⊆ G ∧ Nonempty (BareOver R E f) := by
  obtain ⟨z,hz,hfail⟩ := he
  have d := negative_data hp hd h
  have desc := H.pencil.descend hn d S (by simp [Prime.divisor,h.2.2.2.1]) h.2.2.2.2.2.2.2.2.1
  obtain ⟨G,hG,hc,⟨E⟩⟩ := slope_equations hp hw h hD desc F hF
  obtain ⟨R⟩ := coordinate_graph hw a d.contraction D G hc
  have hpatch := R.first_over hp H.wall H.zero hd hw E h hD f hf hs hb hi hn z hz hfail
    (H.stop R.b.f z)
  have hdim := (dimensionOfModification a).symm.trans hn
  exact ⟨desc,G,R,E,hG,reduce_over hp (hdim.symm ▸ H.pencil) hpatch⟩

theorem ReductionData.successors (H : ReductionData k p n) (hp : p.Prime)
    (hd : InRange p X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K : Divisor X) (h : NegativeFloor a K S 0)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K S.divisor f).Nonempty)
    (A : Subring X.F) (hA : BaseCoordinates a f A) : Successors A (Complement a D) := by
  intro F hF
  have fail : (GenericFailures a K (S.divisor+0) f).Nonempty := by simpa using he
  obtain ⟨desc,G,R,E,hG,⟨Y⟩⟩ := H.prepare hp hd a hw S K 0 h D hD f hf hs hn hb hi fail F hF
  obtain ⟨Q,hQ,ht⟩ := Y.successor hp hd hw h hD desc hA
  exact ⟨Q,fun _ ht => hQ (hG ht),ht⟩

theorem ReductionData.nonfinite (H : ReductionData k p n) (hp : p.Prime)
    (hd : InRange p X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K : Divisor X) (h : NegativeFloor a K S 0)
    (D : Prime W) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K S.divisor f).Nonempty)
    (A : Subring X.F) (hA : BaseCoordinates a f A) :
    ¬ OverGeneric A (Localized (Complement a D) A) :=
  not_finite_of_successors a h.2.2.2.2.2.2.1.2.1 hw D A H.restore
    (H.successors hp hd a hw S K h D hD f hf hs hn hb hi he A hA)

theorem ReductionData.affine (H : ReductionData k p n) (hp : p.Prime)
    (hd : InRange p X) (a : Modification X W) (hw : IsAffine W.S)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hu : IsAffine U.S)
    (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty) :
    ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b := by
  let D : Prime W := ⟨a.f S.val,h.2.2.2.2.2.1 S⟩
  obtain ⟨_,G,R,E,_,⟨Y⟩⟩ := H.prepare hp hd a hw S K B h D rfl f hf hs hn hb hi he ∅
    (by simp)
  let P : Prime Y.T := ⟨Y.c.f Y.P.val,Y.data.2.2.2.2.2.1 Y.P⟩
  let g := Y.C.patch.r ≫ f
  have hg : g ≫ U.toSpec = Y.T.toSpec := by unfold g; rw [Category.assoc,hf,Y.C.overK]
  have dim := Y.C.patch.dimension.trans ((dimensionOfModification a).symm.trans hn)
  have hd' : InRange p Y.Y := ⟨hd.1,(dim.trans hn.symm).trans_lt hd.2⟩
  have fail : (GenericFailures Y.c Y.K Y.P.divisor g).Nonempty := ⟨Y.C.x,Y.C.horizontal,Y.fail⟩
  have steps := H.successors hp hd' Y.c Y.affine Y.P Y.K Y.data P rfl g hg hs dim hb hi fail
  obtain ⟨Z,hZ,hU⟩ := bare_over Y.c Y.affine g hu hs hg Y.K Y.P Y.data Y.slope P rfl fail
    H.restore steps
  exact ⟨Z,by rw [hZ];exact dim,by rw [hU];exact hb⟩

theorem ReductionData.generic (H : ReductionData k p n) (hp : p.Prime)
    (hd : InRange p X) (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty) :
    ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b := by
  obtain ⟨w,hw,hfail⟩ := he
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f w))
  obtain ⟨O,hO,ho,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show w ∈ f ⁻¹ᵁ V from hv)
  let t : O.toScheme := ⟨w,ho⟩
  obtain ⟨hp',c,L,G,P,hc,ht⟩ := Open.restrict_failure a K S B h O t hfail
  let T := Open.openPart U V ⟨f w,hv⟩
  let W' := Open.openPart W O ⟨w,ho⟩
  have hsub : Set.range (O.ι ≫ f) ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hle x.property
  let g : W'.S ⟶ T.S := IsOpenImmersion.lift V.ι (O.ι ≫ f) hsub
  have hcomm : g ≫ V.ι = O.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ T.toSpec = W'.toSpec := by
    change g ≫ V.ι ≫ U.toSpec = O.ι ≫ W.toSpec
    rw [← Category.assoc,hcomm,Category.assoc,hf]
  have hr : Regular T := by
    intro x
    have := hs (V.ι x)
    exact IsRegularLocalRing.of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  letI : Nonempty V := ⟨⟨f w,hv⟩⟩
  letI : IsIntegral T.S := T.integral
  have hgt : g t = genericPoint T.S := by
    let j : T.S ⟶ U.S := V.ι
    have hj : g ≫ j = O.ι ≫ f := hcomm
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hj,genericPoint_eq_of_isOpenImmersion j]
    exact hw
  exact H.affine hp ⟨hd.1,(ExtraBase.dimension X _ hp').trans_lt hd.2⟩ c hO P L G hc g hg
    hr hV ((ExtraBase.dimension X _ hp').trans hn)
    ((ExtraBase.dimension U V ⟨f w,hv⟩).trans hb) hi ⟨t,hgt,ht⟩

end BCHM.Graphs.Generic
end
