module
public import BCHM.Session3.GenericSingle
public import BCHM.Session3.GenericSuccessor
import BCHM.Session3.GMainShrink
import BCHM.Session3.GraphCut
import BCHM.Session3.SpreadGeometry
import BCHM.Session3.PencilInduction
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The order of the new pole is trivial on the old smooth base.
The target point chosen for the auxiliary chart need not lie over the
generic point. Only the image of its pole is used. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session3.Zero Reduction
variable {k : Type u} [Field k] {X W U Y T : Variety k} {p : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
  {c : Modification Y T} {K B : Divisor Y} {g : W.S ⟶ U.S}

theorem Chart.Restricted.value {Z Z' : Chart X} (h : Z.Restricted Z') (t : X.F) :
    Z'.v t = Z.v t := by
  obtain ⟨i,hi,hk,hP,_,he⟩ := h
  unfold Chart.v
  rw [he,← hP,ord,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

theorem Chart.includes_base (Z : Chart X) (r : Z.W.S ⟶ W.S) [IsDominant r]
    (hr : ∀ t, Z.a.pull.symm (Z.ι (a.pull t)) = dominantFunctionFieldMap r t)
    {A : Subring X.F} (hA : BaseCoordinates a g A) : (A : Set X.F) ⊆ Z.A := by
  unfold BaseCoordinates at hA
  rw [hA]
  rintro _ ⟨t,rfl⟩
  right
  intro Q _
  rw [hr,← W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (r Q.val)),
    dominant_stalk]
  simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero,ord]
  by_cases h : r.stalkMap Q.val
      (W.S.presheaf.germ ⊤ (r Q.val) trivial (g.appTop t)) = 0
  · rw [h,map_zero,Scheme.ord_zero]
    exact le_rfl
  exact Scheme.ord_algebraMap_nonneg h

variable [IsAlgClosed k]

theorem negative_horizontal (P : Prime Y) (h : NegativeFloor c K P 0)
    (r : T.S ⟶ U.S) (y : T.S) (hy : r y = genericPoint U.S)
    (hf : FailsAt c K P.divisor y) : r (c.f P.val) = genericPoint U.S := by
  obtain ⟨x,rfl⟩ := Resolution.surjective c y
  have hx := h.2.1.1.2.1.1
  have hxP : x ∈ P.locus := by
    by_contra hn
    obtain ⟨V,hV,hi⟩ := isoOutsideNegativePrime h.2.2.2.2.2.2.1 hx P h.2.2.2.2.2.2.2.2.1 x hn
    exact hf V hV (flip_on_iso c hx h.1 _ _ V ⟨c.f x,hV⟩ hi)
  have hs := ((specializes_iff_mem_closure.mpr hxP).map c.f.continuous).map r.continuous
  exact ((hs.trans (specializes_of_eq hy)).antisymm (genericPoint_specializes _)).eq

theorem order_from_base (d : Modification T W) (P : Prime T)
    (h : g (d.f P.val) = genericPoint U.S) (t : Γ(U.S,⊤)) :
    ord P (d.pull (W.S.germToFunctionField ⊤ (g.appTop t))) = 0 := by
  have he : d.pull (W.S.germToFunctionField ⊤ (g.appTop t)) =
      T.S.germToFunctionField ⊤ (d.f.appTop (g.appTop t)) := by
    rw [← W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (d.f P.val)),
      ← d.pull_stalk,d.f.germ_stalkMap_apply]
    exact T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val) _
  rw [he]
  by_cases ht : t = 0
  · simp [ht,ord]
  have hm : genericPoint U.S ∈ U.S.basicOpen t := by
    by_contra hh
    apply ht
    apply (basicOpen_eq_bot_iff t).mp
    exact bot_unique fun x hx => (hh ((genericPoint_specializes x).mem_open
      (U.S.basicOpen t).isOpen hx)).elim
  have hmem : P.val ∈ T.S.basicOpen (d.f.appTop (g.appTop t)) := by
    rw [← d.f.preimage_basicOpen_top,← g.preimage_basicOpen_top]
    change g (d.f P.val) ∈ U.S.basicOpen t
    rwa [h]
  exact Scheme.ord_eq_zero_of_mem_basicOpen (U := ⊤) ⟨P.val,trivial⟩ hmem

theorem Reduction.BareOver.trivial_base (Z : BareOver R E g)
    {A : Subring X.F} (hA : BaseCoordinates a g A)
    [IsDominant Z.C.patch.i] (j : Z.C.patch.Z.F ≃+* Z.Y.F)
    (hj : ∀ t, j t = dominantFunctionFieldMap Z.C.patch.i t) :
    ∀ t ∈ A, ord Z.P (((a.pull.symm.trans (Resolution.compose R.b Z.C.patch.d).pull).trans j) t) = 0 := by
  have hh := negative_horizontal Z.P Z.data (Z.C.patch.r ≫ g) Z.C.x Z.C.horizontal Z.fail
  let d := Resolution.compose R.b Z.C.patch.d
  have hh' : g (d.f (Z.C.patch.i Z.P.val)) = genericPoint U.S := by
    change g ((Z.C.patch.i ≫ d.f) Z.P.val) = _
    rw [Z.C.patch.comm]
    exact hh
  intro t ht
  unfold BaseCoordinates at hA
  obtain ⟨s,rfl⟩ := hA.le ht
  change ord Z.P (j (d.pull (a.pull.symm (a.pull _)))) = _
  rw [RingEquiv.symm_apply_apply,hj,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  exact order_from_base d (Open.prime Z.C.patch.i Z.P) hh' s

set_option maxHeartbeats 3000000 in
theorem Reduction.BareOver.successor [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (Z : BareOver R E g) {S : Prime X} {K B : Divisor X}
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B) (he : a.f S.val = D.val)
    (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    {A : Subring X.F} (hA : BaseCoordinates a g A) :
    ∃ Y : Chart X, (F : Set X.F) ⊆ Y.A ∧ (A : Set X.F) ⊆ Y.A ∧ TrivialOn A Y.v ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert (Complement a D) s := by
  let L := Z.C.patch
  let d := Resolution.compose R.b L.d
  have hdim := L.dimension.trans (Session4.dimensionOfModification a).symm
  have hd' : InRange p Z.Y := ⟨hd.1,hdim.trans_lt hd.2⟩
  have data := negative_data hp hd' Z.data
  rw [add_zero] at data
  obtain ⟨q,hq⟩ := Z.slope
  have hpr : Comparison.QPrincipal (Z.K+Z.P.divisor-(q:ℝ) • Z.P.divisor) := by
    obtain ⟨_,m,hm,t,ht⟩ := hq
    rw [add_zero] at ht
    exact ⟨m,t,hm,ht⟩
  have hmiss := missing data (fun h => Z.fail ⊤ trivial (flip_on_top _ Z.data.1 _ _ h))
    Z.P hq.1 hpr
  have : IsDominant L.i := Open.dominant L.i
  have : IsDominant d.f := ⟨(Resolution.surjective d).denseRange⟩
  have : IsDominant (Z.c.f ≫ L.r) := by rw [← L.comm]; infer_instance
  have : IsDominant L.r := IsDominant.of_comp Z.c.f L.r
  have hn := ha.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime Z.Y) := R.not_pole hn L.d (L.i Q.val) (L.clear _)
  have hg (t : X.F) (ht : t ∈ F) (Q : Prime Z.Y) :=
    R.regular_away L.d (Open.prime L.i Q) (L.clear Q.val) t ht
  obtain ⟨V,x,r,hr,hx,hord,hF,htr,hmap⟩ := single_chart_with hn a D F Z.c Z.affine Z.K
    Z.P q hq Z.data hmiss L.r d L.normal L.i L.hi L.comm
    (fun Q h => L.ordinary Q (fun hQ => h (Z.unique Q hQ))) ho
    (fun {_} _ Q j => ∀ t ∈ A, ord Q (j t) = 0) (Z.trivial_base hA) hg
  obtain ⟨Y,_,hy,hle,s,hs,hs0,_,hi,hc⟩ := hord.transition_keeps hw ha he hdesc x hx r hmap
  refine ⟨Y,hF.trans hle,(V.includes_base r hmap hA).trans hle,fun t ht => ?_,s,hs,hs0,hi,hc⟩
  rw [hy.value]
  change (ord V.S (V.ι t) : ℝ) = 0
  rw [htr t ht,Int.cast_zero]

end BCHM.Graphs
end
