module
public import BCHM.Session3.GenericMarkedPencil
public import BCHM.Session3.GenericLive
import BCHM.Session3.GMainRemembered
import BCHM.Session3.GStepsCenter
import BCHM.Session2.Lower
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.OpenDiscrepancy
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Carry the common model and marked orders through the final
restriction. Vanishing of a regular function at the old prime becomes
strict positivity for the new floor order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session3.Zero Comparison Reduction
variable {k : Type u} [Field k] [IsAlgClosed k] {T X W U : Variety k}
    {Z Y : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {M : Marks Z} {I : Finset T.F} {t : ℚ} {m : ℕ} {f : Fin m → T.F} {p b n : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X} {P : Prime X}
    {A : Subring T.F}

structure Saved (Z : Chart T) {F : Finset Z.Y.F} (G : CoordinateGraph Z.a Z.D F) (M : Marks Z) (I : Finset T.F) (t : ℚ) (f : Fin n → T.F)
    (K : Divisor X) (S : Prime X) (e : T.F ≃+* X.F) where
  B : Divisor X
  dlt : Dlt K B
  one : B S = 1
  unique : ∀ P, B P = 1 → P = S
  orders : MarkOrders M I t f e B
  U : Variety k
  normal : IsNormal U.S
  d : Modification U G.Z
  i : X.S ⟶ U.S
  oi : IsOpenImmersion i
  hi : i ≫ U.toSpec = X.toSpec
  centre : G.b.f (d.f (i S.val)) = Z.x
  clear : ∀ x, d.f (i x) ∉ support G.H
  ordinary : ∀ Q : Prime X, Q ≠ S → Order.coheight (G.b.f (d.f (i Q.val))) = 1
  field : letI := oi
          ∀ u, e u = openField i (d.pull (G.fieldMap u))

attribute [instance] Saved.oi

theorem Saved.restrict {A C : Graphs.Chart Z.Y}
    (R : Saved Z G M I t f A.K A.S (Z.ι.trans A.ι)) (h : A.Restricted C) :
    Nonempty (Saved Z G M I t f C.K C.S (Z.ι.trans C.ι)) := by
  obtain ⟨j,hj,hk,hS,hK,hfield⟩ := h
  have := Open.dominant j
  have he : Z.ι.trans C.ι = (Z.ι.trans A.ι).trans (openField j) := by
    ext g
    exact hfield (Z.ι g)
  have hdlt : Dlt C.K (Open.divisor j R.B) := by
    rw [hK]
    exact Open.dlt j hk C.data.2.1.1.2.1.1 A.data.1 C.data.1 R.dlt R.dlt.1.1 le_rfl
  refine ⟨⟨_,hdlt,(congrArg R.B hS).trans R.one,
    fun Q hQ => (Open.prime j).injective ((R.unique _ hQ).trans hS.symm),
    by rw [he];exact R.orders.restrict j,R.U,R.normal,R.d,j ≫ R.i,inferInstance,
    by rw [Category.assoc,R.hi,hk],?_,fun y => R.clear (j y),?_,?_⟩⟩
  · exact (congrArg (fun P : Prime A.Y => G.b.f (R.d.f (R.i P.val))) hS).trans R.centre
  · intro Q hQ
    exact R.ordinary (Open.prime j Q) (fun e => hQ ((Open.prime j).injective (e.trans hS.symm)))
  · intro u
    rw [he,openField_comp]
    exact congrArg (openField j) (R.field u)

private theorem positive_at_image {U V : Variety k} (d : Modification U V)
    (hu : IsNormal U.S) (P : Prime U) {z : V.S} (hz : d.f P.val = z)
    (x : V.S.presheaf.stalk z) (hx : ¬ IsUnit x)
    {g : V.F} (hg : g ≠ 0) (he : germ V z x = g) :
    0 < (ord P (d.pull g) : ℝ) := by
  subst z
  have hmap : germ U P.val (d.f.stalkMap P.val x) = d.pull g :=
    (d.pull_stalk P.val x).trans (congrArg d.pull he)
  have hn : d.f.stalkMap P.val x ≠ 0 := by
    intro h
    exact (map_ne_zero d.pull).mpr hg (by rw [← hmap,h]; simp [germ])
  have hc : Center U (fun f => (ord P f:ℝ)) P.val :=
    center_of_prime_order hu P one_pos (fun u => (one_mul _).symm)
  rw [← hmap]
  exact (hc _ hn).2.mpr (fun h => hx ((isUnit_map_iff (d.f.stalkMap P.val).hom x).mp h))

variable (R : Saved Z G M I t f Y.K Y.S Y.ι)

include R in
theorem Saved.old_orders (P : Prime Y.Y) (g : T.F) :
    ord P (Y.ι g) = ord (Open.prime R.i P)
      ((Resolution.compose G.b R.d).pull (Z.a.pull.symm (Z.ι g))) := by
  have := Open.dominant R.i
  rw [R.field]
  exact ord_dominantFunctionFieldMap_of_isOpenImmersion R.i _ _

include R in
theorem Saved.old_ring : Z.A ⊆ Y.A := by
  intro g hg
  have ht := Y.data.2.2.2.2.2.2.1.2.1
  have hy := Y.data.2.1.1.2.1.1
  right
  intro P _
  obtain ⟨Q,hQ⟩ := (Y.a.primeOver ht P).exists
  simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
  rw [← Y.a.ord_pull ht hy Q P hQ,Y.a.pull.apply_symm_apply,R.old_orders]
  obtain ⟨x,hx⟩ := pullRegularGerm (Resolution.compose G.b R.d)
    Z.data.2.2.2.2.2.2.1.2.1 ⊤ (R.i Q.val) trivial (Z.a.pull.symm (Z.ι g)) (by
      intro J hJ
      rcases hg with h|h
      · simp [h,ord]
      · simpa using h J hJ)
  rw [← hx,ord]
  by_cases hn : x = 0
  · simp [hn]
  exact Scheme.ord_algebraMap_nonneg hn

include R in
theorem Saved.positive (g : T.F) (hg : g ∈ Z.m) (hne : g ≠ 0) : 0 < Y.v g := by
  obtain ⟨_,x,hx,he⟩ := hg
  rw [Chart.v,R.old_orders]
  exact positive_at_image (Resolution.compose G.b R.d) R.normal (Open.prime R.i Y.S)
    R.centre x hx ((map_ne_zero Z.a.pull.symm).mpr ((map_ne_zero Z.ι).mpr hne)) he

theorem Chart.unit (Z : Chart T) {f : T.F} (hf : f ∈ Z.A) (hm : f ∉ Z.m) :
    Z.v f = 0 := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  have hy : IsNormal Z.Y.S := Z.data.2.1.1.2.1.1
  obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Z.a.pull.symm (Z.ι f)) (by
    intro P hP
    rcases hf with e|h
    · simp [e,ord]
    · simpa using h P hP)
  have h : Z.x ∈ Z.W.S.basicOpen r := by
    apply (Z.W.S.mem_basicOpen r Z.x trivial).mpr
    by_contra hn
    exact hm ⟨hf,_,hn,(Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.x)
      (U := ⊤) trivial r).trans hr⟩
  have h' := (specializes_iff_mem_closure.mpr Z.floor).mem_open (Z.W.S.basicOpen r).isOpen h
  have := primeStalkDVR hw Z.D
  have hzero := Scheme.ord_algebraMap_eq_zero_of_isUnit ((Z.W.S.mem_basicOpen r Z.D.val trivial).mp h')
  erw [Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.D.val) (U := ⊤) trivial r,hr] at hzero
  have heq := Z.a.ord_pull hw hy Z.S Z.D Z.image (Z.a.pull.symm (Z.ι f))
  rw [RingEquiv.apply_symm_apply] at heq
  rw [Chart.v,heq,ord,hzero,Int.cast_zero]

theorem Chart.mem_of_positive (Y : Chart T) {g : T.F} (hg : g ∈ Y.A)
    (h : g ≠ 0 → 0 < Y.v g) : g ∈ Y.m := by
  by_cases hz : g = 0
  · exact ⟨hg,0,not_isUnit_zero,by simp [germ,hz]⟩
  exact by_contra fun hh => (h hz).ne' (Y.unit hg hh)

end BCHM.Graphs.Generic
end
