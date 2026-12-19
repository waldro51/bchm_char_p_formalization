module
public import BCHM.Session3.GMainPencil
public import BCHM.Session3.GraphSingle
import BCHM.Session3.GraphAvoid
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.ZeroNeighbourhood
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! At the last pencil step there is one coefficient-one prime. Shrink
the model and keep the equalities of orders needed on the new chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.CoordinateGraph.MarkedOpen
open Session3 Session3.Zero Comparison Reduction
variable {k : Type u} [Field k] [IsAlgClosed k] {T X W Y V : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {χ : T.F → k} {D : G.MarkedOpen χ} {M : Marks Z} {I : Finset T.F}
    {t : ℚ} {n : ℕ} {f : Fin n → T.F} {p : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X}

structure Saved (D : G.MarkedOpen χ) (M : Marks Z) (I : Finset T.F) (t : ℚ) (f : Fin n → T.F)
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
  centre : d.f (i S.val) = D.z
  clear : ∀ x, d.f (i x) ∉ support G.H
  ordinary : ∀ Q : Prime X, Q ≠ S → Order.coheight (G.b.f (d.f (i Q.val))) = 1
  field : letI := oi
          ∀ u, e u = openField i (d.pull (G.fieldMap u))

attribute [instance] Saved.oi

theorem Saved.restrict {A C : Chart Z.Y}
    (R : Saved D M I t f A.K A.S (Z.ι.trans A.ι)) (h : A.Restricted C) :
    Nonempty (Saved D M I t f C.K C.S (Z.ι.trans C.ι)) := by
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
  · exact (congrArg (fun P : Prime A.Y => R.d.f (R.i P.val)) hS).trans R.centre
  · intro Q hQ
    exact R.ordinary (Open.prime j Q) (fun e => hQ ((Open.prime j).injective (e.trans hS.symm)))
  · intro u
    rw [he,openField_comp]
    exact congrArg (openField j) (R.field u)

set_option maxHeartbeats 3000000 in
theorem MarkedPatch.localized {P : Prime X} (L : MarkedPatch D M I t f E a B P)
    (d : Data p a K B) (hw : IsAffine W.S) (hp : B P = 1) (hn : Ample a.f (-P.divisor))
    (hu : ∀ Q, B Q = 1 → Q = P) (hmiss : ∀ A, PushesTo a P.divisor A → ¬Session3.Glue.Model A)
    (hdesc : ∀ A, QCartier A → NumEq Z.a.f A 0 → Descends Z.a.f A) :
    ∃ Y : Chart Z.Y, Y.Failed ∧ Nonempty (Saved D M I t f Y.K Y.S (Z.ι.trans Y.ι)) ∧
      (F : Set Z.Y.F) ⊆ Y.A ∧
      ∃ s ∈ Complement Z.a Z.D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧
        Y.C = Invert (Complement Z.a Z.D) s := by
  let C := L.C
  have := Open.dominant C.i
  let b := Resolution.compose G.b C.d
  have : IsDominant b.f := ⟨(Resolution.surjective b).denseRange⟩
  have : IsDominant (a.f ≫ C.r) := by rw [← C.comm]; infer_instance
  have := IsDominant.of_comp a.f C.r
  have hnW := Z.data.2.2.2.2.2.2.1.2.1
  have ho (Q : Prime X) := G.not_pole hnW C.d (C.i Q.val) (C.clear _)
  have hg (u : Z.Y.F) (ht : u ∈ F) (Q : Prime X) :=
    G.regular_away C.d (Open.prime C.i Q) (C.clear Q.val) u ht
  obtain ⟨U,r,m,hr,hr0,hm,hU,hord⟩ := C.patch
  have hplt := bare_plt d P hp
  have hordinary (Q : Prime X) (hq : Q ≠ P) := C.ordinary Q (fun e => hq (hu Q e))
  obtain ⟨q,hq⟩ := E.bare b C.normal C.i C.hi hplt.1.2.1.1 hplt.1.2.1.2.1
    P hordinary ho (fun Q => hU Q.val) r hr0 m hm hord (hg r hr P)
  have hb := hq.negative a d.fac hplt d.small d.contraction d.rank hn
  obtain ⟨A,x,π,hπ,hx,ha,hF,⟨R⟩,he⟩ := single_chart_with hnW Z.a Z.D F a hw K P q hq hb hmiss
    C.r b C.normal C.i C.hi C.comm hordinary ho
    (fun {_} K S e => Nonempty (Saved D M I t f K S (Z.ι.trans e)))
    (fun j hj => by
      have hj' : j = openField C.i := by ext u; exact hj u
      subst j
      exact ⟨⟨B,d.dlt,hp,hu,L.orders,C.Z,C.normal,C.d,C.i,C.oi,C.hi,
        L.centre,C.clear,hordinary,fun _ => rfl⟩⟩) hg
  obtain ⟨Y,hy,hres,hA,hcut⟩ :=
    ha.transition_keeps Z.affine Z.data Z.image hdesc x hx π he
  exact ⟨Y,hy,R.restrict hres,hF.trans hA,hcut⟩

theorem Stalled.localized [CharP k p] (hp : p.Prime)
    (hz : ZeroFloorInput k p (topologicalKrullDim Z.W.S))
    (red : Reduction.Input k p (topologicalKrullDim Z.W.S)) (h : D.Stalled p M I t f)
    (E : SlopeEquations Z.a Z.D F)
    (hdesc : ∀ A, QCartier A → NumEq Z.a.f A 0 → Descends Z.a.f A) :
    ∃ Y : Chart Z.Y, Y.Failed ∧ Nonempty (Saved D M I t f Y.K Y.S (Z.ι.trans Y.ι)) ∧
      (F : Set Z.Y.F) ⊆ Y.A ∧
      ∃ s ∈ Complement Z.a Z.D, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧
        Y.C = Invert (Complement Z.a Z.D) s := by
  obtain ⟨X,W,a,K,A,P,⟨L⟩,data,hfail,hP,hanti⟩ := h.initial hp hz E
  obtain ⟨X',W',b,K',A',S,⟨L'⟩,data',ha,hs,hneg',hU,hmiss⟩ :=
    MarkedPatch.to_single hp red _ L data hfail hP hanti le_rfl
  exact L'.localized data' ha hs hneg' hU hmiss hdesc

end BCHM.Graphs.CoordinateGraph.MarkedOpen
end
