module
import BCHM.Session4.FibreDimensions
public import BCHM.Session3.PencilInduction
public import BCHM.Session3.GMainPrograms
public import BCHM.Session3.GraphClean
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.ZeroCase
import BCHM.Session4.ExDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The second graph program stops at a small contraction. Restrict
near a failed point and retain the prescribed section orders while
reducing the number of coefficient-one primes by a pencil step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.CoordinateGraph.MarkedOpen
open Session3 Session3.Zero Comparison Reduction
variable {k : Type u} [Field k] {T X W Y V : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {χ : T.F → k} {D : G.MarkedOpen χ} {M : Marks Z} {I : Finset T.F}
    {t : ℚ} {n : ℕ} {f : Fin n → T.F} {p : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X}

structure MarkedPatch (D : G.MarkedOpen χ) (M : Marks Z) (I : Finset T.F)
    (t : ℚ) (f : Fin n → T.F) (E : SlopeEquations Z.a Z.D F)
    (a : Modification X W) (B : Divisor X) (P : Prime X) where
  C : Patch G E a B
  centre : C.d.f (C.i P.val) = D.z
  orders : MarkOrders M I t f ((G.fieldMap.trans C.d.pull).trans (openField C.i)) B

namespace MarkedPatch
variable {P : Prime X}

theorem restrict (L : MarkedPatch D M I t f E a B P) (J : Window a K B)
    (Q : Prime J.Y) (hq : Open.prime J.i Q = P) :
    Nonempty (MarkedPatch D M I t f E J.b (Open.divisor J.i B) Q) := by
  let C := L.C
  obtain ⟨A,s,m,hs,hs0,hm,ha,ho⟩ := C.patch
  let C' : Patch G E J.b (Open.divisor J.i B) :=
    ⟨C.Z,C.normal,C.d,J.i ≫ C.i,inferInstance,by rw [Category.assoc,C.hi,J.hi],
      J.j ≫ C.r,by rw [Category.assoc,C.comm,← Category.assoc,J.comm,Category.assoc],
      fun Q h => C.ordinary (Open.prime J.i Q) h,fun y => C.clear (J.i y),
      A,s,m,hs,hs0,hm,fun y => ha (J.i y),ho⟩
  refine ⟨⟨C',?_,?_⟩⟩
  · exact (congrArg (fun P : Prime X => C.d.f (C.i P.val)) hq).trans L.centre
  · change MarkOrders _ _ _ _ ((G.fieldMap.trans C.d.pull).trans (openField (J.i ≫ C.i))) _
    rw [openField_comp]
    exact L.orders.restrict J.i

theorem lift (L : MarkedPatch D M I t f E a B P) (g : Modification Y X)
    (b : Modification Y V) (s : V.S ⟶ W.S) (hb : b.f ≫ s = g.f ≫ a.f)
    (hy : IsNormal Y.S) {A : Divisor Y} (Q : Prime Y) (hq : g.f Q.val ∈ P.locus)
    (ho : ∀ R : Prime Y, A R ≠ 1 → ∃ H : Prime X, B H ≠ 1 ∧ g.f R.val = H.val)
    (hm : MarkOrders M I t f
      (((G.fieldMap.trans L.C.d.pull).trans (openField L.C.i)).trans g.pull) A) :
    Nonempty (MarkedPatch D M I t f E b A Q) := by
  let C := L.C
  obtain ⟨U,d,j,hu,hj,he⟩ := Open.extend C.i C.hi g hy
  have hbase : j ≫ U.toSpec = Y.toSpec := by
    rw [← d.projective.2,← Category.assoc,he,Category.assoc,C.hi,g.projective.2]
  have ee (y : Y.S) : d.f (j y) = C.i (g.f y) :=
    congrArg (fun q : Y.S ⟶ C.Z.S => q y) he
  have eh (y : Y.S) :
      (Resolution.compose G.b (Resolution.compose C.d d)).f (j y) =
        (Resolution.compose G.b C.d).f (C.i (g.f y)) :=
    congrArg (Resolution.compose G.b C.d).f (ee y)
  have comm : j ≫ (Resolution.compose G.b (Resolution.compose C.d d)).f = b.f ≫ s ≫ C.r := by
    change j ≫ (d.f ≫ C.d.f) ≫ G.b.f = _
    rw [Category.assoc d.f,← Category.assoc,he,Category.assoc]
    change g.f ≫ C.i ≫ (Resolution.compose G.b C.d).f = _
    rw [C.comm,← Category.assoc,← hb,Category.assoc]
  obtain ⟨V',r,m,hr,hr0,hpos,hv,hord⟩ := C.patch
  have ordinary (R : Prime Y) (h : A R ≠ 1) :
      Order.coheight ((Resolution.compose G.b (Resolution.compose C.d d)).f (j R.val)) = 1 := by
    obtain ⟨H,hh,hg⟩ := ho R h
    rw [eh,hg]
    exact C.ordinary H hh
  have clear (y : Y.S) : (Resolution.compose C.d d).f (j y) ∉ support G.H := by
    change C.d.f (d.f (j y)) ∉ _
    rw [ee]
    exact C.clear _
  let C' : Patch G E b A := ⟨U,hu,Resolution.compose C.d d,j,hj,hbase,s ≫ C.r,comm,ordinary,
    clear,V',r,m,hr,hr0,hpos,fun y => (eh y).symm ▸ hv (g.f y),hord⟩
  refine ⟨⟨C',?_,?_⟩⟩
  · change C.d.f (d.f (j Q.val)) = _
    rw [ee]
    have hc : C.d.f (C.i P.val) ⤳ C.d.f (C.i (g.f Q.val)) :=
      ((specializes_iff_mem_closure.mpr hq).map C.i.continuous).map C.d.f.continuous
    have hz : C.d.f (C.i P.val) = D.z := L.centre
    rw [hz] at hc
    have h := specializes_iff_mem_closure.mp hc
    rw [D.closed.closure_eq] at h
    exact h
  · have := Open.dominant C.i
    have := Open.dominant j
    have e : (G.fieldMap.trans C'.d.pull).trans (openField C'.i) =
        ((G.fieldMap.trans C.d.pull).trans (openField C.i)).trans g.pull := by
      ext x
      exact (Open.pull_square g d C.i j he (C.d.pull (G.fieldMap x))).symm
    rw [e]
    exact hm

variable [IsAlgClosed k]

theorem decrease (input : Input k p (topologicalKrullDim Z.W.S)) {L : TwoFloors X W} (h : Prepared p L B)
    (C : Crossing L) (R : MarkedPatch D M I t f E L.f B L.S) :
    ∃ (U V : Variety k) (b : Modification U V) (N A : Divisor U) (Q : Prime U),
      Nonempty (MarkedPatch D M I t f E b A Q) ∧ Data p b N A ∧ ¬ FlipExists b N A ∧
      A Q = 1 ∧ (∀ P : Prime U, A P = 1 → Ample b.f (-P.divisor)) ∧
      (floors A).card < (floors B).card := by
  obtain ⟨A,hv,_⟩ := negative_test L.f L.dlt.1.2.1.1 L.factorial h.data.rank
  have h3 := dim_three L.f L.dlt.1.2.1.1 L.contr.2.1 L.small A hv
  obtain ⟨J⟩ := weights C h.sign
  obtain ⟨g,hg,hfail⟩ := input.pencil R.C.dimension h.data.range h3 h.data.rank h.sign C h.noFlip J
  obtain ⟨H⟩ := full h g hg
  obtain ⟨V,hV⟩ := H.window h hg hfail
  obtain ⟨hd,⟨Q,hQ⟩,hanti⟩ := H.source_keeps h hg V hV
    (input.snc g hg (h.one.trans_ne one_ne_zero) (h.two.trans_ne one_ne_zero) H.support)
  have hc : g.r.f g.E.val ∈ L.S.locus ∩ L.A.locus := by
    rw [g.exceptional,C.cut]
    exact subset_closure rfl
  have hdisc : LogDiscrepancy g.r L.K B g.E 0 :=
    ⟨H.K,H.canonical,H.push,by
      rw [sub_zero,← H.one,add_comm (H.G g.E)]
      exact H.pull g.E⟩
  have ord := R.orders.lift g.r g.E g.gx.1 h.data.dlt hdisc
    (by rw [g.exceptional,C.codim]) L.S L.A h.one h.two L.distinct hc.1 hc.2 H.one H.strict
  obtain ⟨R'⟩ := R.lift g.r g.f g.s.f g.comm g.gx.1 g.E hc.1
    (fun P hp => by
      obtain ⟨R,hR,he⟩ := H.strict P (fun e => hp (e.symm ▸ H.one))
      exact ⟨R,fun e => hp (he.trans e),hR⟩) ord
  exact ⟨V.Y,V.T,V.b,_,_,Q,R'.restrict V Q hQ,hd,V.noFlip hg.1,
    (congrArg H.G hQ).trans H.one,hanti,H.decreases h hg V hV⟩

variable [CharP k p]

theorem to_single (hp : p.Prime)
    (input : Input k p (topologicalKrullDim Z.W.S)) (m : ℕ)
    (R : MarkedPatch D M I t f E a B P) (d : Data p a K B) (hf : ¬FlipExists a K B)
    (hp' : B P = 1) (hn : ∀ Q : Prime X, B Q = 1 → Ample a.f (-Q.divisor))
    (hsize : (floors B).card ≤ m) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (S : Prime Y),
      Nonempty (MarkedPatch D M I t f E b A S) ∧ Data p b N A ∧ IsAffine V.S ∧
      A S = 1 ∧ Ample b.f (-S.divisor) ∧ (∀ Q, A Q = 1 → Q = S) ∧
      ∀ L, PushesTo b S.divisor L → ¬Session3.Glue.Model L := by
  induction m using Nat.strong_induction_on generalizing X W with
  | ind m ih =>
    have hd := input.descend R.C.dimension d P hp' (hn _ hp')
    by_cases hu : ∀ Q, B Q = 1 → Q = P
    · have hy := d.dlt.1.2.1.1
      obtain ⟨x,hx⟩ := failure_point a K B hy d.fac d.dlt.1.2.1.2.1 d.rat d.contraction.2.1 hf
      obtain ⟨Z',_,hneg,hzero⟩ := negative_test a hy d.fac d.rank
      obtain ⟨q,hq,hc,ht⟩ := slope a hy d.fac Z' hzero P (hneg _ (hn _ hp')) _
        (Session5.ratAdd (Session5.ratOfCanonical d.dlt.1.2.1.2.1) d.rat) (hneg _ d.neg)
      obtain ⟨U,hU,hpr⟩ := principal_open x (hd _ hc ht)
      obtain ⟨J,_,hj⟩ := window d.contraction x hx U hU
      obtain ⟨S,hS⟩ := J.survives d P (hn _ hp')
      refine ⟨J.Y,J.T,J.b,_,_,S,R.restrict J S hS,J.restrict d,J.affine,
        (congrArg B hS).trans hp',J.anti S (by rw [hS];exact hn _ hp'),
        fun Q h => (Open.prime J.i).injective ((hu _ h).trans hS.symm),?_⟩
      apply Reduction.missing (J.restrict d) (J.noFlip d.fac) S hq
      rw [← prime_eq J.i S,hS]
      have he := hpr J.Y J.i (by rw [J.image]; exact Set.preimage_mono hj)
      convert he using 1
      ext; rfl
    push Not at hu
    obtain ⟨Q,hQ,hne⟩ := hu
    obtain ⟨x,hx,_⟩ := d.closed hf
    obtain ⟨V,_,_,L,hL,hS,_,hl⟩ := prepare d P Q hp' hQ (Ne.symm hne) hn hd x hx ⊤ trivial
    obtain ⟨R'⟩ := R.restrict V L.S hS
    have R₁ : MarkedPatch D M I t f E L.f (Open.divisor V.i B) L.S := hL.symm ▸ R'
    obtain ⟨J,A,hA,hP,h',⟨C⟩⟩ := hl.cut_keeps hp (input.descend R₁.C.dimension hl.data L.S hl.one L.negative)
    obtain ⟨R''⟩ := R₁.restrict J A.S hP
    have R₂ : MarkedPatch D M I t f E A.f (Open.divisor J.i (Open.divisor V.i B)) A.S :=
      hA.symm ▸ R''
    obtain ⟨U,T',b,N,G,S,⟨R₃⟩,hd',hf',hs,hanti,hlt⟩ := decrease input h' C R₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' R₃ hd' hf' hs hanti le_rfl

end MarkedPatch

variable [IsAlgClosed k] [CharP k p]

theorem clear (D : G.MarkedOpen χ) (x : G.Z.S) (hx : x ∈ D.V) : x ∉ support G.H := by
  intro h
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp h
  exact (Finsupp.mem_support_iff.mp hP)
    (D.noPole _ ((specializes_iff_mem_closure.mpr hxP).mem_open D.V.isOpen hx))

set_option maxHeartbeats 3000000 in
theorem Stalled.initial (hp : p.Prime) (hz : ZeroFloorInput k p (topologicalKrullDim Z.W.S))
    (h : D.Stalled p M I t f) (E : SlopeEquations Z.a Z.D F) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (P : Prime Y),
      Nonempty (MarkedPatch D M I t f E b A P) ∧ Data p b N A ∧ ¬ FlipExists b N A ∧
      A P = 1 ∧ ∀ Q, A Q = 1 → Ample b.f (-Q.divisor) := by
  obtain ⟨V,u,hu,s,b,w,_,_,hk,hr,he,hd,hrat,ho,hm,S,hS,hs,hneg⟩ := h
  have data : Data p w.f s.K s.B :=
    ⟨hd,s.fac,w.small,w.contraction,w.rank,s.pair,hrat,w.negative⟩
  have hd' : topologicalKrullDim s.X.S = topologicalKrullDim Z.W.S := by
    have := Session4.finiteTypeStructure G.Z
    refine (Session4.dimensionOfModification b).trans ?_
    refine u.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans ?_
    exact (topologicalKrullDim_eq_of_isOpen k G.Z.S G.Z.toSpec (Set.range u)
      u.isOpenEmbedding.isOpen_range (Set.range_nonempty _)).symm.trans
        (Session4.dimensionOfModification G.b)
  obtain ⟨x,O,hx,hxO,hclean⟩ := w.clean hp (hz.atDim hd') hd hrat
  let r := w.q ≫ u ≫ G.b.f
  obtain ⟨A,g,m,ha,hg,hg0,hm0,hord⟩ := E.local_eq (r x)
  obtain ⟨J,_,hj⟩ := window w.contraction x hx (O ⊓ r ⁻¹ᵁ A) ⟨hxO,ha⟩
  have hmem (y : J.Y.S) : w.f.f (J.i y) ∈ O ⊓ r ⁻¹ᵁ A :=
    hj (show J.i y ∈ w.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  obtain ⟨P,hP⟩ := J.survives data S (w.anti S hneg)
  obtain ⟨U,d,i,hU,hi,hd'⟩ := Open.extend u hk b s.pair.1.2.1.1
  have hik : i ≫ U.toSpec = s.X.toSpec := by
    rw [← d.projective.2,← Category.assoc,hd',Category.assoc,hk,b.projective.2]
  have hq : b.f = w.f.f ≫ w.q := he.trans w.overBase.symm
  have hee (y : J.Y.S) : d.f ((J.i ≫ i) y) = u (b.f (J.i y)) :=
    congrArg (fun q : s.X.S ⟶ G.Z.S => q (J.i y)) hd'
  have hmap : (J.i ≫ i) ≫ (Resolution.compose G.b d).f = J.b.f ≫ J.j ≫ r := by
    change (J.i ≫ i) ≫ d.f ≫ G.b.f = J.b.f ≫ J.j ≫ w.q ≫ u ≫ G.b.f
    rw [Category.assoc,← Category.assoc i,hd',hq]
    simp only [Category.assoc]
    rw [← Category.assoc,J.comm,Category.assoc]
  have ordinary (Q : Prime J.Y) (hQ : Open.divisor J.i s.B Q ≠ 1) :
      Order.coheight ((Resolution.compose G.b d).f ((J.i ≫ i) Q.val)) = 1 := by
    change Order.coheight (G.b.f (d.f ((J.i ≫ i) Q.val))) = 1
    rw [hee]
    exact by_contra fun e => hQ ((ho (Open.prime J.i Q)).mpr e)
  have clear' (y : J.Y.S) : d.f ((J.i ≫ i) y) ∉ support G.H :=
    D.clear _ (hr ⟨_,(hee y).symm⟩)
  have inA (y : J.Y.S) : (Resolution.compose G.b d).f ((J.i ≫ i) y) ∈ A := by
    change G.b.f (d.f ((J.i ≫ i) y)) ∈ A
    rw [hee,hq]
    exact (hmem y).2
  let C : Patch G E J.b (Open.divisor J.i s.B) :=
    ⟨U,hU,d,J.i ≫ i,inferInstance,by rw [Category.assoc,hik,J.hi],J.j ≫ r,
      hmap,ordinary,clear',A,g,m,hg,hg0,hm0,inA,hord⟩
  refine ⟨J.Y,J.T,J.b,_,_,P,⟨⟨C,?_,?_⟩⟩,J.restrict data,J.noFlip s.fac,
    (congrArg s.B hP).trans hS,?_⟩
  · exact (hee P.val).trans ((congrArg (fun P : Prime s.X => u (b.f P.val)) hP).trans hs)
  · have := Open.dominant i
    have := Open.dominant u
    have hfield : (G.fieldMap.trans d.pull).trans (openField i) =
        (G.fieldMap.trans (openField u)).trans b.pull := by
      ext t
      exact (Open.pull_square b d u i hd' (G.fieldMap t)).symm
    change MarkOrders _ _ _ _ ((G.fieldMap.trans d.pull).trans (openField (J.i ≫ i))) _
    rw [openField_comp]
    change MarkOrders _ _ _ _
      (((G.fieldMap.trans d.pull).trans (openField i)).trans (openField J.i)) _
    rw [hfield]
    exact hm.restrict J.i
  · intro Q hQ
    apply J.anti Q
    apply w.anti
    apply lt_of_le_of_ne (w.nonpos _ hQ)
    intro hz
    exact Set.disjoint_left.mp (hclean _ hQ hz) (hmem Q.val).1
      ⟨_,subset_closure (Set.mem_singleton _),rfl⟩

end BCHM.Graphs.CoordinateGraph.MarkedOpen
end
