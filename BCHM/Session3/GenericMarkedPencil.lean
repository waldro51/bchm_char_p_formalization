module
public import BCHM.Session3.GenericTorus
public import BCHM.Session3.GenericTypes
public import BCHM.Session3.GMainPrograms
public import BCHM.Session3.GMainPencilOrders
import BCHM.Session3.PencilCount
import BCHM.Session3.PencilDlt
import BCHM.Session3.ZeroCase
import BCHM.Session3.OpenDiscrepancy

/-! Reduction of a marked failure over the generic point. Each blowup
retains the orders of the marked sections. Its new pole lies over a
specialization of the old marked point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3 Session3.Zero Comparison Reduction
variable {k : Type u} [Field k] {T X W Y V U : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {M : Marks Z} {I : Finset T.F} {t : ℚ} {n : ℕ} {f : Fin n → T.F} {p : ℕ}
    {E : SlopeEquations Z.a Z.D F} {a : Modification X W} {K B : Divisor X}
    {r : Z.W.S ⟶ U.S}

structure MarkedPatch (Z : Chart T) {F : Finset Z.Y.F} (G : CoordinateGraph Z.a Z.D F) (M : Marks Z) (I : Finset T.F)
    (t : ℚ) (f : Fin n → T.F) (E : SlopeEquations Z.a Z.D F)
    (a : Modification X W) (B : Divisor X) (P : Prime X) where
  C : Patch G E a B
  centre : Z.x ⤳ G.b.f (C.d.f (C.i P.val))
  orders : MarkOrders M I t f ((G.fieldMap.trans C.d.pull).trans (openField C.i)) B

namespace MarkedPatch
variable {P : Prime X}

def Horizontal (L : MarkedPatch Z G M I t f E a B P) (r : Z.W.S ⟶ U.S) (K : Divisor X) : Prop :=
  ∃ x : W.S, FailsAt a K B x ∧ r (L.C.r x) = genericPoint U.S

theorem restrict (L : MarkedPatch Z G M I t f E a B P) (J : Window a K B)
    (Q : Prime J.Y) (hq : Open.prime J.i Q = P) :
    ∃ A : MarkedPatch Z G M I t f E J.b (Open.divisor J.i B) Q, A.C.r = J.j ≫ L.C.r := by
  let C := L.C
  obtain ⟨A,s,m,hs,hs0,hm,ha,ho⟩ := C.patch
  let C' : Patch G E J.b (Open.divisor J.i B) :=
    ⟨C.Z,C.normal,C.d,J.i ≫ C.i,inferInstance,by rw [Category.assoc,C.hi,J.hi],
      J.j ≫ C.r,by rw [Category.assoc,C.comm,← Category.assoc,J.comm,Category.assoc],
      fun Q h => C.ordinary (Open.prime J.i Q) h,fun y => C.clear (J.i y),
      A,s,m,hs,hs0,hm,fun y => ha (J.i y),ho⟩
  refine ⟨⟨C',?_,?_⟩,rfl⟩
  · exact L.centre.trans (specializes_of_eq (congrArg (fun R : Prime X => G.b.f (C.d.f (C.i R.val))) hq.symm))
  · change MarkOrders _ _ _ _ ((G.fieldMap.trans C.d.pull).trans (openField (J.i ≫ C.i))) _
    rw [openField_comp]
    exact L.orders.restrict J.i

theorem lift (L : MarkedPatch Z G M I t f E a B P) (g : Modification Y X)
    (b : Modification Y V) (s : V.S ⟶ W.S) (hb : b.f ≫ s = g.f ≫ a.f)
    (hy : IsNormal Y.S) {A : Divisor Y} (Q : Prime Y) (hq : g.f Q.val ∈ P.locus)
    (ho : ∀ R : Prime Y, A R ≠ 1 → ∃ H : Prime X, B H ≠ 1 ∧ g.f R.val = H.val)
    (hm : MarkOrders M I t f
      (((G.fieldMap.trans L.C.d.pull).trans (openField L.C.i)).trans g.pull) A) :
    ∃ H : MarkedPatch Z G M I t f E b A Q, H.C.r = s ≫ L.C.r := by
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
  refine ⟨⟨C',?_,?_⟩,rfl⟩
  · change Z.x ⤳ G.b.f (C.d.f (d.f (j Q.val)))
    rw [ee]
    exact L.centre.trans ((((specializes_iff_mem_closure.mpr hq).map C.i.continuous).map
      C.d.f.continuous).map G.b.f.continuous)
  · have := Open.dominant C.i
    have := Open.dominant j
    have e : (G.fieldMap.trans C'.d.pull).trans (openField C'.i) =
        ((G.fieldMap.trans C.d.pull).trans (openField C.i)).trans g.pull := by
      ext x
      exact (Open.pull_square g d C.i j he (C.d.pull (G.fieldMap x))).symm
    rw [e]
    exact hm

theorem restrict_horizontal (L : MarkedPatch Z G M I t f E a B P) (J : Window a K B)
    (Q : Prime J.Y) (hq : Open.prime J.i Q = P) (hf : QFactorial X)
    (h : r (L.C.r (J.j J.x)) = genericPoint U.S) :
    ∃ A : MarkedPatch Z G M I t f E J.b (Open.divisor J.i B) Q,
      A.Horizontal r (Open.divisor J.i K) := by
  obtain ⟨A,hA⟩ := L.restrict J Q hq
  refine ⟨A,J.x,J.fails_at hf,?_⟩
  rw [hA]
  exact h

variable [IsAlgClosed k]

theorem decrease (input : Input k p (topologicalKrullDim Z.W.S)) {L : TwoFloors X W} (h : Prepared p L B)
    (C : Crossing L) (R : MarkedPatch Z G M I t f E L.f B L.S)
    (hr : R.Horizontal r L.K) :
    ∃ (U V : Variety k) (b : Modification U V) (N A : Divisor U) (Q : Prime U),
      (∃ R : MarkedPatch Z G M I t f E b A Q, R.Horizontal r N) ∧ Data p b N A ∧ IsAffine V.S ∧
      A Q = 1 ∧ (∀ P : Prime U, A P = 1 → Ample b.f (-P.divisor)) ∧
      (floors A).card < (floors B).card := by
  obtain ⟨A,hv,_⟩ := negative_test L.f L.dlt.1.2.1.1 L.factorial h.data.rank
  have h3 := dim_three L.f L.dlt.1.2.1.1 L.contr.2.1 L.small A hv
  obtain ⟨J⟩ := weights C h.sign
  obtain ⟨g,hg,hfail⟩ := input.pencil R.C.dimension h.data.range h3 h.data.rank h.sign C h.noFlip J
  obtain ⟨H⟩ := full h g hg
  obtain ⟨x,hx,hg₀⟩ := hr
  obtain ⟨V,hV,hh⟩ := H.window_over input h hg hfail (R.C.r ≫ r) R.C.dimension x hx hg₀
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
  obtain ⟨R',he⟩ := R.lift g.r g.f g.s.f g.comm g.gx.1 g.E hc.1
    (fun P hp => by
      obtain ⟨R,hR,he⟩ := H.strict P (fun e => hp (e.symm ▸ H.one))
      exact ⟨R,fun e => hp (he.trans e),hR⟩) ord
  refine ⟨V.Y,V.T,V.b,_,_,Q,R'.restrict_horizontal V Q hQ hg.1 ?_,hd,V.affine,
    (congrArg H.G hQ).trans H.one,hanti,H.decreases h hg V hV⟩


  rw [he]
  exact hh

variable [CharP k p]

set_option maxHeartbeats 1500000 in
theorem to_single (hp : p.Prime)
    (input : Input k p (topologicalKrullDim Z.W.S)) (m : ℕ)
    (R : MarkedPatch Z G M I t f E a B P) (d : Data p a K B) (ha : IsAffine W.S)
    (hr : R.Horizontal r K)
    (hp' : B P = 1) (hn : ∀ Q : Prime X, B Q = 1 → Ample a.f (-Q.divisor))
    (hsize : (floors B).card ≤ m) :
    ∃ (Y V : Variety k) (b : Modification Y V) (N A : Divisor Y) (S : Prime Y),
      (∃ R : MarkedPatch Z G M I t f E b A S, R.Horizontal r N) ∧ Data p b N A ∧
      IsAffine V.S ∧ A S = 1 ∧ Ample b.f (-S.divisor) ∧ (∀ Q, A Q = 1 → Q = S) := by
  induction m using Nat.strong_induction_on generalizing X W with
  | ind m ih =>
    by_cases hu : ∀ Q, B Q = 1 → Q = P
    · exact ⟨X,W,a,K,B,P,⟨R,hr⟩,d,ha,hp',hn P hp',hu⟩
    push Not at hu
    obtain ⟨Q,hQ,hne⟩ := hu
    obtain ⟨x,hx,hg⟩ := hr
    have hd := input.descend R.C.dimension d P hp' (hn _ hp')
    obtain ⟨V,_,hj,L,hL,hK,hS,_,hl⟩ := prepare_at d P Q hp' hQ (Ne.symm hne) hn hd x hx ⊤ trivial
    have hv : ∃ R₁ : MarkedPatch Z G M I t f E L.f (Open.divisor V.i B) L.S, R₁.Horizontal r L.K := by
      rw [hL,hK]
      exact R.restrict_horizontal V L.S hS d.fac (by rw [hj];exact hg)
    obtain ⟨R₁,x₁,hx₁,hg₁⟩ := hv
    obtain ⟨J,A,h',⟨C⟩,hA,hK',hP,hj'⟩ := hl.cut_at hp x₁ hx₁
      (input.descend R₁.C.dimension hl.data L.S hl.one L.negative)
    have hj'' : ∃ R₂ : MarkedPatch Z G M I t f E A.f (Open.divisor J.i (Open.divisor V.i B)) A.S,
        R₂.Horizontal r A.K := by
      rw [hA,hK']
      exact R₁.restrict_horizontal J A.S hP hl.data.fac (by rw [hj'];exact hg₁)
    obtain ⟨R₂,hr₂⟩ := hj''
    obtain ⟨U',T',b,N,B',S,⟨R₃,hr₃⟩,hd',ha',hs,hanti,hlt⟩ := decrease input h' C R₂ hr₂
    have hlt' := hlt.trans_le ((open_count J.i _).trans ((open_count V.i _).trans hsize))
    exact ih _ hlt' R₃ hd' ha' hr₃ hs hanti le_rfl

end MarkedPatch
end BCHM.Graphs.Generic
end
