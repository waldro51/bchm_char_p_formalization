module
import BCHM.Session3.GStepsSupport

public import BCHM.Session2.WallView
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two rational weights and their principal relation on an affine
wall chart. All coefficients at the two distinguished primes are read on
the first modification, before making any of the small transformations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}

structure InitialMap (C : Crossing D) (R : FanModel F W) (p : Modification R.Y X) : Prop where
  normal : IsNormal R.Y.S
  comm : p.f ≫ D.f.f = R.f.f
  zero : p.f (R.E 0).val = D.S.val
  last : p.f (R.E (Fin.last m)).val = D.A.val
  interior : ∀ j, j ≠ 0 → j ≠ Fin.last m → p.f (R.E j).val = C.x
  exceptional : ∀ P : Prime R.Y, Order.coheight (p.f P.val) ≠ 1 → ∃ j, R.E j = P
  first : PullsTo p D.S.divisor R.total
  second : PullsTo p D.A.divisor (FanBase.second F R.E)

theorem initialMap (h : Starts C R) : ∃ p, InitialMap C R p := by
  obtain ⟨p,_,_,he,h0,hl,hc,hx,hs,ha,_,_,_,hd,_⟩ := h
  exact ⟨p,hd.1.2.1.1,he,h0,hl,hc,hx,hs,ha⟩

namespace InitialMap
variable (a : InitialMap C R p)
include a

theorem specializes (j) : p.f (R.E j).val ⤳ C.x := by
  have hx : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut]; exact subset_closure rfl
  by_cases hj : j = 0
  · rw [hj,a.zero]; exact specializes_iff_mem_closure.mpr hx.1
  by_cases hj' : j = Fin.last m
  · rw [hj',a.last]; exact specializes_iff_mem_closure.mpr hx.2
  rw [a.interior j hj hj']

theorem pullValue {M H : Divisor X} {t : X.F} {L : Divisor R.Y}
    (ht : Principal (M-H) t) (hh : C.x ∉ support H) (hl : PullsTo p M L) (j) :
    (ord (R.E j) (p.pull t) : ℝ) = L (R.E j) := by
  let V : X.S.Opens := ⟨_,(Graphs.support_closed H).isOpen_compl⟩
  have he : EquationOn M V t := by
    refine ⟨ht.1,fun P hP => ?_⟩
    have hz : H P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simpa [hz] using ht.2 P
  exact (he.pullCoeff p _ ((a.specializes j).mem_open V.isOpen hh)).unique (hl _) D.dlt.1.2.1.1

theorem firstValue (j) : ord (R.E j) (p.pull C.t) = (F.v j).1 := by
  have h := a.pullValue C.divt C.avoids.1 a.first j
  simp only [FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,Prime.divisor,
    Finsupp.single_apply,R.distinct.eq_iff,nsmul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact_mod_cast h

theorem secondValue (j) : ord (R.E j) (p.pull C.u) = (F.v j).2 := by
  have h := a.pullValue C.divu C.avoids.2 a.second j
  simp only [FanBase.second,Finsupp.finsetSum_apply,Finsupp.smul_apply,Prime.divisor,
    Finsupp.single_apply,R.distinct.eq_iff,nsmul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact_mod_cast h

theorem thirdValue (j) : ord (R.E j) (p.pull C.z) = 0 := by
  have he : EquationOn 0 (⟨_,((Graphs.support_closed C.P).union
      (Graphs.support_closed C.Q)).isOpen_compl⟩ : X.S.Opens) C.z := by
    refine ⟨C.divz.1,fun P hP => ?_⟩
    have h₁ : C.P P = 0 := by_contra fun h => hP (.inl (Graphs.support_of_coeff h))
    have h₂ : C.Q P = 0 := by_contra fun h => hP (.inr (Graphs.support_of_coeff h))
    simpa [h₁,h₂] using C.divz.2 P
  have hv := (a.specializes j).mem_open ((Graphs.support_closed C.P).union
    (Graphs.support_closed C.Q)).isOpen_compl (not_or.mpr C.avoids)
  have hz : PullbackCoeff p 0 (R.E j) 0 := by
    refine ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  exact_mod_cast (he.pullCoeff p _ hv).unique hz D.dlt.1.2.1.1

theorem outside (P : Prime R.Y) (hp : P ∉ Set.range R.E) :
    ∃ Q : Prime X, Q ≠ D.S ∧ Q ≠ D.A ∧ p.f P.val = Q.val ∧
      ∀ f : X.F, ord P (p.pull f) = ord Q f := by
  have hx := D.dlt.1.2.1.1
  have hq : Order.coheight (p.f P.val) = 1 := by_contra fun h => hp (a.exceptional _ h)
  let Q : Prime X := ⟨_,hq⟩
  refine ⟨Q,?_,?_,rfl,fun f => Resolution.ord_pull p hx P.val hq f⟩
  · exact fun e => hp ⟨0,(p.primeOver hx Q).unique (by rw [a.zero,e]) rfl⟩
  exact fun e => hp ⟨_,(p.primeOver hx Q).unique (by rw [a.last,e]) rfl⟩

theorem above (Q : Prime X) (hs : Q ≠ D.S) (ha : Q ≠ D.A) :
    ∃ P : Prime R.Y, P ∉ Set.range R.E ∧ p.f P.val = Q.val := by
  obtain ⟨P,hP⟩ := (p.primeOver D.dlt.1.2.1.1 Q).exists
  refine ⟨P,?_,hP⟩
  rintro ⟨j,rfl⟩
  by_cases hj : j = 0
  · exact hs (Subtype.ext (hP.symm.trans (hj ▸ a.zero)))
  by_cases hj' : j = Fin.last m
  · exact ha (Subtype.ext (hP.symm.trans (hj' ▸ a.last)))
  have he := Q.property
  rw [← hP,a.interior j hj hj',C.codim] at he
  norm_num at he

end InitialMap

namespace View
variable (B : View R i Y)

def move (D : TwoFloors X W) : X.F ≃+* Y.F := D.f.pull.symm.trans B.field

theorem liftValue (a : InitialMap C R p) (P : Prime R.Y) (Q : Prime Y)
    (h : ∀ t : W.F, ord P (R.f.pull t) = ord Q (B.field t)) (f : X.F) :
    ord Q (B.move D f) = ord P (p.pull f) := by
  change ord Q (B.field (D.f.pull.symm f)) = _
  rw [← h,← Resolution.pull_comp _ _ _ a.comm,RingEquiv.apply_symm_apply]

theorem leftValue (a : InitialMap C R p) (f : X.F) :
    ord B.E (B.move D f) = ord (R.E i.castSucc) (p.pull f) := by
  obtain ⟨Q,hQ,_,_,hv⟩ := B.forth (R.E i.castSucc) (fun _ he => .inl (R.distinct he))
  rw [hQ.mp rfl]
  exact B.liftValue a _ _ hv _

theorem rightValue (a : InitialMap C R p) (f : X.F) :
    ord B.N (B.move D f) = ord (R.E i.succ) (p.pull f) := by
  obtain ⟨Q,_,hQ,_,hv⟩ := B.forth (R.E i.succ) (fun _ he => .inr (R.distinct he))
  rw [hQ.mp rfl]
  exact B.liftValue a _ _ hv _

theorem oldCenter (a : InitialMap C R p) (Q : Prime Y) (he : B.E ≠ Q) (hn : B.N ≠ Q) :
    ∃ P : Prime X, P ≠ D.S ∧ P ≠ D.A ∧ D.f.f P.val = B.π Q.val ∧ ∀ f : X.F, ord Q (B.move D f) = ord P f := by
  obtain ⟨P,hp,hE,hN,hc,ho⟩ := B.back Q
  have hu : P ∉ Set.range R.E := by
    rintro ⟨j,hj⟩
    rcases hp _ hj with rfl|rfl
    · exact he (hE.mp hj)
    exact hn (hN.mp hj)
  obtain ⟨L,hL,hL',hl,hv⟩ := a.outside P hu
  refine ⟨L,hL,hL',?_,fun f => (B.liftValue a _ _ ho f).trans (hv f)⟩
  rw [← hl,← Scheme.Hom.comp_apply,a.comm,hc]

theorem oldValue (a : InitialMap C R p) (Q : Prime Y) (he : B.E ≠ Q) (hn : B.N ≠ Q) :
    ∃ P : Prime X, P ≠ D.S ∧ P ≠ D.A ∧ ∀ f : X.F, ord Q (B.move D f) = ord P f := by
  obtain ⟨L,hL,hL',_,hv⟩ := B.oldCenter a Q he hn
  exact ⟨L,hL,hL',hv⟩

theorem oldPrime (a : InitialMap C R p) (P : Prime X) (hs : P ≠ D.S) (ha : P ≠ D.A) :
    ∃ Q : Prime Y, B.E ≠ Q ∧ B.N ≠ Q ∧ ∀ f : X.F, ord Q (B.move D f) = ord P f := by
  obtain ⟨L,hL,hl⟩ := a.above P hs ha
  obtain ⟨Q,hE,hN,_,h⟩ := B.forth L (fun _ e => (hL ⟨_,e⟩).elim)
  refine ⟨Q,fun he => hL ⟨_,hE.mpr he⟩,fun hn => hL ⟨_,hN.mpr hn⟩,fun f => ?_⟩
  rw [B.liftValue a L Q h,ord,Resolution.ord_pull p D.dlt.1.2.1.1 L.val (by rw [hl,P.property]),hl]
  rfl

end View
end BCHM.Comparison.WallChart
end
