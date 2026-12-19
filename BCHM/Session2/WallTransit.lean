module

public import BCHM.Session2.WallPassed
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExPullback
import BCHM.Resolution

/-! Transport of divisors between two small models. All equalities are
checked at pairs of primes over the same point of the normal wall base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallStart
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m} {i : Fin m}
  {D : TwoFloors X W} {T U : FanModel F W}

structure Passage (T U : FanModel F W) (i : Fin m) where
  source : IsNormal T.Y.S
  target : IsNormal U.Y.S
  V : Variety k
  g : Modification T.Y V
  h : Modification U.Y V
  v : Modification V W
  M : Divisor V
  eg : g.f ≫ v.f = T.f.f
  eh : h.f ≫ v.f = U.f.f
  sg : Small g
  sh : Small h
  cg : Contraction g.f
  ch : Contraction h.f
  ample : Ample v.f M
  old : Ample g.f (-T.total)
  new : Ample h.f U.total
  same : ∀ j, g.f (T.E j).val = h.f (U.E j).val
  current : ∀ A : Curve U.Y, A.Vertical U.f.f → Set.range A.f ⊆ (U.E i.castSucc).locus →
    0 ≤ degree A U.total

namespace Passage
variable (s : Passage T U i)

def EqOver (L : Divisor T.Y) (N : Divisor U.Y) : Prop :=
  ∀ (P : Prime T.Y) (Q : Prime U.Y), s.g.f P.val = s.h.f Q.val → N Q = L P

theorem matchPrime (Q : Prime U.Y) : ∃ P : Prime T.Y, s.g.f P.val = s.h.f Q.val :=
  (s.g.primeOver s.cg.2.1 ⟨_,s.sh Q⟩).exists

theorem transfer (G : Divisor T.Y) : ∃ H, s.EqOver G H := by
  obtain ⟨B,hB,_⟩ := pushforwardUnique s.g s.cg.2.1 s.source G
  let f (Q : Prime U.Y) : Prime s.V := ⟨_,s.sh Q⟩
  have hf : Function.Injective f := fun P Q h =>
    (s.h.primeOver s.ch.2.1 (f Q)).unique (congrArg Subtype.val h) rfl
  exact ⟨B.comapDomain f hf.injOn,fun P Q h => (hB (f Q) P h).symm⟩

theorem basis (j) : s.EqOver (T.E j).divisor (U.E j).divisor := by
  intro P Q he
  have h : U.E j = Q ↔ T.E j = P := by
    constructor
    · intro e
      exact (s.g.primeOver s.cg.2.1 ⟨_,s.sh Q⟩).unique (by rw [s.same,e]) he
    · intro e
      exact (s.h.primeOver s.ch.2.1 ⟨_,s.sg P⟩).unique (by rw [← s.same,e]) he.symm
  simp [Prime.divisor,Finsupp.single_apply,h]

theorem total : s.EqOver T.total U.total := by
  intro P Q he
  simp only [FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,fun j => s.basis j P Q he]

theorem second : s.EqOver (FanBase.second F T.E) (FanBase.second F U.E) := by
  intro P Q he
  simp only [FanBase.second,Finsupp.finsetSum_apply,Finsupp.smul_apply,fun j => s.basis j P Q he]

theorem weightLeft (j) : s.EqOver (left F T.E j) (left F U.E j) := by
  intro P Q he
  rw [left,left,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split <;> simp [s.basis l P Q he]

theorem weightRight (j) : s.EqOver (right F T.E j) (right F U.E j) := by
  intro P Q he
  rw [right,right,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split <;> simp [s.basis l P Q he]

def field : T.Y.F ≃+* U.Y.F := s.g.pull.symm.trans s.h.pull

theorem ordField (P : Prime T.Y) (Q : Prime U.Y) (he : s.g.f P.val = s.h.f Q.val)
    (t : T.Y.F) : ord Q (s.field t) = ord P t := by
  let R : Prime s.V := ⟨_,s.sh Q⟩
  change ord Q (s.h.pull (s.g.pull.symm t)) = _
  rw [s.h.ord_pull s.ch.2.1 s.target Q R rfl,← s.g.ord_pull s.cg.2.1 s.source P R he,
    s.g.pull.apply_symm_apply]

theorem principal {A : Divisor T.Y} {B : Divisor U.Y} (he : s.EqOver A B)
    (h : QPrincipal A) : QPrincipal B := by
  obtain ⟨n,t,hn,ht⟩ := h
  refine ⟨n,s.field t,hn,(map_ne_zero s.field).mpr ht.1,fun Q => ?_⟩
  obtain ⟨P,hp⟩ := s.matchPrime Q
  rw [s.ordField P Q hp,← ht.2 P,Finsupp.smul_apply,Finsupp.smul_apply,he P Q hp]

theorem base (P : Prime T.Y) (Q : Prime U.Y) (he : s.g.f P.val = s.h.f Q.val) :
    T.f.f P.val = U.f.f Q.val := by
  rw [← s.eg,← s.eh,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,he]

include s in
theorem generic (ht : Generic T) : Generic U := by
  intro y hy
  obtain ⟨V,hV,n,t,hn,ht⟩ := ht y hy
  refine ⟨V,hV,n,s.field t,hn,(map_ne_zero s.field).mpr ht.1,fun Q hQ => ?_⟩
  obtain ⟨P,hp⟩ := s.matchPrime Q
  have hP : P.val ∈ T.f.f ⁻¹ᵁ V := by change T.f.f _ ∈ V; rw [s.base P Q hp]; exact hQ
  rw [s.ordField P Q hp,← ht.2 P hP,Finsupp.smul_apply,Finsupp.smul_apply,s.total P Q hp]

include s in
theorem centers (ht : ∀ j, Order.coheight (T.f.f (T.E j).val) ≤ 2) :
    ∀ j, Order.coheight (U.f.f (U.E j).val) ≤ 2 := by
  intro j
  rw [← s.base _ _ (s.same j)]
  exact ht j

theorem boundary {B : Divisor T.Y} {G : Divisor U.Y} (he : s.EqOver B G) :
    s.EqOver ((∑ j, (T.E j).divisor)+B) ((∑ j, (U.E j).divisor)+G) := by
  intro P Q hp
  simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,he P Q hp,fun j => s.basis j P Q hp]

theorem bounds {B : Divisor T.Y} {G : Divisor U.Y} (he : s.EqOver B G)
    (hb : 0 ≤ B ∧ (∀ j, B (T.E j) = 0) ∧ ∀ P, B P < 1) :
    0 ≤ G ∧ (∀ j, G (U.E j) = 0) ∧ ∀ Q, G Q < 1 := by
  refine ⟨fun Q => ?_,fun j => (he _ _ (s.same j)).trans (hb.2.1 j),fun Q => ?_⟩
  · obtain ⟨P,hP⟩ := s.matchPrime Q
    rw [he P Q hP]
    exact hb.1 P
  · obtain ⟨P,hP⟩ := s.matchPrime Q
    rw [he P Q hP]
    exact hb.2.2 P

end Passage
end BCHM.Comparison.WallStart
end
