module

public import BCHM.Session2.ResolutionFanCrepant
public import BCHM.Session2.ResolutionFanLiftSNC
import BCHM.Divisors
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith

/-! The crepant boundary on a regular subdivision and its dlt property. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}


variable [IsAlgClosed k] {C : Crossing D} {E : Fin (m+1) → Prime Y}

theorem Model.crepant (h : Model D F a N) (C : Crossing D)
    (P : Prime Y) (hp : Order.coheight (a.f P.val) ≠ 1) :
    LogDiscrepancy a D.K (D.S.divisor+D.A.divisor+D.B) P 0 := by
  have e := h.exceptional C P hp
  obtain ⟨i,hi,_,hi'⟩ := h.weight e
  obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
  exact (h.regularRay j hi).crepant h.normal e

theorem lift_boundary (hy : IsNormal Y.S)
    (he : ∀ P : Prime Y, Order.coheight (a.f P.val) ≠ 1 →
      LogDiscrepancy a D.K (D.S.divisor+D.A.divisor+D.B) P 0) :
    ∃ L G : Divisor Y, PushesTo a L D.K ∧ PushesTo a G (D.S.divisor+D.A.divisor+D.B) ∧
      (∀ P : Prime Y, Order.coheight (a.f P.val) ≠ 1 → G P = 1) ∧ LC L G ∧
      PullsTo a (D.K+(D.S.divisor+D.A.divisor+D.B)) (L+G) := by
  have hX := D.dlt.1.2.1
  have hcan := canonicalLift a hX.1 hy D.K hX.2.1
  obtain ⟨L,hL,hk⟩ := hcan.exists
  obtain ⟨H,hH,hR,hp⟩ := pullbackExists hX.1 hy a _ hX.2.2
  let G := H-L
  have hG : L+G = H := add_sub_cancel ..
  have hY : SubPair L G := ⟨hy,hL,hG.symm ▸ hR⟩
  have hpull : PullsTo a (D.K+(D.S.divisor+D.A.divisor+D.B)) (L+G) := hG.symm ▸ hH
  have hpush : PushesTo a G (D.S.divisor+D.A.divisor+D.B) := by
    intro Q P e
    rw [show G = H-L from rfl,Finsupp.sub_apply,hp Q P e,hk Q P e,Finsupp.add_apply]
    exact add_sub_cancel_left ..
  have hE (P : Prime Y) (h : Order.coheight (a.f P.val) ≠ 1) : G P = 1 := by
    obtain ⟨A,hA,hk',h'⟩ := he P h
    rw [hcan.unique ⟨hA,hk'⟩ ⟨hL,hk⟩] at h'
    have hv := h'.unique (hpull P) hX.1
    rw [Finsupp.add_apply] at hv
    linarith
  refine ⟨L,G,hk,hpush,hE,⟨?_,hY,?_⟩,hpull⟩
  · intro P
    by_cases hh : Order.coheight (a.f P.val) = 1
    · let Q : Prime X := ⟨_,hh⟩
      rw [hpush Q P rfl]
      exact D.dlt.1.1 Q
    rw [hE P hh]
    exact zero_le_one
  intro T ht b P
  obtain ⟨d,hd,hpos⟩ := D.dlt.1.2.2 T ht (Session4.composeModification b a) P
  exact ⟨d,(crepantDiscrepancy a b _ rfl ht _ _ _ _ hX hY hk hpull P d).mpr hd,hpos⟩

theorem Realized.divisors (h : Realized C F a N E) :
    ∃ K B : Divisor Y, PushesTo a K D.K ∧ PushesTo a B D.B ∧ (∀ i, B (E i) = 0) ∧
      Dlt K ((∑ i, (E i).divisor) + B) ∧
      PullsTo a (D.K + D.S.divisor + D.A.divisor + D.B)
        (K + (∑ i, (E i).divisor) + B) := by
  obtain ⟨L,G,hL,hG,hE,hlc,hpull⟩ := lift_boundary h.model.normal (h.model.crepant C)
  have hd : Dlt L G := by
    obtain ⟨V,hV,hz⟩ := D.dlt.2
    refine ⟨hlc,a.f ⁻¹ᵁ V,fun y hy => h.snc hG (hV _ hy),?_⟩
    intro T ht b P hp
    exact hz T ht (Session4.composeModification b a) P
      ((crepantDiscrepancy a b _ rfl ht _ _ _ _ D.dlt.1.2.1 hlc.2.1 hL hpull P 0).mp hp)
  let R := ∑ i, (E i).divisor
  have hr (j) : R (E j) = 1 := by
    simp only [R,Finset.sum_apply',Prime.divisor,Finsupp.single_apply,h.inj.eq_iff,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hz (i) : G (E i) = 1 := by
    by_cases hi : i = 0
    · rw [hi,hG D.S _ h.centres.1]
      simp [Prime.divisor,D.distinct.symm,D.floor.2.1]
    by_cases hj : i = Fin.last m
    · rw [hj,hG D.A _ h.centres.2.1]
      simp [Prime.divisor,D.distinct,D.floor.2.2.1]
    apply hE
    rw [h.centres.2.2 i hi hj,C.codim]
    norm_num
  have he : R + (G-R) = G := add_sub_cancel ..
  refine ⟨L,G-R,hL,?_,fun i => by rw [Finsupp.sub_apply,hz i,hr i,sub_self],?_,?_⟩
  · intro Q P e
    rw [Finsupp.sub_apply]
    by_cases hp : P ∈ Set.range E
    · obtain ⟨i,rfl⟩ := hp
      rw [hz,hr,sub_self]
      by_cases hi : i = 0
      · rw [hi,h.centres.1] at e
        exact (show D.S = Q from Subtype.ext e) ▸ D.floor.2.1.symm
      by_cases hj : i = Fin.last m
      · rw [hj,h.centres.2.1] at e
        exact (show D.A = Q from Subtype.ext e) ▸ D.floor.2.2.1.symm
      have hs := h.centres.2.2 i hi hj
      rw [e] at hs
      have hh := C.codim
      rw [← hs,Q.property] at hh
      norm_num at hh
    have hx := D.dlt.1.2.1.1
    have hS : D.S ≠ Q := fun hq => hp ⟨0,(a.primeOver hx Q).unique
      (h.centres.1.trans (congrArg Subtype.val hq)) e⟩
    have hA : D.A ≠ Q := fun hq => hp ⟨Fin.last m,(a.primeOver hx Q).unique
      (h.centres.2.1.trans (congrArg Subtype.val hq)) e⟩
    have hn (i) : E i ≠ P := fun e => hp ⟨i,e⟩
    rw [hG Q P e]
    simp [R,Finset.sum_apply',Prime.divisor,hn,hS,hA]
  · exact he.symm ▸ hd
  · rw [add_assoc L,he,add_assoc D.K,add_assoc D.K]
    exact hpull

end BCHM.Comparison.FanBlowup
end
end

