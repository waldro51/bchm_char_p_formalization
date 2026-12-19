module

public import BCHM.Session5.DropModel
public import BCHM.Session5.MovCompare
import Mathlib.Tactic.Linarith

/-! Compare the lifted boundary with the original boundary at every
source prime, including those lost on the perturbed good model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z W : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ} {t : ℝ}

theorem PositivePart.marked (T : PositivePart P t) :
    ∃ K B : Divisor T.φ.Y, KltPair K B ∧ TransformsTo T.φ P.K K ∧
      TransformsTo T.φ P.B B ∧ RelLinEq T.φ.ρ (K+B) T.D ∧
      PseudoEffective T.φ.ρ (K+B) ∧
      NonPositive T.φ (P.K + P.B + t • P.H) (K + B + t • T.H) := by
  obtain ⟨hf,K,G,hK,hk,hG,hn,hklt,hneg,_⟩ := T.model
  obtain ⟨B,hB,_⟩ := transformUnique P.normal T.φ P.B
  have h : 0 ≤ B ∧ B ≤ G := by
    suffices h : ∀ Q, 0 ≤ B Q ∧ B Q ≤ G Q from ⟨fun Q => (h Q).1,fun Q => (h Q).2⟩
    intro Q
    obtain ⟨E,hE,_⟩ := T.φ.b.primeOver T.φ.normal Q
    let R : Prime X := ⟨_,T.φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [hB E R Q rfl hE,hG E R Q rfl hE]
    exact ⟨P.klt.2.1 R,(le_add_of_nonneg_right (smul_nonneg T.pos.le P.effH) :
      P.B ≤ P.B + t • P.H) R⟩
  have hk' := Session5.kltDown hf (show KltPair K G from
    ⟨⟨T.φ.normal,hK,hneg.1.1⟩,hn,hklt⟩) h.1 h.2
  have ht : TransformsTo T.φ (P.K+P.B) (K+B) := by
    intro E R Q hR hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,hk E R Q hR hQ,hB E R Q hR hQ]
  have he := (Session5.transportRelation P.normal T.φ P.adjoint ht T.td).1
  have hpe := pseudoFromEffective P.projective P.normal (realCartierOfFactorial P.qfact P.D)
    P.nefH.1 P.positiveEffective
  refine ⟨K,B,hk',hk,hB,he,pseudoOfLinear T.φ.projective T.φ.normal hk'.1.2.2 he
    (pseudoTransform P.projective P.normal T.φ hf hpe T.td),?_⟩
  have heq : G = B+t • T.H := by
    refine (transformUnique P.normal T.φ _).unique hG ?_
    intro E R Q hR hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hB E R Q hR hQ,T.th E R Q hR hQ]
  rw [add_assoc,add_assoc,← heq]
  exact hneg.1

private theorem pushesMarked (φ : BirationalContraction π)
    (a : Modification W X) (c : Modification W φ.Y) (v : Modification W φ.W)
    (hv : v.f ≫ φ.a.f = a.f ∧ v.f ≫ φ.b.f = c.f)
    {D : Divisor X} {G : Divisor φ.Y} {L : Divisor W}
    (h : TransformsTo φ D G) (hl : PushesTo a L D) : PushesTo c L G := by
  intro Q F hF
  have hq : φ.b.f (v.f F.val) = Q.val :=
    (congrArg (fun m : W.S ⟶ φ.Y.S => m F.val) hv.2).trans hF
  have h1 : Order.coheight (φ.b.f (v.f F.val)) = 1 := by rw [hq,Q.property]
  let E : Prime φ.W := ⟨v.f F.val,Resolution.coheight_one φ.b φ.normal _ h1⟩
  let R : Prime X := ⟨_,φ.noExtraction E h1⟩
  have hr : a.f F.val = R.val :=
    congrArg (fun m : W.S ⟶ X.S => m F.val) hv.1.symm
  exact (hl R F hr).trans (h E R Q rfl hq).symm

private theorem unperturbedBound (T : PositivePart P t)
    (a : Modification W X) (c : Modification W T.φ.Y) (hw : IsNormal W.S)
    (v : Modification W T.φ.W) (hv : v.f ≫ T.φ.a.f = a.f ∧ v.f ≫ T.φ.b.f = c.f)
    {D : Divisor T.φ.Y} {G : Divisor W}
    (hn : NonPositive T.φ (P.K + P.B + t • P.H) (D + t • T.H))
    (hg : PullsTo c D G) :
    ∀ R : Prime X, ∀ E : Prime W, a.f E.val = R.val → G E ≤ (P.K + P.B) R := by
  obtain ⟨H,hh,_⟩ := pullbackExists P.normal hw a P.H P.nefH.1
  obtain ⟨J,hj,_⟩ := pullbackExists T.φ.normal hw c T.H (realCartierOfFactorial T.model.1 _)
  obtain ⟨I,hi,_,hI⟩ := pullbackExists P.normal hw a _ P.klt.1.2.2
  have h := nonPositiveRefinement T.φ P.normal a c hw v hv (realCartierOfFactorial P.qfact _) hn
    (pullbackLinear a _ _ _ _ hi hh t) (pullbackLinear c _ _ _ _ hg hj t)
  have h' := smul_le_smul_of_nonneg_left (polarizationComparison P T a c hw v hv hh hj) T.pos.le
  have hle : G ≤ I := le_of_add_le_add_right ((add_le_add (le_refl G) h').trans h)
  exact fun R E hE => (hle E).trans_eq (hI R E hE)

set_option maxHeartbeats 1800000 in
theorem PositivePart.raise {p : ℕ} [CharP k p] (hp : p.Prime) (T : PositivePart P t)
    (Q : MapGraph T.φ.ρ) (hq : Contraction Q.b) (ho : ProperOverOpen Q)
    (hz : ∀ N, PullsTo Q.a T.D N → TrivialOnOpen Q.b N) :
    ∃ (W : Variety k) (a : Modification W X) (g : W.S ⟶ Q.Y.S) (L Λ : Divisor W),
      Regular W ∧ KltPair L Λ ∧ Contraction g ∧ g ≫ Q.ρ = a.f ≫ π ∧
      Big (g ≫ Q.ρ) Λ ∧ PseudoEffective (g ≫ Q.ρ) (L+Λ) ∧
      Nonempty (FibreBound g (L+Λ)) ∧
      ∀ R : Prime X, ∀ E : Prime W, a.f E.val = R.val → (L+Λ) E ≤ (P.K+P.B) R := by
  obtain ⟨K,B,hk,hK,hB,he,hpe,hn⟩ := T.marked
  let R : MapGraph T.φ.ρ := ⟨T.φ.W,T.φ.normalW,T.φ.b,T.φ.Y,T.φ.normal,
    T.φ.ρ,T.φ.projective,T.φ.b.f,rfl⟩
  obtain ⟨W,c,b,v,S,hab,hv,hw,hS,hbad,hstrict⟩ := resolveTwoGraphs hp T.φ.normal B Q R
  let a := chainMod v T.φ.a
  let g := b.f ≫ Q.b
  have hfac : v.f ≫ T.φ.a.f = a.f ∧ v.f ≫ T.φ.b.f = c.f := ⟨rfl,hv⟩
  have hc := refinementOverBase T.φ a c v hfac
  have hcomp : g ≫ Q.ρ = c.f ≫ T.φ.ρ := by
    unfold g
    rw [Category.assoc,Q.compatible,← Category.assoc,hab]
  obtain ⟨L,⟨hl,hl'⟩,_⟩ := canonicalLift a P.normal hw P.K P.klt.1.2.1
  have hr := realCartierOfFactorial P.qfact P.B
  obtain ⟨M,hm,_,hM⟩ := pullbackExists P.normal hw a P.B hr
  obtain ⟨A,ha,hle⟩ := (birationalPositivity π P.projective P.normal a hw P.B M hr hm).1.mp P.big
  rw [← hc] at ha
  have hM' := pushTransform T.φ P.normal a c v hfac.1 hfac.2 hB hm
  obtain ⟨Λ,D,F,hk',hb',hd,heq,hF,hF',_,hcap⟩ :=
    raiseWithBound hk c hw S hS hbad hstrict hl (pushesMarked T.φ a c v hfac hK hl') ha
      (fun P E hE => (hle E).trans_eq (hM' P E hE))
  refine ⟨W,a,g,L,Λ,fun w => (hstrict w).1,hk',
    contractionComp (contractionOfModification b Q.normal) hq,hcomp.trans hc,
    by rwa [hcomp],?_,?_,?_⟩
  · rw [hcomp]
    exact pseudoMonotone
      ((birationalPositivity _ T.φ.projective T.φ.normal c hw (K+B) D hk.1.2.2 hd).2.mp hpe)
      hk'.1.2.2 (by rw [heq]; exact le_add_of_nonneg_right hF)
  · obtain ⟨N,hN,hr,_⟩ := pullbackExists T.φ.normal Q.normal Q.a T.D
      (realCartierOfFactorial T.model.1 _)
    rw [heq]
    exact raisedBound Q hq ho T.φ.normal hw c b hab hk.1.2.2 he hN hr (hz N hN) hd hF'
  · intro R E hE
    have hu := unperturbedBound T a c hw v hfac hn hd R E hE
    rw [Finsupp.add_apply,hl' R E hE,Finsupp.add_apply]
    apply add_le_add le_rfl
    apply hcap E _ (P.klt.2.1 R) _ ((hle E).trans_eq (hM R E hE))
    rw [Finsupp.sub_apply,hl' R E hE,sub_le_iff_le_add,add_comm]
    exact hu

end BCHM.NV
end
