module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.Extraction
public import BCHM.Session5.MovMoveOnly
import BCHM.Session2.DilutionDescent
import BCHM.Session4.ExRestoreExtraction
import BCHM.Session5.DesModels
import BCHM.Types.BasePointFree
import Mathlib.Tactic.Linarith

/-! Display the distinguished prime and restore any effective one-place
boundary on the same extraction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

structure Extraction (v : Place X) where
  Y : Variety k
  a : Modification Y X
  normal : IsNormal Y.S
  qfact : QFactorial Y
  S : Prime Y
  displays : ∀ t, ord S (a.pull t) = v.value t
  unique : ∀ E, Exceptional a E → E = S

lemma sameOrd (hx : IsNormal X.S) {P Q : Prime X}
    (he : ∀ t, ord P t = ord Q t) : P = Q :=
  Subtype.ext (Session4.centreOfEqualOrder hx ⟨X,hx,.identity X,P⟩ Q he)

lemma extract {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X) (hq : QFactorial X)
    {K B : Divisor X} {v : Place X} (h : BPF.OnlyPlace K B v) (hk : Klt K 0) :
    Nonempty (Extraction v) := by
  by_cases hv : Exceptional v.a v.E
  · obtain ⟨C,hC,hl⟩ := lowered hq v hv h.1 h.2.1 hk
    obtain ⟨Y,a,L,G,hy,hL,_,_,_,he⟩ := extractPlaces hp hr K C hC {v}
      (fun w hw => (Finset.mem_singleton.mp hw).symm ▸ hl)
    obtain ⟨S,hS⟩ := he.1 v (Finset.mem_singleton_self _)
    refine ⟨⟨Y,a,hL.1.1,hy,S,hS,fun E hE => ?_⟩⟩
    obtain ⟨w,hw,hw'⟩ := he.2 E hE
    rw [Finset.mem_singleton.mp hw] at hw'
    apply sameOrd hL.1.1
    intro t
    obtain ⟨s,rfl⟩ := a.pull.surjective t
    exact (hw' s).trans (hS s).symm
  · let P : Prime X := ⟨_,not_not.mp hv⟩
    refine ⟨⟨X,.identity X,h.1.2.1.1,hq,P,fun t => ?_,fun E hE => (hE E.property).elim⟩⟩
    exact (v.a.ord_pull h.1.2.1.1 v.normal v.E P rfl t).symm

namespace Extraction
variable {v : Place X} (A : Extraction v)

lemma restore {K B : Divisor X} (h : BPF.OnlyPlace K B v)
    {L G : Divisor A.Y} (hL : IsCanonical L) (hl : PushesTo A.a L K)
    (hg : PullsTo A.a (K+B) (L+G)) :
    A.a.f A.S.val = v.center ∧ G A.S = 1 ∧ Plt L G ∧
      (∀ E, E ≠ A.S → G E < 1) ∧ PushesTo A.a G B := by
  have hsub : SubPair L G := ⟨A.normal,hL,realCartierOfFactorial A.qfact _⟩
  have hsub' := h.1.2.1
  have hlc := (Dilution.subLcCrepant A.a hsub' hsub hl hg).mp h.1.2
  have hd (Q : Prime A.Y) : LogDiscrepancy A.a K B Q (1-G Q) := by
    refine ⟨L,hL,hl,?_⟩
    rw [show 1 + L Q - (1-G Q) = L Q+G Q by ring,← Finsupp.add_apply]
    exact hg Q
  obtain ⟨he,hQ⟩ := Session4.compareMarkedPlace A.a A.normal A.S v A.displays
    hsub' (hd A.S) h.2.1
  have hS : G A.S = 1 := (sub_eq_zero.mp hQ).symm
  have hpush : PushesTo A.a G B := by
    intro P Q hP
    have h' := hg.pushesTo hsub'.1 A.normal P Q hP
    rw [Finsupp.add_apply,Finsupp.add_apply,hl P Q hP] at h'
    exact add_left_cancel h'
  have hpos : 0 ≤ G := by
    intro E
    by_cases he : Exceptional A.a E
    · rw [A.unique E he,hS];exact zero_le_one
    let P : Prime X := ⟨_,not_not.mp he⟩
    rw [hpush P E rfl]
    exact h.1.1 P
  refine ⟨he,hS,⟨⟨hpos,hlc⟩,?_⟩,?_,hpush⟩
  · intro T ht a E hE d hd'
    obtain ⟨c,hc,hc'⟩ := hlc.2 T ht a E
    have hnn : 0 ≤ d := (Session4.discrepancyUnique hsub ht hc hd') ▸ hc'
    rcases hnn.eq_or_lt with h0|h0
    · subst d
      have hw := (crepantDiscrepancy A.a a (chainMod a A.a) rfl ht K B L G hsub' hsub
        hl hg E 0).mp hd'
      have hd'' := h.2.2 ⟨T,ht,chainMod a A.a,E⟩ hw
      exfalso
      apply Session4.exceptionalOrder A.normal ⟨T,ht,a,E⟩ hE A.S
      intro f
      obtain ⟨t,rfl⟩ := A.a.pull.surjective f
      exact (hd'' t).symm.trans (A.displays t).symm
    exact h0
  · intro E he
    apply lt_of_le_of_ne (hlc.bound E)
    intro he'
    have hz := hd E
    rw [he',sub_self] at hz
    have hv := h.2.2 ⟨A.Y,A.normal,A.a,E⟩ hz
    apply he
    apply sameOrd A.normal
    intro f
    obtain ⟨t,rfl⟩ := A.a.pull.surjective f
    exact (hv t).symm.trans (A.displays t).symm

end Extraction
end BCHM.NV.MovingPlace
end
