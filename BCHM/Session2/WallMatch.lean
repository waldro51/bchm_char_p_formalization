module

public import BCHM.Session2.WallTransit
public import BCHM.ComparisonStages
import BCHM.Session2.ResolutionStalk

/-! Tracking primes through the small transformations. Using the function
field of the base as common reference keeps the identification independent
of the chosen sequence of intermediate models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open WallStart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R T U : FanModel F W}

structure Match (R T : FanModel F W) (P : Prime R.Y) (Q : Prime T.Y) : Prop where
  labels : ∀ j, R.E j = P ↔ T.E j = Q
  valuation : ∀ f : W.F, ord P (R.f.pull f) = ord Q (T.f.pull f)
  center : R.f.f P.val = T.f.f Q.val

structure Tracks (R T : FanModel F W) : Prop where
  forth : ∀ P : Prime R.Y, ∃ Q : Prime T.Y, Match R T P Q
  back : ∀ Q : Prime T.Y, ∃ P : Prime R.Y, Match R T P Q

theorem Match.trans {P : Prime R.Y} {Q : Prime T.Y} {S : Prime U.Y}
    (h : Match R T P Q) (g : Match T U Q S) : Match R U P S :=
  ⟨fun j => (h.labels j).trans (g.labels j),fun f => (h.valuation f).trans (g.valuation f),
    h.center.trans g.center⟩

theorem Tracks.trans (h : Tracks R T) (g : Tracks T U) : Tracks R U := by
  constructor
  · intro P
    obtain ⟨Q,hQ⟩ := h.forth P
    obtain ⟨S,hS⟩ := g.forth Q
    exact ⟨S,hQ.trans hS⟩
  intro S
  obtain ⟨Q,hQ⟩ := g.back S
  obtain ⟨P,hP⟩ := h.back Q
  exact ⟨P,hP.trans hQ⟩

theorem Tracks.basis (h : Tracks R T) (j) : Match R T (R.E j) (T.E j) := by
  obtain ⟨Q,hQ⟩ := h.forth (R.E j)
  rwa [(hQ.labels j).mp rfl]

theorem step (s : Passage T U i) : Tracks T U := by
  have h (P : Prime T.Y) (Q : Prime U.Y) (he : s.g.f P.val = s.h.f Q.val) :
      Match T U P Q := by
    refine ⟨fun j => ?_,fun f => ?_,s.base _ _ he⟩
    · constructor
      · intro e
        exact (s.h.primeOver s.ch.2.1 ⟨_,s.sg P⟩).unique (by rw [← s.same,e]) he.symm
      intro e
      exact (s.g.primeOver s.cg.2.1 ⟨_,s.sh Q⟩).unique (by rw [s.same,e]) he
    rw [← Resolution.pull_comp s.v s.g _ s.eg,← Resolution.pull_comp s.v s.h _ s.eh,
      ord,ord,Resolution.ord_pull s.g s.cg.2.1 P.val (s.sg P),
      Resolution.ord_pull s.h s.ch.2.1 Q.val (s.sh Q),he]
  constructor
  · intro P
    obtain ⟨Q,hQ⟩ := (s.h.primeOver s.ch.2.1 ⟨_,s.sg P⟩).exists
    exact ⟨Q,h P Q hQ.symm⟩
  intro Q
  obtain ⟨P,hP⟩ := s.matchPrime Q
  exact ⟨P,h P Q hP⟩

theorem origin {l : Fin (m+1)} (ht : Reached C l T) :
    ∃ R : FanModel F W, Starts C R ∧ Tracks R T := by
  obtain ⟨B,h0,rfl,hn,ha⟩ := ht
  refine ⟨B 0,h0,?_⟩
  induction l using Fin.induction with
  | zero =>
    have h (P : Prime (B 0).Y) : Match (B 0) (B 0) P P :=
      ⟨fun _ => Iff.rfl,fun _ => rfl,rfl⟩
    exact ⟨fun P => ⟨P,h P⟩,fun P => ⟨P,h P⟩⟩
  | succ j ih =>
    have hj : j.castSucc < j.succ := Nat.lt_succ_self _
    refine (ih (fun l hl => hn l (hl.trans hj.le)) (fun l hl => ha l (hl.trans hj))).trans ?_
    obtain ⟨V,g,h,v,M,eg,eh,sg,sh,cg,ch,_,amp,pull,old,new,same,cur⟩ := ha j hj
    exact step (i := j) ⟨hn _ hj.le,hn _ le_rfl,V,g,h,v,M,eg,eh,sg,sh,cg,ch,amp,
      old,new,same,cur⟩

end BCHM.Comparison.WallChart
end
