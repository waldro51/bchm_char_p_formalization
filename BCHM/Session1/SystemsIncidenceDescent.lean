module

public import BCHM.Session1.SystemsIncidenceMembers
public import BCHM.Session1.SystemsIncidenceOrder
import BCHM.Session1.SystemsTwists
public import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.FrameRelations
import BCHM.Session2.DilutionChoice
import BCHM.Session3.ValRegular
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descending a moving incidence family from the resolution.
Only one member of the original residual system is needed to pin down the
linear equivalence. All changes of member then descend through the
birational isomorphism of function fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Dilution Session1
variable {k : Type u} [Field k] {X Y : Variety k}
    {a : Modification Y X} {b : Modification (line Y) (line X)}
    {D E L M : Divisor X} {F H : Divisor Y} {n N l p d : ℕ}

private theorem lin_add (h : LinEq D E) (h' : LinEq L M) : LinEq (D+L) (E+M) := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := h'
  refine ⟨s*t,mul_ne_zero hs ht,fun P => ?_⟩
  rw [show D+L-(E+M) = (D-E)+(L-M) by abel,Finsupp.add_apply,hs',ht',
    ord,ord,ord,Scheme.ord_mul hs ht,Int.cast_add]

private theorem lin_sub (h : LinEq D E) (h' : LinEq L E) : LinEq D L := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := h'
  refine ⟨s/t,div_ne_zero hs ht,fun P => ?_⟩
  rw [show D-L = (D-E)-(L-E) by abel,Finsupp.sub_apply,hs',ht',
    ord,ord,ord,Scheme.ord_div _ hs ht,Int.cast_sub]

private theorem lin_sum {A : Fin N → Divisor X} (h : ∀ i, LinEq (A i) D) :
    LinEq (∑ i, A i) (N • D) := by
  suffices ∀ S : Finset (Fin N), LinEq (∑ i ∈ S, A i) (∑ _ ∈ S, D) from
    by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun P => by simp [ord]⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact lin_add (h i) ih

private theorem lin_pull [IsNormal (line X).S] (hx : IsNormal X.S)
    (h : LinEq D E) : LinEq (pullLinear D) (pullLinear E) := by
  obtain ⟨s,hs⟩ := h
  rw [LinEq,← map_sub]
  exact ⟨_,principal_proj hx hs⟩

private theorem changeMember (h : PullsTo a D (F+H)) (he : LinEq D E)
    {A : Divisor Y} (ha : LinEq A H) :
    ∃ G : Divisor X, LinEq G E ∧ PullsTo a G (F+A) := by
  obtain ⟨t,ht,ht'⟩ := ha
  obtain ⟨s,rfl⟩ := a.pull.surjective t
  have hs := (map_ne_zero_iff a.pull a.pull.injective).mp ht
  obtain ⟨G,hG,_⟩ := principalExists s hs
  have he' : LinEq G 0 := ⟨s,by simpa using hG⟩
  refine ⟨D+G,by simpa using lin_add he he',fun P => ?_⟩
  convert coeffAdd (h P) (coeffPrincipal hG) using 1
  rw [← ht' P,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.add_apply]
  abel

private theorem effective_down (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : PullsTo a D F) (he : 0 ≤ F) : 0 ≤ D := by
  intro P
  obtain ⟨Q,hQ⟩ := (a.primeOver hx P).exists
  rw [← h.pushesTo hx hy P Q hQ]
  exact he Q

theorem reference [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (hy : Graphs.Regular Y) {M : Mark X} (h : Represents a M F) :
    ∃ (U : FreeSystem Y) (G : Divisor Y) (D : Divisor X),
      LinEq G U.D ∧ LinEq D M.G ∧ PullsTo a D (F+G) := by
  obtain ⟨U,hu⟩ := h.residual hp hx hy
  obtain ⟨G,hG,⟨s,hs,hp'⟩,_⟩ := avoidFinite hy.normal U.D U.cartier U.V U.sections U.free ∅
  obtain ⟨D,_,⟨t,_,ht⟩,_,hd⟩ := hu G hG ⟨s,hs,hp'⟩
  exact ⟨U,G,D,⟨s,hp'⟩,⟨t,ht⟩,hd⟩


theorem qOfLin {N : ℕ} (h : LinEq D (N • E)) (he : QCartier E) : QCartier D := by
  obtain ⟨t,ht,ht'⟩ := h
  have hc : QCartier (D-N • E) := ⟨1,one_pos,by
    rw [one_smul]
    exact fun _ => ⟨⊤,t,trivial,ht,fun P _ => ht' P⟩⟩
  have hn : QCartier (N • E) := by
    simpa only [Rat.cast_natCast,Nat.cast_smul_eq_nsmul] using rationalCartierScale he (N : ℚ)
  have hs := rationalCartierSum (D := ![D-N • E,N • E]) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc
    · rw [Subsingleton.elim j 0]
      exact hn)
  simpa [Fin.sum_univ_two] using hs

theorem relOfLin {U : Variety k} {π : X.S ⟶ U.S} (hx : IsNormal X.S)
    (hπ : Contraction π) (h : LinEq D (N • E)) (he : QRel π E L) :
    QRel π D (N • L) := by
  have hm : D-N • E ∈ rationalTwists π := by
    obtain ⟨s,hs⟩ := h
    refine ⟨1,one_pos,?_⟩
    rw [one_smul]
    exact Meeting.twistOfLocal hπ hx fun z => ⟨⊤,s,trivial,hs.1,fun P _ => hs.2 P⟩
  have hh := (rationalTwists π).add_mem hm
    ((rationalTwists π).nsmul_mem (show E-L ∈ rationalTwists π from he) N)
  rw [smul_sub,← add_sub_assoc,sub_add_cancel] at hh
  exact hh

set_option maxHeartbeats 1200000 in
theorem makeColumns [IsAlgClosed k] [CharP k p] [IsNormal (line X).S] [IsNormal (line Y).S]
    (hp : p.Prime) (hx : IsNormal X.S) (hy : Graphs.Regular Y)
    (hd : topologicalKrullDim Y.S = d) (hl : d+1 ≤ l) (hn : l < p)
    (hb : b.f = lineMap a.f) {R : Divisor Y} (hR : ∀ y, SNCAt R y)
    {M : Fin n → Mark X} {F : Fin n → Divisor Y} (h : ∀ i, Represents a (M i) (F i)) :
    ∃ (D : Fin n → Divisor (line X)) (A : Fin n → Fin N → Divisor (line Y)),
      GoodList (pullLinear R) l A ∧
      (∀ i, LinEq (D i) (N • pullLinear (M i).G)) ∧
      (∀ i, 0 ≤ D i ∧ QCartier (D i)) ∧
      ∀ i, PullsTo b (D i) (N • pullLinear (F i) + ∑ j, A i j) := by
  choose U G D hG hD ha using fun i => reference hp hx hy (h i)
  have hd' : topologicalKrullDim (line Y).S = ↑(d+1:ℕ) := by rw [lineDim,hd]; simp
  obtain ⟨A,hA,hcount⟩ := boundedIncidence hd'
    (fun i : Fin n × Fin N => IncidenceMember R (U i.1) l)
    (fun i => chooseMember hy.normal hd (by omega) hn hR _)
  have hall (i : Fin n) (j : Fin N) :
      ∃ B : Divisor (line X), LinEq B (pullLinear (M i).G) ∧
        PullsTo b B (pullLinear (F i)+A (i,j)) := by
    obtain ⟨_,_,_,s,_,hs⟩ := hA (i,j)
    have h₁ := pulls_proj hx hy.normal hb (ha i)
    rw [map_add] at h₁
    exact changeMember h₁ (lin_pull hx (hD i))
      (lin_sub ⟨_,hs⟩ (lin_pull hy.normal (hG i)))
  choose B he hpull using hall
  have hpos (i : Fin n) (j : Fin N) : 0 ≤ B i j := by
    have hf : 0 ≤ F i := fun P => MarkOrder.nonneg hx hy.normal ((h i).value hy.normal P)
    have ht := le_proj hf
    rw [map_zero] at ht
    exact effective_down inferInstance inferInstance (hpull i j) (add_nonneg ht (hA (i,j)).2.1)
  refine ⟨fun i => ∑ j, B i j,fun i j => A (i,j),
    ⟨fun i j => ⟨(hA (i,j)).1,(hA (i,j)).2.1,(hA (i,j)).2.2.1⟩,
      fun y => (hcount y).trans (hl.trans (Nat.le_succ _))⟩,fun i => lin_sum (he i),
    fun i => ⟨Finset.sum_nonneg fun j _ => hpos i j,
      qOfLin (lin_sum (he i)) (qCartier_proj hx (M i).rational)⟩,fun i P => ?_⟩
  convert coeffSum Finset.univ (fun j => hpull i j P) using 1
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.finsetSum_apply,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Finsupp.smul_apply]

end BCHM.Bounded.Incidence
end
