module

public import BCHM.Session3.GraphPrograms
public import BCHM.Session3.GraphBoundary
import BCHM.Session3.GraphAmple
import BCHM.Session3.GStepsCompletion
import BCHM.Session3.ZeroSlopes
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! Locating a failed contraction on the prescribed graph.
The first-coordinate divisor still has positive coefficient on the
strict transform of the original prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {p : ℕ} [CharP k p] {a : Modification X W} {D : Prime W}
    {F : Finset X.F} {K B : Divisor X} {S : Prime X}

structure MissingGraph (R : CoordinateGraph a D F) (p : ℕ) where
  s : Stage R.Z
  f : GraphFailure s
  range : InRange p s.X
  rat : RationalDiv s.B
  d : Modification s.X R.Z
  overBase : d.f = s.π
  H : Divisor s.X
  pull : PullsTo d R.H H
  effective : 0 ≤ H
  floor : ∀ P, H P ≠ 0 → s.B P = 1
  reduced : ∀ P, Exceptional (Resolution.compose R.b d) P → s.B P = 1
  adjoint : ∃ E, GraphAdjoint (Resolution.compose R.b d) s.K s.B E

set_option maxHeartbeats 800000 in
theorem CoordinateGraph.missing (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (hd : InRange p X) (hw : IsAffine W.S) (R : CoordinateGraph a D F)
    (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (hfail : ¬FlipExists a K (S.divisor+B)) : Nonempty (MissingGraph R p) := by
  have hx := ha.2.1.1.2.1.1
  obtain ⟨G,L,Θ,_,hr,hgs,hplt,hplt',hk,hg,_,l,hl,t,ht⟩ := Completion.complete hp a hw S K B ha
  rw [sub_zero] at ht
  let B₀ := S.divisor+B+G
  have hB : RationalDiv B₀ := ratAdd (ratAdd (Session3.Zero.rat_prime S) ha.2.2.1) hr
  have hs : B₀ S = 1 := by simp [B₀,Prime.divisor,ha.2.2.2.1,hgs]
  obtain ⟨T⟩ := R.resolve hp ha hD {B₀} ∅ (by simp)
  obtain ⟨M,N,E,hdlt,hN,_,hpush,hE,_⟩ := T.adjoint ha.1 hplt.1 hB
    (Finset.mem_singleton_self _) hplt' hk hg ⟨l,t,hl,ht⟩
  obtain ⟨H,m,hH,hh,hm,hmp,he,hfloor⟩ := T.polarization ha hD hE hpush hs
  obtain ⟨A,hA,hA'⟩ := T.ample_exceptional ha hD
  let b := Resolution.compose a T.c
  have hf : QFactorial T.M := fun P hP => ⟨1,one_pos,by simpa using T.reg.integralCartier P hP⟩
  have heA (P) (hP : A P ≠ 0) : Exceptional b P := by
    apply (T.exceptional P).mp
    exact fun eq => hP (hA' ⟨_,eq⟩ P rfl)
  obtain ⟨n,hn,_⟩ := hdlt.1.2.1.2.1
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := graph_start hp b hw hf hdlt hN hE A hA heA hH
    (graph_free T.d R.b hw T.reg.normal R.normal R.ample hh) v hv.le
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hplt'.1.2.1.1 hx (m • S.divisor)
  have tr : GraphTrace b M g.G g.C H J :=
    ⟨⟨g.E,g.adjoint⟩,PushesTo.compose rfl hplt'.1.2.1.1 hx hJ hmp,g.scaling,he,
      fun P hp => (g.floors P).mpr (hfloor P hp),g.rat,g.rc⟩
  have hd' : InRange p T.M := ⟨hd.1,(dimensionOfModification T.c).trans_lt hd.2⟩
  obtain ⟨C,U,f,hU,hdU⟩ := graph_first hp input a ha hfail hd' b hf T.d R.b
    T.comm.symm R.normal R.ample hh hm hJ hv n hn (by unfold v;linarith) g tr
  obtain ⟨d,hπ⟩ := U.modification T.d rfl
  have hc : U.φ.a.f ≫ T.d.f = U.φ.b.f ≫ d.f := by rw [hπ];exact U.φ.overBase
  let c := Resolution.compose R.b d
  have hdiag : U.φ.a.f ≫ b.f = U.φ.b.f ≫ c.f := by
    change U.φ.a.f ≫ T.c.f ≫ a.f = U.φ.b.f ≫ d.f ≫ R.b.f
    rw [T.comm,← Category.assoc,hc,Category.assoc]
  obtain ⟨H',hpull,_⟩ := R.ample.1.pull R.normal d
  have htr := equal_pulls_graph U.φ T.d d hc T.reg.normal R.normal
    (realCartier R.ample.1) hh hpull
  obtain ⟨C',hC',_⟩ := transformUnique T.reg.normal U.φ g.C
  have tr' := GraphTrace.transform U.φ tr T.reg.normal c hdiag U.canonical U.boundary hC'
    (htr.transform T.reg.normal)
  obtain ⟨E',hE'⟩ := tr'.adjoint
  exact ⟨⟨U.stage,f,hdU,hU,d,hπ,H',hpull,tr'.effective,tr'.floors,hE'.reduced,E',hE'⟩⟩

end BCHM.Graphs
end
