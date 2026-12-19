module
public import BCHM.Session3.GenericSecond
public import BCHM.Session3.GenericPatch
public import BCHM.Session3.GenericEndpoint
import BCHM.Session3.GraphBoundary
import BCHM.Session3.GraphAmple
import BCHM.Session3.GStepsCompletion
import BCHM.Session3.GStepsIndexBoundary
import BCHM.Session3.GMainDirection
import BCHM.Session3.ZeroSlopes
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.Vertices
import Mathlib.Tactic.Linarith

/-! The first graph program for the generic scheme. The point of failure
may have positive-dimensional closure. We retain its whole fibre until
the first failed contraction, and then a point of that fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4 Session5 Discard Reduction
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
    {p n l : ℕ} [CharP k p] {a : Modification X W} {D : Prime W}
    {F : Finset X.F} {K B : Divisor X} {S : Prime X}

/-- A chart for the induction on the number of coefficient-one primes. -/
def FirstPatch (R : CoordinateGraph a D F) (E : SlopeEquations a D F)
    (f : W.S ⟶ U.S) (p : ℕ) : Prop :=
  ∃ (Y T : Variety k) (c : Modification Y T) (M G : Divisor Y),
    IsAffine T.S ∧ Data p c M G ∧ Nonempty (OverGenericPoint R E f c M G) ∧
    (∃ P : Prime Y, G P = 1) ∧ (∀ P : Prime Y, G P = 1 → Ample c.f (-P.divisor))

set_option maxHeartbeats 5000000 in
theorem CoordinateGraph.first_over (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (hd : InRange p X) (hw : IsAffine W.S)
    (R : CoordinateGraph a D F) (eqs : SlopeEquations a D F)
    (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hfU : f ≫ U.toSpec = W.toSpec)
    (hu : Regular U) (hdim : topologicalKrullDim U.S = l) (hi : LargerBases k n l)
    (hdX : topologicalKrullDim X.S = n)
    (z : W.S) (hzg : f z = genericPoint U.S) (hfail : FailsAt a K (S.divisor+B) z)
    (stop : FibreTermination R.b.f z p n) : FirstPatch R eqs f p := by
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
  have hn := (dimensionOfModification T.c).trans hdX
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := graph_start hp b hw hf hdlt hN hE A hA heA hH
    (graph_free T.d R.b hw T.reg.normal R.normal R.ample hh) v hv.le
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hplt'.1.2.1.1 hx (m • S.divisor)
  have tr : GraphTrace b M g.G g.C H J :=
    ⟨⟨g.E,g.adjoint⟩,PushesTo.compose rfl hplt'.1.2.1.1 hx hJ hmp,g.scaling,he,
      fun P hp => (g.floors P).mpr (hfloor P hp),g.rat,g.rc⟩
  have hd' : InRange p T.M := ⟨hd.1,(dimensionOfModification T.c).trans_lt hd.2⟩
  have hfrac : AmpleFraction T.d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over T.d R.b T.reg.normal hf
      (by rw [← T.comm];exact g.ample),g.small⟩
  obtain ⟨C,u,hC,hpos,hδ,hup,hupper⟩ := fractional_scaling_start T.d T.reg.normal M g.G
    g.pair.1.2.1.2.2 g.rat hfrac
  let s : Stage R.Z := ⟨T.M,T.d.f,T.d.projective,hf,M,g.G,C,g.pair⟩
  have hred (P : Prime s.X) (hP : s.B P ≠ 1) : Order.coheight (R.b.f (s.π P.val)) = 1 := by
    change Order.coheight ((T.d.f ≫ R.b.f) P.val) = 1
    rw [← T.comm]
    exact Classical.byContradiction fun h => hP (g.adjoint.reduced P h)
  have hret (P : Prime s.X) (hP : R.b.f (s.π P.val) = z) : s.B P = 1 := by
    by_contra h
    have hz : Order.coheight z = 1 := hP ▸ hred P h
    obtain ⟨O,ho,hiso⟩ := a.isoAtPrime ha.2.2.2.2.2.2.1.2.1 ⟨z,hz⟩
    exact hfail O ho (flip_on_iso a hx ha.1 _ _ O ⟨z,ho⟩ hiso)
  have hpull (P : Prime s.X) (hP : s.π P.val ∈ support R.H) : s.B P = 1 := by
    apply tr.floors P
    apply (Index.in_support _).mp
    rw [pull_support_eq R.normal T.reg.normal ⟨1,one_pos,by simpa using R.ample.1⟩
      R.effective hh]
    exact hP
  have hrc : RationalDiv C := ratOfQC ⟨1,one_pos,by simpa using hC.1⟩
  rcases unmarked_over (s := s) hp input R.b.projective (Resolution.surjective R.b z)
      g.rat hrc (g.adjoint.form T.reg.normal hf T.d.f) T.d rfl R.normal hd' hn u hup hupper
      hpos hδ hC hfrac hret stop with ⟨A,hA⟩ | ⟨A,Q,y,hy,hQ⟩
  · exact (g.no_nef_at hp input hf T.d R.b T.comm.symm R.normal R.ample hh
      (by unfold v;linarith) hv tr ha hm hJ hfail C A hA).elim
  have hrA : RationalDiv A.T.stage.B := by
    intro P
    obtain ⟨P',_,he',_⟩ := A.prime P
    rw [he']
    exact g.rat P'
  obtain ⟨J',hdata,hpatch,hfl,hanti⟩ := initial_over hp hzero eqs f hfU hu hdim hi z hzg
    s hpull hred A Q hrA y hQ hy
  exact ⟨_,_,J'.b,_,_,J'.affine,hdata,hpatch,hfl,hanti⟩

end BCHM.Graphs
end
