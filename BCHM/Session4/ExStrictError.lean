module

public import BCHM.Session4.ExMovableFloor
public import BCHM.Session4.ExOrderBound
import BCHM.Session4.NonLocus
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Abel

/-!
The non-lc locus is the image of the negative error on a full floor
with nonpositive error. If the adjoint is movable, the error is
strictly negative at *every* prime centred there.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open ExceptionalSteps Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {K B : Divisor X}
    {a : Modification Y X} {p n : ℕ} [CharP k p]

theorem errorPrimeOfNonLocus (h : SubPair K B) (R : FullFloor a K B) (he : R.error ≤ 0)
    {x : X.S} (hc : x ∈ NonLocus K B) :
    ∃ Q : Prime Y, R.error Q < 0 ∧ x ∈ closure {a.f Q.val} := by
  have hy := R.dlt.1.2.1.1
  obtain ⟨v,d,hd,hn,hx⟩ := hc
  obtain ⟨W,r,s,hw,heq⟩ := commonModel h.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hp : PullsTo a (K+B) (R.L+(R.G-R.error)) := by
    rw [show R.L+(R.G-R.error) = R.D by unfold FullFloor.error; abel]
    exact R.pull
  have hL : SubPair R.L (R.G-R.error) :=
    ⟨hy,R.dlt.1.2.1.2.1,pullRCartier a h.1 hy h.2.2 hp⟩
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) heq hw K B R.L _
    h hL R.canonical hp F d).mpr (discrepancyOver h hd s hw F hF)
  have hs : r.f F.val ∈ support R.error := by
    by_contra hout
    let V : Y.S.Opens := ⟨(support R.error)ᶜ,(supportClosed _).isOpen_compl⟩
    obtain ⟨c,hc',hc₀⟩ := R.dlt.1.2.2 W hw r F
    apply hn.not_ge
    suffices hl : LogDiscrepancy r R.L R.G F d by
      rwa [←discrepancyUnique R.dlt.1.2.1 hw hc' hl]
    obtain ⟨N,hN,hpush,U,m,w,t,hu,hne,hEq,he'⟩ := hlog
    refine ⟨N,hN,hpush,U ⊓ V,m,w,t,⟨hu,hout⟩,hne,fun E hE => ?_,he'⟩
    have hz : R.error E = 0 := by
      by_contra h'
      exact hE.2 (Set.mem_iUnion₂.mpr ⟨E,Finsupp.mem_support_iff.mpr h',subset_closure rfl⟩)
    rw [← hEq E hE.1,Finsupp.add_apply,Finsupp.add_apply,Finsupp.sub_apply,hz,sub_zero]
  obtain ⟨Q,hQ,hxQ⟩ := Set.mem_iUnion₂.mp hs
  refine ⟨Q,(he Q).lt_of_ne (Finsupp.mem_support_iff.mp hQ),
    closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure hx⟩
  have hsp := (specializes_iff_mem_closure.mpr hxQ).map a.f.continuous
  have hv : a.f (r.f F.val) = v.center := by
    rw [← Scheme.Hom.comp_apply,heq,Scheme.Hom.comp_apply,hF]
    rfl
  rw [hv] at hsp
  exact hsp.mem_closure

theorem strictOnNonLocus (hp : p.Prime) (h : SubPair K B) (R : FullFloor a K B)
    (he : R.error ≤ 0) (hm : Movable a.f (R.L+R.G))
    (E : Prime Y) (hc : a.f E.val ∈ NonLocus K B) : R.error E < 0 := by
  have hy := R.dlt.1.2.1.1
  obtain ⟨Q,hQ,hc'⟩ := errorPrimeOfNonLocus h R he hc
  have hn : NumEq a.f (R.L+R.G+(-R.error)) 0 := by
    rw [NumEq,sub_zero,←sub_eq_add_neg,FullFloor.error,sub_sub_cancel]
    exact ⟨pullRCartier a h.1 hy h.2.2 R.pull,
      fun C hv => degreePullConstant a h.1 hy C hv h.2.2 R.pull⟩
  have hpos := negativeAlongCentre hp a h.1 hy R.fac hm (neg_nonneg.mpr he) hn hc'
    (by rw [Finsupp.neg_apply]; exact neg_pos.mpr hQ)
  rwa [Finsupp.neg_apply,neg_pos] at hpos

theorem strictFullFloorOfThrough (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B) (hf : QFactorial X) :
    ∃ (Y : Variety k) (a : Modification Y X) (R : FullFloor a K B),
      R.error ≤ 0 ∧ Movable a.f (R.L+R.G) ∧
      ∀ E : Prime Y, R.error E < 0 ↔ a.f E.val ∈ NonLocus K B := by
  obtain ⟨Y,a,R,he,hm⟩ := movableFullFloorOfThrough hp hr hd ih flip h hb hrat hf
  refine ⟨Y,a,R,he,hm,fun E => ⟨fun hE => ?_,strictOnNonLocus hp h R he hm E⟩⟩
  have hex := (fullCoefficients h R).1 E (Finsupp.mem_support_iff.mpr hE.ne)
  exact ⟨⟨Y,R.dlt.1.2.1.1,a,E⟩,R.error E,(fullCoefficients h R).2 E hex,hE,subset_closure rfl⟩

end BCHM.Session4.FullProgram
end
