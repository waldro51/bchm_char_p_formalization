module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.MarkedRank
import all BCHM.Session4.Divisorial
public import BCHM.Types.Directed
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y : Variety k}
    {s t : Stage U} {v : ℝ}

private theorem primeImage (a : Modification X Y) (E : Prime X) :
    a.f '' E.locus = closure ({a.f E.val} : Set Y.S) := by
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  rw [Prime.locus,← a.f.isClosedMap.closure_image_eq_of_continuous a.f.continuous,
    Set.image_singleton]

private theorem commonPrimeImage (w : Wall s t v) (E : Prime w.W)
    (P : Prime s.X) (Q : Prime t.X) (hp : w.a.f E.val = P.val)
    (hq : w.b.f E.val = Q.val) : w.f.f '' P.locus = w.g.f '' Q.locus := by
  rw [primeImage,primeImage,← hp,← hq,← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply]

/-- Through a flip or a divisorial wall the images agree if every lost
marked component has its image covered by the surviving marked components. -/
theorem markedImage (w : Wall s t v) {D : Divisor s.X} {G : Divisor t.X}
    (hd : SameTransform w.a w.b D G)
    (hlost : ∀ P ∈ D.support, Exceptional w.f P →
      ∃ Q ∈ D.support, ¬ Exceptional w.f Q ∧ w.f.f '' P.locus ⊆ w.f.f '' Q.locus) :
    w.f.f '' support D = w.g.f '' support G := by
  have lift (P : Prime s.X) (hp : P ∈ D.support) (he : ¬ Exceptional w.f P) :
      w.f.f '' P.locus ⊆ w.g.f '' support G := by
    obtain ⟨E,hE⟩ := (w.a.primeOver s.pair.1.2.1.1 P).exists
    have hg : Order.coheight (w.b.f E.val) = 1 := by
      apply Resolution.coheight_one w.g w.cg.2.1
      rw [← Scheme.Hom.comp_apply,← w.comm,Scheme.Hom.comp_apply,hE]
      exact not_not.mp he
    let Q : Prime t.X := ⟨_,hg⟩
    rw [commonPrimeImage w E P Q hE rfl]
    have hq : Q ∈ G.support := Finsupp.mem_support_iff.mpr
      (by rw [hd E P Q hE rfl]; exact Finsupp.mem_support_iff.mp hp)
    exact Set.image_mono (fun _ h => Set.mem_iUnion₂.mpr ⟨Q,hq,h⟩)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨P,hp,hxp⟩ := Set.mem_iUnion₂.mp hx
    by_cases he : Exceptional w.f P
    · obtain ⟨Q,hq,hQ,hcover⟩ := hlost P hp he
      exact lift Q hq hQ (hcover ⟨x,hxp,rfl⟩)
    exact lift P hp he ⟨x,hxp,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨Q,hq,hyq⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨E,hE⟩ := (w.b.primeOver t.pair.1.2.1.1 Q).exists
    have hf : Order.coheight (w.a.f E.val) = 1 := by
      apply Resolution.coheight_one w.f w.cf.2.1
      rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,hE]
      exact w.small Q
    let P : Prime s.X := ⟨_,hf⟩
    have hp : P ∈ D.support := Finsupp.mem_support_iff.mpr
      (by rw [← hd E P Q rfl hE]; exact Finsupp.mem_support_iff.mp hq)
    have hm : w.g.f y ∈ w.f.f '' P.locus := by
      rw [commonPrimeImage w E P Q rfl hE]
      exact ⟨y,hyq,rfl⟩
    exact Set.image_mono (show P.locus ⊆ support D from fun _ h =>
      Set.mem_iUnion₂.mpr ⟨P,hp,h⟩) hm

/-- The positive part of the signed error is disjoint in codimension one
from the marked union. If a marked divisor is lost, rank one therefore
makes the negative part relatively ample. -/
theorem markedErrorImage (w : Wall s t v) (hfac : ¬ Small w.f → QFactorial w.Z)
    (P N : Divisor s.X) (M : Divisor t.X)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hr : RationalDiv N)
    (hdis : ∀ E, N E ≠ 0 → P E = 0)
    (htr : SameTransform w.a w.b N M)
    (he : ∀ C : Curve s.X, C.Vertical w.f.f → degree C s.D = degree C (P-N)) :
    w.f.f '' support N = w.g.f '' support M := by
  apply markedImage w htr
  intro E hE hExc
  have hx := s.pair.1.2.1.1
  have hy := w.cf.2.1
  have hf := hfac (fun h => hExc (h E))
  have he' := exceptionalAntiAmple hx hy s.fac w.rank hExc
  obtain ⟨C,hc,_⟩ := negativeTest hx hy s.fac hExc
  have hp' := degreeOffExceptional hx hy s.fac hf w.rank hExc hp
    (hdis E (Finsupp.mem_support_iff.mp hE)) C hc
  obtain ⟨r,hpos,hmin⟩ := Geography.positiveDegree hx _ w.neg
  have hneg := hpos.trans_le (hmin C hc)
  rw [degreeNeg hx C (realCartierOfFactorial s.fac _),he C hc,
    degreeSub hx C (realCartierOfFactorial s.fac _) (realCartierOfFactorial s.fac _)] at hneg
  have ha := positiveRankOne (D := N) hx w.rank (realCartierOfFactorial s.fac _) C hc
    (by linarith)
  obtain ⟨Q,hq,hq',himage,_⟩ :=
    survivingPrime s.fac hx w.f w.cf w.rank E hExc he' N hn hr ha
  exact ⟨Q,hq,hq',himage⟩

end BCHM.Session4
end
