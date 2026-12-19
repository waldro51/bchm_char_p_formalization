module
public import BCHM.Session2.PencilNumericalLine
import BCHM.Session2.FoundationsLift
import BCHM.Session2.Sections
import BCHM.Session1.BBDegree
import BCHM.Session1.EffectiveDegree
import BCHM.Session4.ExPullback
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A contracted curve on the old model lies on the negative floor.
Lift it inside the strict transform of that floor. Its image in the
base graph lies in a single affine chart and so must be a point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

theorem onFloor (hr : RankOne D.f.f) :
    ∃ E : Curve X, E.Vertical D.f.f ∧ E.f (genericPoint E.T.S) ∈ D.S.locus := by
  obtain ⟨E,he⟩ := vertical hr
  have hx := D.dlt.1.2.1.1
  have hs := realCartierOfFactorial D.factorial D.S.divisor
  have hneg := positive hx D.negative he
  rw [degreeNeg hx E hs] at hneg
  have hm : E.f (genericPoint E.T.S) ∈ support D.S.divisor := by
    by_contra hn
    exact (neg_pos.mp hneg).not_ge (effective_degree hx E hs (primeEffective _) hn)
  obtain ⟨P,hP,h⟩ := Set.mem_iUnion₂.mp hm
  have heq : D.S = P := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp hP) (by simp [Prime.divisor,hne])
  exact ⟨E,he,heq.symm ▸ h⟩

theorem liftFloor (hr : RankOne D.f.f) (S : Prime B.Y) (hs : B.r.f S.val = D.S.val)
    (U : B.V.S.Opens) (hu : IsAffineOpen U) (h : ∀ x ∈ S.locus, B.f.f x ∈ U) :
    ∃ E : Curve B.Y, E.Vertical B.f.f ∧
      ∃ x y : E.T.S, B.r.f (E.f x) ≠ B.r.f (E.f y) := by
  obtain ⟨F,_,hF⟩ := onFloor hr
  obtain ⟨R,j,hj,_,he⟩ := Foundations.pointClosure S.val
  have hp : ProjectiveOver (j ≫ B.r.f) :=
    ⟨IsProjectiveMorphism.comp hj.1 B.r.projective.1,
      by rw [Category.assoc,B.r.projective.2,hj.2]⟩
  have hmem : F.f (genericPoint F.T.S) ∈ Set.range (j ≫ B.r.f) := by
    have := isProper_of_isProjectiveMorphism _ hp.1
    refine closure_minimal ?_ (j ≫ B.r.f).isClosedMap.isClosed_range hF
    obtain ⟨x,hx⟩ := show S.val ∈ Set.range j from he.ge (subset_closure (Set.mem_singleton _))
    exact Set.singleton_subset_iff.mpr ⟨x,by rw [Scheme.Hom.comp_apply,hx,hs]⟩
  obtain ⟨A,g,_,hg,heq⟩ := Foundations.coverLiftAt _ hp F hmem
  obtain ⟨x,y,hxy⟩ := F.nonconstant
  obtain ⟨u,rfl⟩ := hg x
  obtain ⟨v,rfl⟩ := hg y
  have hne : B.r.f (j (A.f u)) ≠ B.r.f (j (A.f v)) := by
    change (g ≫ F.f) u ≠ (g ≫ F.f) v at hxy
    rw [heq] at hxy
    exact hxy
  let E : Curve B.Y := ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ j,
    by rw [Category.assoc,hj.2,A.overK],u,v,fun eq => hne (congrArg B.r.f eq)⟩
  refine ⟨E,?_,u,v,hne⟩
  have hh (x : E.T.S) : B.f.f (E.f x) ∈ U :=
    h _ (he.le (Set.mem_range_self (A.f x)))
  by_contra hn
  simp only [Curve.Vertical,not_forall] at hn
  obtain ⟨P,hP⟩ := outsideAffine (curveImage B.f E hn) U hu (hh _)
  exact hP (hh P.val)

end BCHM.Comparison.PencilNumerical
end
