module

public import BCHM.Session2.WallBounds
import BCHM.Session2.ChartBase
import BCHM.Session2.Uniform
import BCHM.Session2.FoundationsTests
import BCHM.Session2.FoundationsLift
import BCHM.Session2.AdjunctionBaseChange
import BCHM.Session2.ResolutionGraph
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExPullback
import BCHM.Session1.Restriction
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Lifting a curve in a labelled divisor to a marked comparison graph.
The degree on the lift is multiplied by the degree of the finite cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallCompare
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {Y Z U V F : Variety k} {L : Prime Y}
  {A : Divisor Y} {H : Divisor U} {ν : Normalization L U}

theorem restrictedDegree (hy : IsNormal Y.S) (h0 : A L = 0) (hr : Restriction ν.ι A H)
    (C : Curve U) (h : ∃ x y, (C.f ≫ ν.ι) x ≠ (C.f ≫ ν.ι) y) :
    degree C H = degree (⟨C.T,C.normal,C.dim,C.proper,C.f ≫ ν.ι,
      by rw [Category.assoc,ν.overK,C.overK],h⟩ : Curve Y) A := by
  let E : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ ν.ι,
    by rw [Category.assoc,ν.overK,C.overK],h⟩
  obtain ⟨m,hm,hc,hc',he⟩ := hr
  have hh : RestrictsCartier ν.ι (m • A) (m • H) := by
    refine ⟨hc,hc',1,1,?_,one_ne_zero,fun Q => ?_⟩
    · refine ⟨⟨(support A)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,?_,
        one_ne_zero,fun P hP => ?_⟩
      · rw [ν.generic]
        exact Refinement.primeOutside h0
      · have hz : A P = 0 := by_contra fun hx => hP (Graphs.support_of_coeff hx)
        simp [hz,ord]
    obtain ⟨t,s,ht,hs,hs0,hord⟩ := he Q
    exact ⟨t,s,ht,by simpa using hs,hs0,by simpa [nsmul_eq_mul] using hord⟩
  obtain ⟨B,hB⟩ := restrictCartier_exists hy (C.f ≫ ν.ι) hc
  change degree C H = degree E A
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hm : 0 < (m:ℝ)).ne'
  rw [← degree_smul ν.normal C (realOfIndex _ _ hm hc'),← degree_smul hy E (realOfIndex _ _ hm hc),
    Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
    degree_cartier ν.normal C (restrictCartierThrough hy hh hB),degree_cartier hy E hB]

theorem onPrime (hy : IsNormal Y.S) (h0 : A L = 0) (hr : Restriction ν.ι A H)
    (d : Modification F U) (hf : IsNormal F.S) {M : Divisor F} (hm : PullsTo d H M)
    (hn : ∀ C : Curve F, 0 ≤ degree C M)
    (C : Curve Y) (hc : Set.range (⇑C.f) ⊆ L.locus) : 0 ≤ degree C A := by
  have := ν.finite
  have hπ : ProjectiveOver (d.f ≫ ν.ι) :=
    ⟨IsProjectiveMorphism.comp d.projective.1 (Resolution.finiteProjective (X := Y) ν.ι),
      by rw [Category.assoc,ν.overK,d.projective.2]⟩
  have hmem : C.f (genericPoint C.T.S) ∈ Set.range (d.f ≫ ν.ι) := by
    have := isProper_of_isProjectiveMorphism _ hπ.1
    refine closure_minimal ?_ (d.f ≫ ν.ι).isClosedMap.isClosed_range (hc (Set.mem_range_self _))
    exact Set.singleton_subset_iff.mpr ⟨genericPoint F.S,by
      rw [Scheme.Hom.comp_apply,Adjunction.mapGeneric,ν.generic]⟩
  obtain ⟨E,g,hg,hs,he⟩ := Foundations.coverLiftAt _ hπ C hmem
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  have hne : (E.f ≫ d.f ≫ ν.ι) u ≠ (E.f ≫ d.f ≫ ν.ι) v := by rw [← he];exact hxy
  have hn' : ∃ x y, d.f (E.f x) ≠ d.f (E.f y) :=
    ⟨u,v,fun h => hne (congrArg ν.ι h)⟩
  let R := curveImage d E hn'
  have hne' : ∃ x y, (R.f ≫ ν.ι) x ≠ (R.f ≫ ν.ι) y := ⟨u,v,hne⟩
  let B : Curve Y := ⟨R.T,R.normal,R.dim,R.proper,R.f ≫ ν.ι,
    by rw [Category.assoc,ν.overK,R.overK],hne'⟩
  have hcomm : g ≫ C.f = B.f := by
    change g ≫ C.f = (E.f ≫ d.f) ≫ ν.ι
    rwa [Category.assoc]
  obtain ⟨m,hm',hA,hH,_⟩ := id hr
  have h := hn E
  rw [degreePullNonconstant d ν.normal hf E hn' (realOfIndex _ _ hm' hH) hm,
    restrictedDegree hy h0 hr R hne'] at h
  obtain ⟨r,e,hr',he',hd⟩ := Foundations.coverDegree (T := C.T) (R := E.T) g hs
  change 0 ≤ degree B A at h
  rw [degreeCover hy C B g hcomm r e he' hd A (realOfIndex _ _ hm' hA)] at h
  exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr hr')

end BCHM.Comparison.WallCompare
end
