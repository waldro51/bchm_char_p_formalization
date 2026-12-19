module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Directed
public import BCHM.Session4.DirBirational
import BCHM.Session4.DirMovable
import BCHM.Session4.ExPullback
import BCHM.Session4.ExStepGeometry
import BCHM.Session5.Twists
import BCHM.Session5.DesNef
import BCHM.Session5.MovContractions
import BCHM.Session1.FrameRelations
import BCHM.Session3.Frames
import Mathlib.Tactic.Abel
public import BCHM.Session4.DirRestart
public import BCHM.BasePointFree
import BCHM.Session4.DirBox
import BCHM.Session4.ExKltComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session5.MovNef
import BCHM.Steps
import BCHM.Session4.Perturb
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session5.SteinBase
import BCHM.Session1.EffectiveDegree
import BCHM.GeographySteps
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import Mathlib.Tactic.Linarith

/-! Geometric and numerical data for a birational scaling step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k}
    {s : Stage U} {u : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem birational_step (hp : p.Prime) (hr : InScope p s.X)
    (hk : KltPair s.K s.B) (hn : Nef s.π (s.D+u • s.C))
    (f : Modification s.X Z) (hf : Contraction f.f) (hrank : RankOne f.f)
    (q : Z.S ⟶ U.S) (hq : ProjectiveOver q) (hl : f.f ≫ q = s.π)
    (ha : Ample f.f (-s.D)) (hdesc : ∃ H, Restricts f.f H (s.D+u • s.C)) :
    ∃ t : Stage U, Nonempty (Wall s t u) ∧ KltPair t.K t.B ∧ Nef t.π (t.D+u • t.C) := by
  exact birational_step_of_target hp hr hk hn f hf hrank q hq hl ha hdesc
    fun hs => (divisorialTarget hp hr s.K s.B s.pair s.fac f hf hrank ha hs).1

end BCHM.Scaling
end

/-! For a contraction lowering dimension a general fibre supplies a
curve escaping any fixed divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Scaling
open Session1 Session4
variable {k : Type u} [Field k] {X Y U : Variety k} {f : X.S ⟶ Y.S}

variable [IsAlgClosed k]

private theorem escape (hc : Contraction f) (hx : IsNormal X.S)
    (hd : topologicalKrullDim Y.S < topologicalKrullDim X.S) (D : Divisor X) :
    ∃ C : Curve X, C.Vertical f ∧ C.f (genericPoint C.T.S) ∉ support D := by
  have := finiteTypeStructure X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  have : Surjective f := ⟨hc.2.2.1⟩
  obtain ⟨O,ho,_,hi⟩ := Applications.spreadIrreducible f hc hx
  have hη : genericPoint X.S ∈ f ⁻¹ᵁ O := by
    change f (genericPoint X.S) ∈ O
    have hgen : f (genericPoint X.S) = genericPoint Y.S :=
      ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
    rwa [hgen]
  obtain ⟨x,⟨hxO,hxD⟩,hxc⟩ := nonempty_inter_closedPoints
    (Z := (f ⁻¹ᵁ O : Set X.S) ∩ (support D)ᶜ) ⟨_,hη,genericOutside D⟩
    (((f ⁻¹ᵁ O).isOpen.inter (supportClosed D).isOpen_compl).isLocallyClosed)
  have hsub : ¬ (f ⁻¹' {f x}) ⊆ ({x} : Set X.S) := by
    intro h
    obtain ⟨a,_⟩ := birational_of_finite hc hx _ ((Set.finite_singleton x).subset h)
    exact hd.ne (dimensionOfModification a).symm
  obtain ⟨z,hz,hzx⟩ := Set.not_subset.mp hsub
  have hclosed : IsClosed ({f x} : Set Y.S) := by
    rw [← Set.image_singleton]
    exact f.isClosedMap _ hxc
  have hc' := mem_closedPoints_iff.mp hxc
  obtain ⟨w,⟨hw,hwx⟩,hwc⟩ := nonempty_inter_closedPoints
    (Z := (f ⁻¹' {f x}) ∩ ({x} : Set X.S)ᶜ) ⟨z,hz,hzx⟩
    ((hclosed.preimage f.continuous).isLocallyClosed.inter hc'.isOpen_compl.isLocallyClosed)
  obtain ⟨C,⟨v,hv⟩,_,hvert⟩ := NV.verticalPair f hc.1 hxc hwc (fun h => hwx h.symm)
    hw (NV.irreducibleOverOpen f O hi _ hxO)
  refine ⟨C,hvert,fun h => hxD ?_⟩
  rw [← hv]
  exact ((genericPoint_specializes v).map C.f.continuous).mem_closed (supportClosed D) h

theorem no_big_fibre {s : Stage U} {f : s.X.S ⟶ Y.S}
    (hc : Contraction f) {q : Y.S ⟶ U.S} (hπ : f ≫ q = s.π)
    (hd : topologicalKrullDim Y.S < topologicalKrullDim s.X.S)
    (ha : Ample f (-s.D)) (hb : ∀ x : ℝ, 0 < x → Big s.π (s.D + x • s.C)) : False := by
  have hx := s.pair.1.2.1.1
  obtain ⟨ε,hε,hopen⟩ := ampleOpen f hc.1 hx _ _ ha (realCartierOfFactorial s.fac s.C)
  obtain ⟨x,hx₁,hx₂⟩ := exists_between hε
  let D := s.D+x • s.C
  have hneg : Ample f (-D) := by
    simpa only [D,neg_add,neg_smul] using hopen (-x) (by rwa [abs_neg,abs_of_pos hx₁])
  obtain ⟨A,hA,hAD⟩ := hb x hx₁
  obtain ⟨C,hv,he⟩ := escape hc hx hd (D-A)
  have hv' : C.Vertical s.π := by
    rw [← hπ]
    exact fun y z => congrArg q (hv y z)
  have hD := realCartierOfFactorial s.fac D
  have hdeg := effective_degree hx C (realSub hD (ampleReal hA)) (sub_nonneg.mpr hAD) he
  rw [degreeSub hx C hD (ampleReal hA)] at hdeg
  obtain ⟨b,hb,hb'⟩ := Geography.positiveDegree hx _ hA
  obtain ⟨c,hc,hc'⟩ := Geography.positiveDegree hx _ hneg
  have hcn := hc' C hv
  rw [degreeNeg hx C hD] at hcn
  linarith only [hb,hc,hcn,hb' C hv',hdeg]

end BCHM.Scaling
end
