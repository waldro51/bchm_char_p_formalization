module

public import BCHM.Session4.InductionBound
public import BCHM.Quotient
public import BCHM.Session5.MovImage
import BCHM.Session5.MovTail
import BCHM.Session5.Avoid

/-! From a uniform lower bound on the late models to dimension drop. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}
attribute [local instance] Variety.scalars

section
variable [alg : IsAlgClosed k] [unc : Uncountable k]
include alg unc
variable {p : ℕ} [ch : CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
include ch hp hr

-- @supports nv:lem:moving
-- @proof moving:fixedSlope | 11063 | research
/-- The one-place tilt and the short ray contradiction give a single positive
lower slope for all late parameters at a very general point. -/
theorem uniformLateSlope (P : LimitProblem π ζ) (S : MovingSequence P)
    (h : ¬ NullFamily S.G) (hd : topologicalKrullDim U.S < topologicalKrullDim Z.S)
    (hπ : Function.Surjective π) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, VeryGeneral Z fun z => UniformSlope (S.G i) z c := by
  exact MovingPlace.commonTail S (MovingPlace.pointwise hp hr S h hd)

end

section
variable [IsAlgClosed k]
theorem familyOverImage [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime)
    (hr : InScope p X) (P : LimitProblem π ζ) (S : MovingSequence P) (h : ¬ Big ζ P.M) :
    NullFamily S.G := by
  obtain ⟨V,j,z,hj,hc,hz,hs⟩ := closedImage P.base
  let q := P.f ≫ z
  have hq : q ≫ j = π := by unfold q; rw [Category.assoc,hz,P.comp]
  let P' := P.onImage hj hz hq
  obtain ⟨R,hR⟩ := sequenceOnImage hj hz hq S
  apply hR
  by_contra hn
  apply h
  apply (bigOnImage hj hz P.base P.contraction.2.1).mpr
  have hu : Function.Surjective q := hs.comp P.contraction.2.2.1
  by_cases hd : topologicalKrullDim V.S < topologicalKrullDim Z.S
  · obtain ⟨c,hc,hs⟩ := uniformLateSlope hp hr P' R hn hd hu
    exact bigOfUniformSlope P' R c hc hs
  · have hn := noVerticalCurve P'.base hs (not_lt.mp hd)
    exact bigOfUniformSlope P' R 1 one_pos
      (Eventually.of_forall fun i => hn.imp fun _ h C hv hm => (h C hv hm).elim)

end

-- @proof nv:lem:moving | 10812 | frontier
/-- If the limiting base class is not big, vertical integral curves of
limiting degree zero occur on very general members of a covering family. -/
theorem coveringFamily [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (P : LimitProblem π ζ)
    (S : MovingSequence P) (h : ¬ Big ζ P.M) : NullFamily S.G := by
  exact familyOverImage hp hr P S h

-- @proof nv:quotient | 11752 | research
/-- For a nonbig limiting class the total-space quotient has dimension strictly
less than the initial base, since it contracts both general fibres and lifts
of null curves on the base. -/
theorem smallerQuotient [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (P : LimitProblem π ζ)
    (S : MovingSequence P) (h : ¬ Big ζ P.M) :
    ∃ Q : MapGraph π, NullQuotient S.total Q ∧
      topologicalKrullDim Q.Y.S < topologicalKrullDim Z.S := by
  have hh := horizontalNull P S (coveringFamily hp hr P S h)
  have hf : NullFamily S.total := by
    apply familyOfNullCurves P.projective P.normal
    intro hno
    obtain ⟨A, ha, hx⟩ := hh.inter hno
    obtain ⟨x, _, hc, hxa⟩ := NR.avoidClosed A ha ⊤ Set.univ_nonempty
    obtain ⟨⟨C, hm, _, hC⟩, hneg⟩ := hx x hc hxa
    exact hneg ⟨C, hm, hC⟩
  obtain ⟨Q, hq⟩ := nullReduction P.projective P.normal S.total hf
  refine ⟨Q, hq, strictDimension P Q hq.1 ?_ ?_⟩
  · apply ((verticalDegrees P S).inter hq.2.2.2).imp
    intro x hx C hm hv
    apply hx.2 C hm
    refine ⟨?_, fun _ => 0, hx.1 C hm hv, tendsto_const_nhds⟩
    intro y z
    rw [← P.comp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv y z]
  · apply (hh.inter hq.2.2.2).imp
    rintro x ⟨⟨C, hm, hv, hn⟩, hd⟩
    exact ⟨C, hm, hv, hd C hm hn⟩

end BCHM.NV
end
