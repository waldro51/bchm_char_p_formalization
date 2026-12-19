module

import BCHM.Session4.ExMarkedModification
import BCHM.Session4.ExComposeComparison
public import BCHM.Session4.ExFloorModification
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.ExFloorWall
import BCHM.Session4.DirRestart

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {p : ℕ} [CharP k p]

private structure ThresholdState (w : Modification W X) (K B : Divisor W) where
  φ : BirationalContraction w.f
  fac : QFactorial φ.Y
  L : Divisor φ.Y
  G : Divisor φ.Y
  A : Divisor φ.Y
  pair : Dlt L G
  canonical : TransformsTo φ K L
  boundary : TransformsTo φ B G
  negative : Negative φ (K+B) (L+G)
  effective : 0 ≤ A
  control : ∃ δ : ℝ, 0 < δ ∧ δ • A ≤ Fraction G
  upper : ℝ
  positive : 0 < upper
  lc : LC L (G+upper • A)
  nef : Nef φ.ρ (L+G+upper • A)

private abbrev ThresholdState.stage {w : Modification W X} {K B : Divisor W}
    (S : ThresholdState w K B) : Stage X :=
  ⟨S.φ.Y,S.φ.ρ,S.φ.projective,S.fac,S.L,S.G,S.A,S.pair⟩

private theorem thresholdRay {w : Modification W X} {K B : Divisor W}
    (hx : IsNormal X.S) (hf : QFactorial X)
    (he : ∀ P, Exceptional w P → B P = 1) (S : ThresholdState w K B)
    (α : CurveClass S.stage.X) (hα : Extremal S.stage.π α) :
    ∃ Q, S.G Q = 1 ∧ α Q.divisor < 0 := by
  let φ := S.φ
  let g := factorModification (composeModification φ.a w) φ.b φ.ρ φ.projective φ.overBase.symm
  obtain ⟨Q,hQ,hneg⟩ := ExceptionalSteps.negativeExceptionalPrime g hx φ.normal hf S.fac α hα
  obtain ⟨E,hEQ⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime W := ⟨φ.a.f E.val,φ.noExtraction E (hEQ.symm ▸ Q.property)⟩
  have hP : Exceptional w P := by
    unfold Exceptional
    rw [sameOriginalCentre w φ g rfl E P Q rfl hEQ]
    exact hQ
  exact ⟨Q,(S.boundary E P Q rfl hEQ).trans (he P hP),hneg⟩

set_option maxHeartbeats 1000000 in
private theorem nextThresholdState (next : MarkedWallInput (p := p) X) {w : Modification W X} {K B : Divisor W}
    (hin : InRange p W) (hx : IsNormal X.S) (hf : QFactorial X)
    (hB : Dlt K B) (he : ∀ P, Exceptional w P → B P = 1)
    (S : ThresholdState w K B) (hn : ¬ Nef S.stage.π S.stage.D) :
    ∃ T : ThresholdState w K B, 0 < T.upper ∧ T.upper ≤ S.upper ∧
      ∃ wall : Wall S.stage T.stage T.upper, wall.FloorNegative := by
  have hr : InRange p S.stage.X := ⟨hin.1,by
    change topologicalKrullDim S.φ.Y.S < p
    rw [← dimensionOfModification S.φ.b,dimensionOfModification S.φ.a]
    exact hin.2⟩
  have dim : topologicalKrullDim S.stage.X.S = topologicalKrullDim X.S := by
    change topologicalKrullDim S.φ.Y.S = _
    rw [← dimensionOfModification S.φ.b,dimensionOfModification S.φ.a,dimensionOfModification w]
  obtain ⟨v,t,wall,hv,hvle,hw,ht⟩ := next S.stage hr dim S.upper S.positive S.lc
    S.effective S.control S.nef hn (fun α hα _ => thresholdRay hx hf he S α hα)
  let ψ := mapOfWall wall
  obtain ⟨R,i,j,hR,hc⟩ := commonModel S.φ.normal S.φ.b ψ.a
  let θ := composedContraction S.φ ψ i j hR hc
  have hK := transformsWallCanonical wall
  have hA : TransformsTo S.φ (K+B) (S.L+S.G) := by
    intro E P Q hP hQ
    simp only [Finsupp.add_apply,S.canonical E P Q hP hQ,S.boundary E P Q hP hQ]
  have hA' : TransformsTo ψ (S.L+S.G) t.D := by
    intro E P Q hP hQ
    change (t.K+t.B) Q = (S.stage.K+S.stage.B) P
    rw [Finsupp.add_apply,Finsupp.add_apply,hK E P Q hP hQ,wall.boundary E P Q hP hQ]
  have hLc₀ : LC S.L (S.G+v • S.A) := lcLower S.lc (realCartierOfFactorial S.fac _)
    (add_nonneg S.pair.1.1 (smul_nonneg hv.le S.effective))
    (add_le_add_right (smul_le_smul_of_nonneg_right hvle S.effective) S.G)
  have hctrl : ∃ δ : ℝ, 0 < δ ∧ δ • t.C ≤ Fraction t.B := by
    obtain ⟨δ,hδ,hC⟩ := S.control
    refine ⟨δ,hδ,fun Q => ?_⟩
    obtain ⟨E,hE⟩ := (ψ.b.primeOver ψ.normal Q).exists
    let P : Prime S.stage.X := ⟨ψ.a.f E.val,ψ.noExtraction E (hE.symm ▸ Q.property)⟩
    rw [Finsupp.smul_apply,wall.scaling E P Q rfl hE,Fraction,Finsupp.filter_apply,
      wall.boundary E P Q rfl hE]
    simpa only [Finsupp.smul_apply,Fraction,Finsupp.filter_apply] using hC P
  let T : ThresholdState w K B := ⟨θ,t.fac,t.K,t.B,t.C,t.pair,
    transformsComposed S.φ ψ i j hR hc S.canonical hK,
    transformsComposed S.φ ψ i j hR hc S.boundary wall.boundary,
    negativeComposed S.φ ψ i j hR hc hB.1.2.1.1 hB.1.2.1.2.2 hA hA' S.negative
      (negativeAtWall wall hv),
    Directed.transform_nonneg ψ wall.scaling S.effective,hctrl,v,hv,upperLcAtWall wall hv hLc₀,ht⟩
  exact ⟨T,hv,hvle,wall,hw⟩

/-- On every model over a factorial base the exceptional locus supports
an anti-ample divisor. Its support stays in the floor, so all walls can
be taken using only the negative-floor contraction and flip theorems. -/
theorem dltNefOverBirationalWith (next : MarkedWallInput (p := p) X)
    (stop : FloorStopInput p X) (w : Modification W X)
    (hin : InRange p W) (hx : IsNormal X.S) (hf : QFactorial X)
    (hfac : QFactorial W) {K B H : Divisor W}
    (hB : Dlt K B) (he : ∀ P, Exceptional w P → B P = 1)
    (v : ℝ) (hv : 0 < v) (hH : 0 ≤ H)
    (hu : Nef w.f (K+B+v • H)) (ha : Ample w.f H)
    (hlimit : ∀ t ∈ Set.Icc 0 v, Dlt K (B+t • H) ∧ H ≤ Fraction (B+t • H)) :
    ∃ (φ : BirationalContraction w.f) (K' B' : Divisor φ.Y),
      QFactorial φ.Y ∧ Dlt K' B' ∧ Nef φ.ρ (K'+B') ∧
      TransformsTo φ K K' ∧ TransformsTo φ B B' ∧ Negative φ (K+B) (K'+B') := by
  have hw := hB.1.2.1.1
  let a := Modification.identity W
  let φ : BirationalContraction w.f := ⟨W,hw,w.f,w.projective,W,hw,a,a,rfl,fun _ h => h⟩
  have ht (D : Divisor W) : TransformsTo φ D D :=
    fun E P Q hP hQ => congrArg D (Subtype.ext (hQ.symm.trans hP))
  obtain ⟨M,hM,_,_⟩ := pullbackExists hw hw a (K+B) hB.1.2.1.2.2
  let start : ThresholdState w K B := ⟨φ,hfac,K,B,H,hB,ht K,ht B,
    ⟨⟨hB.1.2.1.2.2,fun E => ⟨M E,M E,hM E,hM E,le_rfl,fun _ => rfl⟩⟩,
     fun E _ h => (h E.property).elim⟩,
    hH,⟨1,one_pos,by simpa using (hlimit 0 ⟨le_rfl,hv.le⟩).2⟩,v,hv,(hlimit v ⟨hv.le,le_rfl⟩).1.1,hu⟩
  by_contra hnone
  have hlim : ∀ t ∈ Set.Icc 0 v, Dlt K (B+t • H) ∧ AmpleFraction w.f (B+t • H) :=
    fun t ht => ⟨(hlimit t ht).1,H,hH,ha,(hlimit t ht).2⟩
  have hctl : 0 ≤ H ∧ ∃ δ : ℝ, 0 < δ ∧ δ • H ≤ Fraction B :=
    ⟨hH,1,one_pos,by simpa using (hlimit 0 ⟨le_rfl,hv.le⟩).2⟩
  apply noFloorSuccessorsWith stop (fun S : ThresholdState w K B => S.stage)
    (fun S => S.upper) start hin (dimensionOfModification w) hctl hlim
  intro S
  apply nextThresholdState next hin hx hf hB he S
  exact fun hn => hnone ⟨S.φ,S.L,S.G,S.fac,S.pair,hn,S.canonical,S.boundary,S.negative⟩

/-- All wall and stopping inputs come from the lower program, except for
the single-prime flipping assertion at the dimension of the given model. -/
theorem dltNefOverBirationalOfThrough {n : ℕ} (hp : p.Prime)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (w : Modification W X)
    (hin : InRange p W) (hx : IsNormal X.S) (hf : QFactorial X)
    (hfac : QFactorial W) {K B H : Divisor W}
    (hB : Dlt K B) (he : ∀ P, Exceptional w P → B P = 1)
    (v : ℝ) (hv : 0 < v) (hH : 0 ≤ H)
    (hu : Nef w.f (K+B+v • H)) (ha : Ample w.f H)
    (hlimit : ∀ t ∈ Set.Icc 0 v, Dlt K (B+t • H) ∧ H ≤ Fraction (B+t • H)) :
    ∃ (φ : BirationalContraction w.f) (K' B' : Divisor φ.Y),
      QFactorial φ.Y ∧ Dlt K' B' ∧ Nef φ.ρ (K'+B') ∧
      TransformsTo φ K K' ∧ TransformsTo φ B B' ∧ Negative φ (K+B) (K'+B') := by
  exact dltNefOverBirationalWith (markedWallOfThrough hp hd ih flip)
    (floorStopOfThrough hp hd ih) w hin hx hf hfac hB he v hv hH hu ha hlimit

end BCHM.BPF
end
