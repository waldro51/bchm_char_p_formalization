module

public import BCHM.Types.Effective
public import BCHM.Types.Graphs
public import BCHM.Session4.ExRunBuild
import BCHM.Session4.ExFloorWall
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.ExComposeComparison
import BCHM.Session4.ExEffectiveSupport
import BCHM.Session4.DirRestart

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Filter
open scoped Classical Topology
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

/-- Wall construction and exclusion of infinite floor runs, restricted to
the fixed dimension of the starting stage. This also applies when the
ambient variety is not birational to the base. -/
structure FloorProgramInput (p : ℕ) (start : Stage U) : Prop where
  next : ∀ (s : Stage U), InRange p s.X →
    topologicalKrullDim s.X.S = topologicalKrullDim start.X.S →
    ∀ v : ℝ, 0 < v → LC s.K (s.B+v • s.C) →
    0 ≤ s.C → (∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B) →
    Nef s.π (s.D+v • s.C) → ¬ Nef s.π s.D →
    (∀ α, Extremal s.π α → α s.D < 0 → Graphs.SeesFloor s.B α) →
    ∃ (u : ℝ) (t : Stage U) (w : Wall s t u), 0 < u ∧ u ≤ v ∧ w.FloorNegative ∧
      Nef t.π (t.D+u • t.C)
  stop : ∀ (r : Run U), InRange p (r.s 0).X →
    topologicalKrullDim (r.s 0).X.S = topologicalKrullDim start.X.S →
    r.Controlled → ∀ u, Tendsto r.u atTop (𝓝 u) →
    Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) →
    AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) →
    ¬ ∀ i, (r.w i).FloorNegative

private structure FloorProgramState (start : Stage U) (M : Divisor start.X) (δ : ℝ) where
  φ : BirationalContraction start.π
  fac : QFactorial φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  C : Divisor φ.Y
  N : Divisor φ.Y
  pair : Dlt K B
  canonical : TransformsTo φ start.K K
  boundary : TransformsTo φ start.B B
  scaling : TransformsTo φ start.C C
  representative : TransformsTo φ M N
  comparison : Negative φ (start.D-δ • start.C) (K+B-δ • C)
  loss : ∀ E P, φ.a.f E.val = P.val → Exceptional φ.b E → 0 < M P
  N_eff : 0 ≤ N
  C_eff : 0 ≤ C
  numerical : NumEq φ.ρ (K+B-δ • C) N
  floor : ∀ P, N P ≠ 0 → B P = 1
  upper : ℝ
  positive : 0 < upper
  lc : LC K (B+upper • C)
  nef : Nef φ.ρ (K+B+upper • C)

private abbrev FloorProgramState.stage {start : Stage U} {M : Divisor start.X} {δ : ℝ}
    (S : FloorProgramState start M δ) : Stage U :=
  ⟨S.φ.Y,S.φ.ρ,S.φ.projective,S.fac,S.K,S.B,S.C,S.pair⟩

private theorem nextFloorProgramState {p : ℕ} {start : Stage U}
    (hr : InRange p start.X) (rules : FloorProgramInput p start)
    (hControl : ∃ ε : ℝ, 0 < ε ∧ ε • start.C ≤ Fraction start.B)
    {δ : ℝ} (hδ : 0 ≤ δ) {M : Divisor start.X} (S : FloorProgramState start M δ) (hn : ¬ Nef S.stage.π S.stage.D) :
    ∃ T : FloorProgramState start M δ, 0 < T.upper ∧ T.upper ≤ S.upper ∧
      ∃ w : Wall S.stage T.stage T.upper, w.FloorNegative := by
  have hx := start.pair.1.2.1.1
  have hy := S.φ.normal
  have hdim : topologicalKrullDim S.φ.Y.S = topologicalKrullDim start.X.S :=
    (dimensionOfModification S.φ.b).symm.trans (dimensionOfModification S.φ.a)
  have hRange : InRange p S.stage.X :=
    ⟨hr.1,by change topologicalKrullDim S.φ.Y.S < p; rw [hdim]; exact hr.2⟩
  have hReal := realCartierOfFactorial S.fac
  have hf (α : CurveClass S.stage.X) (hα : Extremal S.stage.π α) (hNeg : α S.stage.D < 0) :
      ∃ P, S.B P = 1 ∧ α P.divisor < 0 := by
    have hUp := Session1.cone_nonneg S.nef.1
      ((nefCurveCriterion _ S.φ.projective hy _ S.nef.1).mp S.nef) hα.1
    rw [Session1.cone_linear hy (hReal (S.K+S.B)) (hReal S.C) S.upper hα.1] at hUp
    have hSlope : 0 < α S.C := by
      by_contra! hSlope
      have hMul := mul_nonpos_of_nonneg_of_nonpos S.positive.le hSlope
      exact (not_lt_of_ge (hUp.trans (add_le_of_nonpos_right hMul))) hNeg
    have hRaw : α (S.K+S.B-δ • S.C) < 0 := by
      rw [sub_eq_add_neg, ← neg_smul,
        Session1.cone_linear hy (hReal (S.K+S.B)) (hReal S.C) (-δ) hα.1]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) hSlope.le)).trans_lt hNeg
    exact floorRayOfEffectiveSupport hy S.fac _ S.B S.N (hReal _) S.N_eff S.numerical S.floor α hα hRaw
  have hControl' : ∃ ε : ℝ, 0 < ε ∧ ε • S.C ≤ Fraction S.B := by
    obtain ⟨ε,hε,h⟩ := hControl
    refine ⟨ε,hε,fun Q => ?_⟩
    obtain ⟨E,hE⟩ := (S.φ.b.primeOver S.φ.normal Q).exists
    let P : Prime start.X := ⟨_,S.φ.noExtraction E (hE.symm ▸ Q.property)⟩
    rw [Finsupp.smul_apply,S.scaling E P Q rfl hE,Fraction,Finsupp.filter_apply,
      S.boundary E P Q rfl hE]
    simpa only [Finsupp.smul_apply,Fraction,Finsupp.filter_apply] using h P
  obtain ⟨v,t,w,hv,hvle,hw,ht⟩ :=
    rules.next S.stage hRange hdim S.upper S.positive S.lc S.C_eff hControl' S.nef hn hf
  let ψ := mapOfWall w
  have hDψ : TransformsTo ψ (S.K+S.B) t.D := by
    intro E P Q hP hQ
    change (t.K+t.B) Q = (S.K+S.B) P
    have hK : t.K Q = S.K P := transformsWallCanonical w E P Q hP hQ
    simp only [Finsupp.add_apply,hK,w.boundary E P Q hP hQ]
  have hx₀ : -δ < v := (neg_nonpos.mpr hδ).trans_lt hv
  have hnegψ : Negative ψ (S.K+S.B-δ • S.C) (t.D-δ • t.C) := by
    simpa only [sub_eq_add_neg,neg_smul] using negativeBelowWall w hv (-δ) hx₀
  have hAmpleRaw : Ample w.f.f (-(S.K+S.B-δ • S.C)) := by
    simpa only [sub_eq_add_neg,neg_smul] using antiAmpleBelowWall w hv (-δ) hx₀
  have htRaw : TransformsTo ψ (S.K+S.B-δ • S.C) (t.D-δ • t.C) := by
    intro E P Q he hq
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,hDψ E P Q he hq,w.scaling E P Q he hq]
  obtain ⟨N,hN,_⟩ := transformUnique hy ψ S.N
  have hN_eff := Directed.transform_nonneg ψ hN S.N_eff
  have hC_eff := Directed.transform_nonneg ψ w.scaling S.C_eff
  have hN_num := numericalStrictTransform ψ hy t.fac (hReal _)
    (hReal S.N) htRaw hN S.numerical
  have hN_floor (Q : Prime t.X) (hQ : N Q ≠ 0) : t.B Q = 1 := by
    obtain ⟨E,hE⟩ := (ψ.b.primeOver ψ.normal Q).exists
    let P : Prime S.stage.X := ⟨w.a.f E.val, ψ.noExtraction E (hE.symm ▸ Q.property)⟩
    rw [w.boundary E P Q rfl hE]
    exact S.floor P ((hN E P Q rfl hE) ▸ hQ)
  have hLc₀ : LC S.K (S.B+v • S.C) := lcLower S.lc (realCartierOfFactorial S.fac _)
    (add_nonneg S.pair.1.1 (smul_nonneg hv.le S.C_eff))
    (add_le_add_right (smul_le_smul_of_nonneg_right hvle S.C_eff) S.B)
  have hLc := upperLcAtWall w hv hLc₀
  obtain ⟨R,r,s,hR,hc⟩ := commonModel hy S.φ.b ψ.a
  let θ := composedContraction S.φ ψ r s hR hc
  have hTr {D : Divisor start.X} {G : Divisor S.φ.Y} {H : Divisor t.X}
      (hD : TransformsTo S.φ D G) (hG : TransformsTo ψ G H) : TransformsTo θ D H :=
    transformsComposed S.φ ψ r s hR hc hD hG
  have hAdj : TransformsTo S.φ (start.D-δ • start.C) (S.K+S.B-δ • S.C) := by
    intro E P Q hP hQ
    simp only [Stage.D,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
      S.canonical E P Q hP hQ,S.boundary E P Q hP hQ,S.scaling E P Q hP hQ]
  have hComparison : Negative θ (start.D-δ • start.C) (t.D-δ • t.C) :=
    negativeComposed S.φ ψ r s hR hc hx (realCartierOfFactorial start.fac _) hAdj htRaw S.comparison hnegψ
  have hLoss (E : Prime θ.W) (P : Prime start.X) (hP : θ.a.f E.val = P.val)
      (hExc : Exceptional θ.b E) : 0 < M P := by
    change S.φ.a.f (r.f E.val) = P.val at hP
    let I : Prime S.φ.W := ⟨r.f E.val, Resolution.coheight_one S.φ.a hx _ (hP.symm ▸ P.property)⟩
    by_cases hI : Exceptional S.φ.b I
    · exact S.loss I P hP hI
    · let Q : Prime S.stage.X := ⟨S.φ.b.f I.val, Classical.not_not.mp hI⟩
      have hQ : ψ.a.f (s.f E.val) = Q.val := (congrArg (fun f : R.S ⟶ S.stage.X.S => f E.val) hc).symm
      let J : Prime ψ.W := ⟨s.f E.val, Resolution.coheight_one ψ.a hy _ (hQ.symm ▸ Q.property)⟩
      have hJ : Exceptional w.f Q := by
        intro hF
        have he : w.f.f Q.val = w.g.f (w.b.f J.val) := by
          calc
            _ = w.f.f (w.a.f J.val) := congrArg w.f.f hQ.symm
            _ = _ := congrArg (fun f : w.W.S ⟶ w.Z.S => f J.val) w.comm
        exact hExc (Resolution.coheight_one w.g w.cg.2.1 _ (he ▸ hF))
      have hQpos := contractedPrimeInRepresentative w.f w.cf hy S.fac w.q w.left
        hAmpleRaw S.N_eff S.numerical Q hJ
      exact (S.representative I P Q hP rfl) ▸ hQpos
  let T : FloorProgramState start M δ := ⟨θ,t.fac,t.K,t.B,t.C,N,t.pair,
    hTr S.canonical (transformsWallCanonical w),hTr S.boundary w.boundary,
    hTr S.scaling w.scaling,hTr S.representative hN,hComparison,hLoss,hN_eff,hC_eff,
    hN_num,hN_floor,v,hv,hLc,ht⟩
  exact ⟨T,hv,hvle,w,hw⟩

private theorem finiteFloorProgram {p : ℕ} (start : Stage U)
    (hr : InRange p start.X) (rules : FloorProgramInput p start) (M : Divisor start.X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hNum : NumEq start.π (start.D-δ • start.C) M) (hFloor : ∀ P, M P ≠ 0 → start.B P = 1)
    (upper : ℝ) (hUpper : 0 < upper) (hNef : Nef start.π (start.D+upper • start.C))
    (hControl : 0 ≤ start.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • start.C ≤ Fraction start.B)
    (hLimit : ∀ u ∈ Set.Icc 0 upper,
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C)) :
    ∃ S : FloorProgramState start M δ, Nef S.stage.π S.stage.D := by
  have hx := start.pair.1.2.1.1
  let a := Modification.identity start.X
  let φ : BirationalContraction start.π :=
    ⟨start.X,hx,start.π,start.proj,start.X,hx,a,a,rfl,fun _ h => h⟩
  have ht (D : Divisor start.X) : TransformsTo φ D D := by
    intro E P Q hp hq
    have he : E.val = P.val := hp
    have hq' : E.val = Q.val := hq
    exact congrArg D (Subtype.ext (hq'.symm.trans he))
  have hD := realCartierOfFactorial start.fac (start.D-δ • start.C)
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hx a (start.D-δ • start.C) hD
  have hNoExc (E : Prime start.X) : ¬ Exceptional φ.b E := fun h => h E.property
  have hNeg : Negative φ (start.D-δ • start.C) (start.D-δ • start.C) :=
    ⟨⟨hD,fun E => ⟨A E,A E,hA E,hA E,le_rfl,fun _ => rfl⟩⟩,
      fun E _ h => (hNoExc E h).elim⟩
  let initial : FloorProgramState start M δ := ⟨φ,start.fac,start.K,start.B,start.C,M,start.pair,
    ht _,ht _,ht _,ht _,hNeg,fun E _ _ h => (hNoExc E h).elim,hM,hControl.1,hNum,hFloor,
    upper,hUpper,(hLimit upper ⟨hUpper.le,le_rfl⟩).1.1,hNef⟩
  by_contra hnone
  have next (S : FloorProgramState start M δ) : ∃ T : FloorProgramState start M δ,
      0 < T.upper ∧ T.upper ≤ S.upper ∧ ∃ w : Wall S.stage T.stage T.upper, w.FloorNegative := by
    apply nextFloorProgramState hr rules hControl.2 hδ S
    intro hNef'
    exact hnone ⟨S,hNef'⟩
  obtain ⟨r,u,hstart,hu₀,hu₁,hu,hneg⟩ := floorRunOfSuccessors
    (fun S : FloorProgramState start M δ => S.stage) (fun S => S.upper) next initial
  change r.s 0 = start at hstart
  have hctl : r.Controlled :=
    (congrArg (fun s : Stage U => 0 ≤ s.C ∧ ∃ e : ℝ, 0 < e ∧ e • s.C ≤ Fraction s.B)
      hstart).mpr hControl
  obtain ⟨hDlt,hFraction⟩ := hLimit u ⟨hu₀,hu₁⟩
  have hd := congrArg (fun s : Stage U => topologicalKrullDim s.X.S) hstart
  rw [← hstart] at hr hDlt hFraction
  exact rules.stop r hr hd hctl u hu hDlt hFraction hneg

/-- Termination with a fixed offset. The lower, unshifted adjoint supplies
both the floor-supported effective representative and the strict comparison. -/
theorem shiftedFloorProgramWith {p : ℕ} (start : Stage U)
    (hr : InRange p start.X) (rules : FloorProgramInput p start) (M : Divisor start.X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hNum : NumEq start.π (start.D-δ • start.C) M)
    (hFloor : ∀ P, M P ≠ 0 → start.B P = 1) (upper : ℝ) (hUpper : 0 < upper)
    (hNef : Nef start.π (start.D+upper • start.C))
    (hControl : 0 ≤ start.C ∧ ∃ ε : ℝ, 0 < ε ∧ ε • start.C ≤ Fraction start.B)
    (hLimit : ∀ u ∈ Set.Icc 0 upper,
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C)) :
    ∃ (φ : BirationalContraction start.π) (L G C N : Divisor φ.Y),
      QFactorial φ.Y ∧ Dlt L G ∧ TransformsTo φ start.K L ∧ TransformsTo φ start.B G ∧
      TransformsTo φ start.C C ∧ TransformsTo φ M N ∧ Nef φ.ρ (L+G) ∧
      Negative φ (start.D-δ • start.C) (L+G-δ • C) ∧
      (∀ E P, φ.a.f E.val = P.val → Exceptional φ.b E → 0 < M P) := by
  obtain ⟨S,hn⟩ := finiteFloorProgram start hr rules M δ hδ hM hNum hFloor upper hUpper hNef hControl hLimit
  exact ⟨S.φ,S.K,S.B,S.C,S.N,S.fac,S.pair,S.canonical,S.boundary,S.scaling,S.representative,hn,
    S.comparison,S.loss⟩

end BCHM.Session4
end
end
