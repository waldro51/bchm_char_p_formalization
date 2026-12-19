module

public import BCHM.Basic
public import BCHM.Adjunction
public import BCHM.Cone
public import BCHM.Directed
public import BCHM.Valuations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Finiteness.Defs
public import BCHM.GraphsSpread
public import BCHM.GraphsSteps
public import BCHM.Session3.GStepsContract
public import BCHM.Session3.GMainTransition
public import BCHM.Session3.GMainFan
public import BCHM.Session3.GMainSystems
import BCHM.Session3.GStepsFullRun
import BCHM.Session3.GStepsStopThrough
import BCHM.Session3.NegativeOpen
import BCHM.Session3.ExtraBase
import BCHM.Session3.OpenModel
import BCHM.Session4.FibreDimensions
public import BCHM.Types.Graphs
import BCHM.Session3.GMainThreshold
import BCHM.Session3.GMainDirection
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainTermination
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GMainEndpoint
import BCHM.Session3.GMainWall
import BCHM.Session3.ZeroCase
import BCHM.Session4.ExFloorWall
import BCHM.Session5.Vertices
import BCHM.Session3.ValRegular
import BCHM.Session3.ValPrime
import BCHM.Session3.ValShift
import BCHM.Session3.ValSaturation
import BCHM.Session3.ValValue
import BCHM.Session3.ValDiscrete
import BCHM.Session3.GMainGraph
public import BCHM.Session3.GMainLower
import BCHM.Session3.GStepsInductive
import BCHM.Session3.GMainGeneric
import BCHM.Session3.GMainDuality
import BCHM.Session3.GMainDifferent
import BCHM.Session3.GMainCrossing
import BCHM.Session3.FlipOpen
import BCHM.Session3.GStepsInversionEndpoint
import BCHM.Session4.ExDimension
import BCHM.Session3.GMainShrink
import BCHM.Session3.GStepsIndex
import BCHM.Session2.LocalTraceTest
import BCHM.Session5.PsefCharts
import BCHM.Session3.GStepsCenter
import BCHM.Session3.GStepsSigns
import BCHM.Session3.GStepsRows
import BCHM.Session3.GStepsTower
import BCHM.Session3.GStepsMarking
import BCHM.Session3.GStepsBalanced
import BCHM.Session1.PrincipalDegree
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import BCHM.Session3.GStepsProjection
import BCHM.Session3.SpreadRank
import BCHM.Session1.SystemsTwists
import BCHM.Session5.Twists
import BCHM.Session5.Principal
import BCHM.Session1.BBDegree
import BCHM.Session5.NoHorizontal
import BCHM.Session5.Relative
import BCHM.Bridge
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.ResolutionTransport
import BCHM.Session3.GStepsSupport
import BCHM.Session1.SystemsOrders
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.SpecificLimits.Basic
import BCHM.Session1.ChartClearing
import BCHM.Session1.Restriction
import BCHM.Session3.Frames
import BCHM.Session3.GStepsLate
import BCHM.Dilution
import BCHM.Session3.ValOrder
import BCHM.Session3.ValCanonical
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import BCHM.Session4.DirDimension
import BCHM.Session4.Rays
import BCHM.Session5.AmpleSums
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.Tactic.Positivity
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session1.FrameRelations
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius


/-! ## Contractions, linear systems and the graph argument (§§12–17)

We use normal models for divisor calculations. A closed subset of the target
is represented by its points and its numerical cone is taken in the ambient
space. A common-zero component is specified by its generic point. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-! ### Negative floor contractions and inversion -/

section
include alg ch

omit ch in
/-- After any fixed ample perturbation only finitely many negative extremal
rays negative on some floor component remain on the degree-one slice. -/
theorem finiteFloorRaysOfLength (len : LengthOn X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B H : Divisor X) (h : Dlt K B)
    (hH : Ample π H) :
    {α | Extremal π α ∧ SeesFloor B α ∧ α H = 1 ∧ α (K+B+H) < 0}.Finite := by
  have hx := h.1.2.1.1
  obtain ⟨n, hn, _⟩ := h.1.2.1.2.1
  have rc := realCartierOfFactorial hX
  have add (C : Curve X) : C.cls (K+B+H) = C.cls (K+B) + C.cls H := by
    simpa [Curve.cls, rc] using linearDegree hx C (K+B) H 1 (rc _) (rc _)
  have ha (α : CurveClass X) (hα : α ∈ Cone π) : α (K+B+H) = α (K+B) + α H := by
    have hclosed : IsClosed {β : CurveClass X | β (K+B+H) = β (K+B) + β H} :=
      isClosed_eq (continuous_apply _) ((continuous_apply (K+B)).add (continuous_apply H))
    refine closure_minimal (t := {β : CurveClass X | β (K+B+H) = β (K+B) + β H})
      ?_ hclosed hα
    rintro _ ⟨m, C, r, _, rfl⟩
    simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add,
      mul_add, Finset.sum_add_distrib]
  have fin := boundedCurveClasses π hπ hx H hH (2*((n:ℝ)-1))
  refine (fin.image (fun β => (β H)⁻¹ • β)).subset ?_
  rintro α ⟨he, hf, hs, hnD⟩
  rw [ha α he.1, hs] at hnD
  obtain ⟨C, hv, _, ⟨t, ht, ht'⟩, hpC, hbC⟩ :=
    len n hn hX π hπ K B h α he hf (by linarith)
  have evalC (D : Divisor X) : degree C D = t * α D := by
    simpa [Curve.cls, rc] using congrFun ht' D
  have ht0 : 0 < t := lt_of_le_of_ne ht (by intro e; rw [evalC, ← e, zero_mul] at hpC; linarith)
  refine ⟨C.cls, ⟨C, hv, rfl, ?_⟩, ?_⟩
  · rw [evalC, hs]
    rw [evalC] at hbC
    linarith [mul_neg_of_pos_of_neg ht0 hnD]
  · change (C.cls H)⁻¹ • C.cls = α
    rw [ht', Pi.smul_apply, hs, smul_eq_mul, mul_one, inv_smul_smul₀ ht0.ne']

-- Inside the induction use contractFloorOfThrough from GStepsContract.
-- FloorConclusions gives supportingDivisor, contractFloor, rankOneDescent
-- and exceptionalNext once the smaller-dimensional program is available.
omit ch in
private theorem rank_one_ray (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hX : QFactorial X) (hr : RankOne π) (A : Divisor X)
    (ha : Ample π A) :
    ∃ C : Curve X, C.Vertical π ∧ Extremal π C.cls ∧ ∀ β ∈ Cone π, OnRay C.cls β := by
  have rc := realCartierOfFactorial hX
  obtain ⟨H, _, hne, hspan⟩ := hr
  have hC : ∃ C : Curve X, C.Vertical π ∧ degree C H ≠ 0 := by
    by_contra! h
    exact hne ⟨rc _, fun C hv => by simpa using h C hv⟩
  obtain ⟨C, hv, hC⟩ := hC
  have hα := Session1.curve_mem hv
  have h0 : C.cls ≠ 0 := by
    intro he
    exact hC (by simpa [Curve.cls, rc] using congrFun he H)
  have hpos := (ampleConeCriterion π hπ hx A (rc _)).mp ha
  have hA := hpos _ hα h0
  have hmul (D : Divisor X) : ∃ t : ℝ, ∀ β ∈ Cone π, β D = t * β H := by
    obtain ⟨t, ht⟩ := hspan D (rc _)
    refine ⟨t, fun β hβ => ?_⟩
    have he := Session1.cone_eq (rc D) (rc (t • H))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) ht hv) hβ
    have hz := Session1.cone_linear hx (rc 0) (rc 0) 1 hβ
    simp at hz
    rw [he]
    simpa [hz] using Session1.cone_linear hx (rc 0) (rc H) t hβ
  have hall (β : CurveClass X) (hβ : β ∈ Cone π) : OnRay C.cls β := by
    have hle : 0 ≤ β A := by
      by_cases h : β = 0
      · simp [h]
      · exact (hpos _ hβ h).le
    refine ⟨β A / C.cls A, div_nonneg hle hA.le, ?_⟩
    funext D
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hA.ne']
    obtain ⟨t, ht⟩ := hmul D
    obtain ⟨s, hs⟩ := hmul A
    rw [ht β hβ, ht _ hα, hs β hβ, hs _ hα]
    ring
  exact ⟨C, hv, ⟨hα, h0, fun β hβ γ hγ _ => ⟨hall β hβ, hall γ hγ⟩⟩, hall⟩

omit ch in
theorem rankOneDescentOf (len : LengthOn X) (gen : GenerationOn X) (hX : QFactorial X)
    (a : Modification X W) (ha : Contraction a.f) (hr : RankOne a.f)
    (K B : Divisor X) (h : Dlt K B) (hn : Ample a.f (-(K+B)))
    (S : Prime X) (hs : B S = 1) (hS : Ample a.f (-S.divisor))
    (P : Divisor X) (hP : QCartier P) (hz : NumEq a.f P 0) : Descends a.f P := by
  have hx := h.1.2.1.1
  have rc := realCartierOfFactorial hX
  obtain ⟨C, hv, he, hall⟩ := rank_one_ray a.f a.projective hx hX hr _ hn
  have hneg (D : Divisor X) (hd : Ample a.f (-D)) : C.cls D < 0 := by
    have hp' := (ampleConeCriterion a.f a.projective hx (-D) (rc _)).mp hd _ he.1 he.2.1
    have hneg := Session1.degree_smul hx C (rc D) (-1)
    simpa [Curve.cls, rc, show degree C (-D) = -degree C D from by simpa using hneg] using hp'
  obtain ⟨Y, b, ρ, hρ, hpr, hb, _, hcurves, hdesc, -⟩ :=
    contractFloorOf len gen hX a.f a.projective K B h C.cls he ⟨S, hs, hneg _ hS⟩ (hneg _ hn)
  have hp' : C.cls P = 0 := by
    simpa [Curve.cls, rc] using hz.2 C hv
  obtain ⟨m, hm, ht⟩ := hdesc P hP hp'
  have hc (D : Curve X) : D.Vertical a.f ↔ D.Vertical b.f := by
    constructor
    · intro hD
      exact (hcurves D hD).mpr (hall D.cls (Session1.curve_mem hD))
    · intro hD x y
      rw [← hρ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hD]
  obtain ⟨i, hi, -⟩ := commonStein a b ha hb (𝟙 W.S) ρ (Modification.identity W).projective hpr
    ((Category.comp_id _).trans hρ.symm) hc
  rw [← hi] at ht
  exact ⟨m, hm, twist_before a.f i.hom ht⟩


end

omit alg in
private lemma vertical_pull (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (D : Divisor W) (hd : Cartier D) :
    ∃ G, PushesTo a G D ∧ ∀ C : Curve X, C.Vertical a.f → RestrictsCartier C.f G 0 := by
  have hrc : RCartier D := ⟨1, fun _ => 1, fun _ => D, fun _ => hd, by simp⟩
  obtain ⟨G, hG, -, hp⟩ := pullbackExists hw hx a D hrc
  have eqn (V : W.S.Opens) (f : W.F) (hf : f ≠ 0)
      (he : ∀ P : Prime W, P.val ∈ V → D P = (ord P f : ℝ)) :
      EquationOn G (a.f ⁻¹ᵁ V) (a.pull f) := by
    refine ⟨(map_ne_zero_iff a.pull a.pull.injective).mpr hf, ?_⟩
    intro P hP
    exact (pullbackCoeffUnique hw hx a P D hrc).unique (hG P)
      ⟨V, 1, fun _ => 1, fun _ => f, hP, fun _ => hf,
        fun Q hQ => by simp [he Q hQ], by simp⟩
  refine ⟨G, hp, fun C hv => ?_⟩
  obtain ⟨V, f, hxV, hf, he⟩ := hd (a.f (C.f (genericPoint C.T.S)))
  have hlocal (x : C.T.S) : LocalEquation G (C.f x) (a.pull f) := by
    refine ⟨_, ?_, eqn V f hf he⟩
    change a.f (C.f x) ∈ V
    rw [hv _ (genericPoint C.T.S)]
    exact hxV
  refine ⟨?_, ?_, a.pull f, 1, hlocal _, one_ne_zero, fun P => ?_⟩
  · intro x
    obtain ⟨U, t, hxU, ht, he'⟩ := hd (a.f x)
    exact ⟨_, _, hxU, eqn U t ht he'⟩
  · intro x
    exact ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord, Scheme.ord_one]⟩
  · refine ⟨a.pull f, 1, hlocal _, ⟨1, ?_, map_one _⟩, one_ne_zero, ?_⟩
    · rw [map_one, div_self (eqn V f hf he).1]
    · simp [ord, Scheme.ord_one]

include alg in
-- @proof pre:span | 5843 | hard
/-- Over a rationally factorial target, the exceptional primes on a normal
rationally factorial model form a basis of the relative divisor space. -/
theorem exceptionalBasis (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hX : QFactorial X) (hW : QFactorial W)
    {r : ℕ} (E : Fin r → Prime X) (hE : Enumerates a E) :
    Spanning a E ∧ ∀ t : Fin r → ℝ,
      NumEq a.f (∑ i, t i • (E i).divisor) 0 → ∀ i, t i = 0 := by
  have rX := realCartierOfFactorial hX
  have eval (t : Fin r → ℝ) (i : Fin r) :
      (∑ j, t j • (E j).divisor : Divisor X) (E i) = t i := by
    simp [Finset.sum_apply', Prime.divisor, Finsupp.single_apply, hE.1.eq_iff]
  have outside (t : Fin r → ℝ) (P : Prime X) (hP : P ∉ Set.range E) :
      (∑ j, t j • (E j).divisor : Divisor X) P = 0 := by
    have hne (j : Fin r) : E j ≠ P := fun hj => hP ⟨j, hj⟩
    simp [Finset.sum_apply', Prime.divisor, hne]
  constructor
  · intro D _
    obtain ⟨H, hH, -⟩ := pushforwardUnique a hw hx D
    obtain ⟨n, c, A, ha, e⟩ := realCartierOfFactorial hW H
    choose G hpush hres using fun i => vertical_pull a hx hw (A i) (ha i)
    let L := ∑ i, c i • G i
    have hL (P : Prime X) (hP : P ∉ Set.range E) : L P = D P := by
      have h1 := of_not_not ((hE.2 P).not.mp hP)
      let R : Prime W := ⟨a.f P.val, h1⟩
      rw [hH R P rfl, e, Finset.sum_apply']
      rw [Finset.sum_apply']
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Finsupp.smul_apply, hpush i R P rfl]
    let t := fun i => (D-L) (E i)
    have he : D - ∑ i, t i • (E i).divisor = L := by
      suffices e' : ∑ i, t i • (E i).divisor = D - L by rw [e', sub_sub_cancel]
      ext P
      by_cases hp : P ∈ Set.range E
      · obtain ⟨i, rfl⟩ := hp
        exact eval t i
      · rw [outside t P hp, Finsupp.sub_apply, hL P hp, sub_self]
    refine ⟨t, rX _, fun C hv => ?_⟩
    rw [he]
    have hr : Restricts C.f L 0 :=
      ⟨n, c, G, fun _ => 0, fun i => hres i C hv, rfl, by simp⟩
    simpa using (degreeRestriction C L (rX L) hx).2 _ hr
  · intro t ht i
    let G := ∑ j, t j • (E j).divisor
    have hpush : PushesTo a G 0 := by
      intro P R h
      exact outside t R (fun hr => (hE.2 R).mp hr (by rw [h]; exact P.property))
    have hzero (C : Curve X) (hv : C.Vertical a.f) : degree C G = 0 := by
      simpa [G] using ht.2 C hv
    have hnef : Nef a.f G :=
      (nefCurveCriterion a.f a.projective hx G (rX _)).mpr fun C hv => (hzero C hv).ge
    have hneg : Nef a.f (-G) := by
      apply (nefCurveCriterion a.f a.projective hx (-G) (rX _)).mpr
      intro C hv
      have h0 := linearDegree hx C 0 G (-1) (rX _) (rX _)
      have h1 := linearDegree hx C 0 0 1 (rX _) (rX _)
      simp [hzero C hv] at h0 h1
      linarith
    have hlo := negativity a hw hx G 0 hneg hpush le_rfl (E i)
    have hhi := negativity a hw hx (-G) 0 (by simpa using hnef)
      (fun P R h => by simp [hpush P R h]) le_rfl (E i)
    rw [← eval t i]
    exact le_antisymm (neg_nonneg.mp hhi) hlo

private theorem cone_sum {π : X.S ⟶ W.S} (hx : IsNormal X.S) (hX : QFactorial X)
    {α : CurveClass X} (hα : α ∈ Cone π) {r : ℕ} (D : Fin r → Divisor X) (u : Fin r → ℝ) :
    α (∑ i, u i • D i) = ∑ i, u i * α (D i) := by
  have rc := realCartierOfFactorial hX
  suffices h : ∀ s : Finset (Fin r), α (∑ i ∈ s, u i • D i) = ∑ i ∈ s, u i * α (D i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hz := Session1.cone_linear hx (rc 0) (rc 0) 1 hα
    simp at hz
    simpa using hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (u i * α (D i)),
      Session1.cone_linear hx (rc _) (rc _) _ hα, ih]

include alg in
-- @proof pre:exceptionalScale | 5849 | hard
/-- If the exceptional classes span, an ample scaling class can be chosen
with negative coordinates whose absolute values are rationally independent. -/
theorem scalingClass (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hX : QFactorial X) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (hs : Spanning a E) :
    ∃ h : Fin r → ℝ, Independent h ∧ (∀ i, 0 < h i) ∧
      Ample a.f (-∑ i, h i • (E i).divisor) := by
  have rc := realCartierOfFactorial hX
  obtain ⟨H, hH⟩ := ample_exists a.f a.projective hx hX
  let D (i : Fin r) := (E i).divisor
  let G (t : Fin r → ℝ) := ∑ i, t i • D i
  obtain ⟨t, ht⟩ := hs H (rc _)
  have heq {α} (hα : α ∈ Cone a.f) : α H = α (G t) :=
    Session1.cone_eq (rc H) (rc (G t)) (fun _ hv => Session1.degree_eq hx (rc _) (rc _) ht hv) hα
  choose M hM hb using fun i => Session1.coneBound a.f a.projective hx hH (D i)
  let V := {u : Fin r → ℝ | ∑ i, |u i - t i| * M i < 1}
  have ho : IsOpen V := isOpen_lt (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).abs.mul continuous_const) continuous_const
  obtain ⟨u, hu, hi⟩ := chooseIndependent 0 V ho ⟨t, by simp [V]⟩
  have ha : Ample a.f (G u) := by
    apply (ampleConeCriterion a.f a.projective hx _ (rc _)).mpr
    intro α hα hne
    have hpos := (ampleConeCriterion a.f a.projective hx H (rc _)).mp hH α hα hne
    have hlt : |α (G u) - α H| < α H := by
      conv_lhs =>
        rw [heq hα, cone_sum hx hX hα D u, cone_sum hx hX hα D t, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, |u i * α (D i) - t i * α (D i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |u i - t i| * M i * α H := Finset.sum_le_sum fun i _ => by
          rw [← sub_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb i α hα) (abs_nonneg _)
        _ < α H := by
          rw [← Finset.sum_mul]
          simpa using mul_lt_mul_of_pos_right (show ∑ i, |u i - t i| * M i < 1 from hu) hpos
    linarith [(abs_lt.mp hlt).1]
  have hnef : Nef a.f (G u) := by
    apply (nefCurveCriterion a.f a.projective hx _ (rc _)).mpr
    intro C hv
    have hc := Session1.curve_mem hv
    change 0 ≤ degree C (G u)
    by_cases hn : C.cls = 0
    · have hz := congrFun hn (G u)
      simpa [Curve.cls, rc] using hz.ge
    · simpa [Curve.cls, rc] using
        ((ampleConeCriterion a.f a.projective hx _ (rc _)).mp ha _ hc hn).le
  have hpush : PushesTo a (-(G u)) 0 := by
    intro P R h
    have hne (i : Fin r) : E i ≠ R :=
      fun he => ((hE.2 R).mp ⟨i,he⟩) (by rw [h]; exact P.property)
    simp [G, D, Prime.divisor, hne]
  have hneg := negativity a hw hx (-(G u)) 0 (by simpa using hnef) hpush le_rfl
  simp only [Pi.zero_apply, zero_sub] at hi
  refine ⟨fun i => -u i, hi, ?_, ?_⟩
  · intro i
    have hle : 0 ≤ -u i := by
      simpa [G, D, Finset.sum_apply', Prime.divisor, Finsupp.single_apply,
        hE.1.eq_iff] using hneg (E i)
    refine lt_of_le_of_ne hle ?_
    intro he
    have he' := hi (fun j => if j = i then 1 else 0) (by
      rw [Finset.sum_eq_single i]
      · rw [← he, mul_zero]
      · intro j _ hj
        simp [hj]
      · simp) i
    simp at he'
  · simpa only [neg_smul, Finset.sum_neg_distrib, neg_neg] using ha

private theorem independent_cross {r : ℕ} {h : Fin r → ℝ} (hi : Independent h)
    (v w : Fin r → ℚ) {a b : ℚ}
    (he : (a : ℝ) * (∑ i, (v i : ℝ) * h i) = (b : ℝ) * (∑ i, (w i : ℝ) * h i)) :
    ∀ i, a * v i = b * w i := by
  have hz : ∑ i, ((a * v i - b * w i : ℚ) : ℝ) * h i = 0 := by
    push_cast
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, he, sub_self]
  exact fun i => sub_eq_zero.mp (hi (fun i => a * v i - b * w i) hz i)

-- @proof pre:proportional | 5859 | standard
/-- Two rational intersection vectors satisfying the same nonzero wall
equation with independent scaling coordinates are proportional after
cross-multiplication by the adjoint degrees. -/
theorem wallProportional {r : ℕ} (h : Fin r → ℝ) (hi : Independent h)
    (a v w : Fin r → ℚ) (s : ℝ) (hs : s ≠ 0)
    (hv : ∑ i, ((a i : ℝ) - s * h i) * (v i : ℝ) = 0)
    (hw : ∑ i, ((a i : ℝ) - s * h i) * (w i : ℝ) = 0) :
    ∀ i, (∑ j, a j * w j) * v i = (∑ j, a j * v j) * w i := by
  have hv' : ((∑ j, a j * v j : ℚ) : ℝ) = s * (∑ i, (v i : ℝ) * h i) := by
    push_cast
    rw [Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← hv]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw' : ((∑ j, a j * w j : ℚ) : ℝ) = s * (∑ i, (w i : ℝ) * h i) := by
    push_cast
    rw [Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← hw]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply independent_cross hi v w
  rw [hv', hw']
  ring

omit alg in
private theorem face_constant {S : Set (CurveClass X)} (hc : IsCompact S)
    {α : CurveClass X} (hα : α ∈ S)
    (he : ∀ β ∈ S.extremePoints ℝ, β = α) :
    ∀ β ∈ S, β = α := by
  have hm (l : CurveClass X →L[ℝ] ℝ) : ∀ β ∈ S, l β ≤ l α := by
    have hl : IsExposed ℝ S {y ∈ S | ∀ z ∈ S, l z ≤ l y} := fun _ => ⟨l, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hc.exists_isMaxOn ⟨α, hα⟩ l.continuous.continuousOn
    obtain ⟨x, hx⟩ := (hl.isCompact hc).extremePoints_nonempty ⟨z, hz, hz'⟩
    have e := he x (hl.isExtreme.extremePoints_subset_extremePoints hx)
    rw [e] at hx
    exact hx.1.2
  intro β hβ
  funext D
  exact le_antisymm (hm (ContinuousLinearMap.proj D) β hβ)
    (neg_le_neg_iff.mp (show -β D ≤ -α D from hm (-(ContinuousLinearMap.proj D)) β hβ))

omit alg in
private theorem extreme_of_slice {π : X.S ⟶ W.S} {α : CurveClass X}
    (H : Divisor X) (hp : ∀ β ∈ Cone π, β ≠ 0 → 0 < β H)
    (h : α ∈ ({β ∈ Cone π | β H = 1} : Set (CurveClass X)).extremePoints ℝ) :
    Extremal π α := by
  let S := {β ∈ Cone π | β H = 1}
  have hh (β : CurveClass X) (h : β ∈ Cone π) (h0 : β ≠ 0) :
      (β H)⁻¹ • β ∈ S :=
    ⟨Session1.cone_scale h (inv_pos.mpr (hp β h h0)).le, inv_mul_cancel₀ (hp β h h0).ne'⟩
  obtain ⟨⟨hα, hαH⟩, he⟩ := mem_extremePoints.mp h
  refine ⟨hα, by intro h; simp [h] at hαH, ?_⟩
  intro β hβ γ hγ heq
  by_cases hβ0 : β = 0
  · rw [hβ0, zero_add] at heq
    exact ⟨⟨0, le_rfl, by simp [hβ0]⟩, ⟨1, zero_le_one, by simp [heq]⟩⟩
  by_cases hγ0 : γ = 0
  · rw [hγ0, add_zero] at heq
    exact ⟨⟨1, zero_le_one, by simp [heq]⟩, ⟨0, le_rfl, by simp [hγ0]⟩⟩
  have hb := hp _ hβ hβ0
  have hg := hp _ hγ hγ0
  have hsum : β H + γ H = 1 := (congrFun heq H).symm.trans hαH
  obtain ⟨eb, eg⟩ := he _ (hh _ hβ hβ0) _ (hh _ hγ hγ0)
    ⟨β H, γ H, hb, hg, hsum, by rw [smul_inv_smul₀ hb.ne', smul_inv_smul₀ hg.ne', ← heq]⟩
  exact ⟨⟨_, hb.le, by rw [← eb, smul_inv_smul₀ hb.ne']⟩,
    ⟨_, hg.le, by rw [← eg, smul_inv_smul₀ hg.ne']⟩⟩

include alg in
private theorem first_parameter {π : X.S ⟶ W.S} (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hX : QFactorial X) (D C : Divisor X) (s : ℝ) (hs : 0 < s)
    (hn : ¬Nef π D) (ha : Ample π (D+s • C)) :
    ∃ t : ℝ, 0 < t ∧ t < s ∧ Nef π (D+t • C) ∧
      ∃ α, Extremal π α ∧ α (D+t • C) = 0 ∧
      ((∀ β, Extremal π β → β (D+t • C) = 0 → OnRay α β) →
        ∀ β ∈ Cone π, β (D+t • C) = 0 ↔ OnRay α β) := by
  have rc := realCartierOfFactorial hX
  rw [nefCurveCriterion π hπ hx D (rc _)] at hn
  obtain ⟨Z, hv, hz⟩ : ∃ Z : Curve X, Z.Vertical π ∧ degree Z D < 0 := by
    by_contra! h
    exact hn h
  let A := D+s • C
  have hap := (ampleConeCriterion π hπ hx A (rc _)).mp ha
  obtain ⟨_, _, F, hF, _⟩ := ha
  let H := F 0
  obtain ⟨hc, hp⟩ := compactBase hx π hπ H (hF 0).2
  let S := {β ∈ Cone π | β H = 1}
  have hh (β : CurveClass X) (h : β ∈ Cone π) (h0 : β ≠ 0) :
      (β H)⁻¹ • β ∈ S :=
    ⟨Session1.cone_scale h (inv_pos.mpr (hp β h h0)).le, inv_mul_cancel₀ (hp β h h0).ne'⟩
  have hp' (β : CurveClass X) (h : β ∈ S) : 0 < β A :=
    hap β h.1 (by intro e; have := h.2; simp [e] at this)
  have hm := Session1.curve_mem hv
  have hn' : Z.cls D < 0 := by simpa [Curve.cls, rc] using hz
  have h0 : Z.cls ≠ 0 := by intro h; simp [h] at hn'
  have hZ := hh _ hm h0
  have hcts : ContinuousOn (fun β : CurveClass X => β D / β A) S :=
    (continuous_apply D).continuousOn.div (continuous_apply A).continuousOn
      (fun β hβ => (hp' β hβ).ne')
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn ⟨_, hZ⟩ hcts
  let μ := z D / z A
  have hμ : μ < 0 := (hmin hZ).trans_lt
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr (hp _ hm h0)) hn') (hp' _ hZ))
  have hden : 0 < 1-μ := sub_pos.mpr (hμ.trans zero_lt_one)
  let t := -μ * s / (1-μ)
  have ht : 0 < t := div_pos (mul_pos (neg_pos.mpr hμ) hs) hden
  have hts : t < s := (div_lt_iff₀ hden).mpr (by linarith)
  let L := D+t • C
  have hrel (β : CurveClass X) (h : β ∈ Cone π) :
      β L = (β D - μ * β A) / (1-μ) := by
    unfold L A
    rw [Session1.cone_linear hx (rc _) (rc _) t h, Session1.cone_linear hx (rc _) (rc _) s h]
    unfold t
    field_simp
    ring
  have hle (β : CurveClass X) (h : β ∈ S) : 0 ≤ β L := by
    rw [hrel _ h.1]
    exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (hp' β h)).mp (hmin h))) hden.le
  have hzL : z L = 0 := by
    rw [hrel _ hz.1, show μ * z A = z D from div_mul_cancel₀ _ (hp' _ hz).ne', sub_self, zero_div]
  have hnef : Nef π L := by
    apply (nefCurveCriterion π hπ hx L (rc _)).mpr
    intro Y hY
    have hhY := Session1.curve_mem hY
    suffices 0 ≤ Y.cls L by simpa [Curve.cls, rc] using this
    by_cases h0 : Y.cls = 0
    · simp [h0]
    exact nonneg_of_mul_nonneg_right (hle _ (hh _ hhY h0)) (inv_pos.mpr (hp _ hhY h0))
  let G := {β ∈ S | β L = 0}
  have heG : IsExposed ℝ S G := by
    intro _
    refine ⟨-(ContinuousLinearMap.proj L), ?_⟩
    ext β
    refine and_congr_right fun hβ => ?_
    change β L = 0 ↔ ∀ γ ∈ S, -γ L ≤ -β L
    exact ⟨fun h γ hγ => by rw [h]; exact neg_le_neg (hle γ hγ),
      fun h => le_antisymm ((neg_le_neg_iff.mp (h z hz)).trans_eq hzL) (hle _ hβ)⟩
  have hcg := heG.isCompact hc
  obtain ⟨α, hα⟩ := hcg.extremePoints_nonempty ⟨z, hz, hzL⟩
  have he {β : CurveClass X} (hb : β ∈ G.extremePoints ℝ) :=
    extreme_of_slice H hp (heG.isExtreme.extremePoints_subset_extremePoints hb)
  refine ⟨t, ht, hts, hnef, α, he hα, hα.1.2, ?_⟩
  intro hRay β hβ
  constructor
  · intro hb
    by_cases h0 : β = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    have huniq : ∀ γ ∈ G.extremePoints ℝ, γ = α := by
      intro γ hγ
      obtain ⟨r, _, hr⟩ := hRay γ (he hγ) hγ.1.2
      have h1 : r = 1 := by
        have heq : γ H = r * α H := congrFun hr H
        rw [hγ.1.1.2, hα.1.1.2, mul_one] at heq
        exact heq.symm
      rwa [h1, one_smul] at hr
    have heq := face_constant hcg hα.1 huniq _ (show (β H)⁻¹ • β ∈ G from
      ⟨hh β hβ h0, by simp [L, hb]⟩)
    exact ⟨β H, (hp _ hβ h0).le, by rw [← heq, smul_inv_smul₀ (hp _ hβ h0).ne']⟩
  · rintro ⟨r, _, rfl⟩
    change r * α L = 0
    rw [hα.1.2, mul_zero]

include alg in
/-- For an exceptional scaling program with a non-nef rational adjoint
and an ample upper class, the first nef parameter is strictly between the
endpoints. Its face is one negative floor ray. -/
theorem exceptionalWallOfLength (len : LengthOn X) (a : Modification X W)
    (hw : IsNormal W.S) (hX : QFactorial X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (h : Fin r → ℝ) (hi : Independent h) (hh : ∀ i, 0 < h i)
    (C : Divisor X) (hc : NumEq a.f C (-∑ i, h i • (E i).divisor))
    (ht : ¬ Nef a.f (K+B)) (s : ℝ) (hs' : 0 < s) (ha : Ample a.f (K+B+s • C)) :
    ∃ (t : ℝ) (α : CurveClass X), 0 < t ∧ t < s ∧ Extremal a.f α ∧
      SeesFloor B α ∧ α (K+B) < 0 ∧ Nef a.f (K+B+t • C) ∧
      ∀ β ∈ Cone a.f, β (K+B+t • C) = 0 ↔ OnRay α β := by
  have hx := hb.1.2.1.1
  have rc := realCartierOfFactorial hX
  let D := K+B
  let A := D+s • C
  let P (i : Fin r) := (E i).divisor
  obtain ⟨t, htp, hts, hnef, α, hα, hα0, hface⟩ :=
    first_parameter a.projective hx hX D C s hs' ht ha
  have hline (β : CurveClass X) (hβ : β ∈ Cone a.f) :
      β C = -(∑ i, h i * β (P i)) := by
    have heq := Session1.cone_eq (rc C) (rc (-∑ i, h i • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hc hv) hβ
    have h₁ := Session1.cone_linear hx (rc 0) (rc (∑ i, h i • P i)) (-1) hβ
    have hz := Session1.cone_linear hx (rc 0) (rc 0) 1 hβ
    simp at hz
    simpa [heq, hz, cone_sum hx hX hβ P h] using h₁
  have hneg (β : CurveClass X) (hβ : Extremal a.f β) (hβ0 : β (D+t • C) = 0) :
      β D < 0 ∧ SeesFloor B β := by
    have hp' := (ampleConeCriterion a.f a.projective hx A (rc _)).mp ha β hβ.1 hβ.2.1
    unfold A at hp'
    rw [Session1.cone_linear hx (rc _) (rc _) s hβ.1] at hp'
    rw [Session1.cone_linear hx (rc _) (rc _) t hβ.1] at hβ0
    have hC : 0 < β C := by
      by_contra! hn
      linarith [mul_le_mul_of_nonpos_right hts.le hn]
    refine ⟨by linarith [mul_pos htp hC], ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, β (P i) < 0 := by
      by_contra! hpos
      rw [hline β hβ.1] at hC
      exact hC.not_ge (neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hh i).le (hpos i)))
    exact ⟨E i, he i, hi⟩
  have hdata := hneg _ hα hα0
  refine ⟨t, α, htp, hts, hα, hdata.2, hdata.1, hnef, hface ?_⟩
  have hratD : RationalDiv D := Session5.ratAdd (Session5.ratOfCanonical hb.1.2.1.2.1) hr
  have hratP (i : Fin r) : RationalDiv (P i) := by
    intro Q
    by_cases h : E i = Q
    · exact ⟨1, by simp [P, Prime.divisor, h]⟩
    · exact ⟨0, by simp [P, Prime.divisor, h]⟩
  obtain ⟨n, hn, -⟩ := hb.1.2.1.2.1
  have data (β : CurveClass X) (hβ : Extremal a.f β) (hβ0 : β (D+t • C) = 0) :
      ∃ (u : ℝ) (d : ℚ) (v : Fin r → ℚ), 0 < u ∧ (d:ℝ) = u * β D ∧
        (∀ i, (v i:ℝ) = u * β (P i)) ∧ (d:ℝ) = t * (∑ i, (v i:ℝ) * h i) := by
    obtain ⟨hD, hfl⟩ := hneg _ hβ hβ0
    obtain ⟨Z, -, -, ⟨u, hu, e⟩, hneg', -⟩ :=
      len n hn hX a.f a.projective K B hb β hβ hfl hD
    have hdeg (L : Divisor X) : degree Z L = u * β L := by
      simpa [Curve.cls, rc] using congrFun e L
    have hu' : 0 < u := lt_of_le_of_ne hu (by
      intro e'
      rw [hdeg, ← e', zero_mul] at hneg'
      linarith)
    obtain ⟨d, hd⟩ := Session5.ratDegree hx hX hratD Z
    choose v hv using fun i => Session5.ratDegree hx hX (hratP i) Z
    refine ⟨u, d, v, hu', hd.symm.trans (hdeg D), fun i => (hv i).symm.trans (hdeg _), ?_⟩
    rw [Session1.cone_linear hx (rc _) (rc _) t hβ.1, hline β hβ.1] at hβ0
    have heq : β D = t * (∑ i, h i * β (P i)) := by linarith
    rw [← hd, hdeg, heq, mul_left_comm, Finset.mul_sum _ _ u]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← hv i, hdeg]; ring
  intro β hβ hβ0
  obtain ⟨u, d, v, hu, hd, hv, he⟩ := data _ hα hα0
  obtain ⟨w, e, z, hw', he', hz, hz'⟩ := data _ hβ hβ0
  have cross := independent_cross hi v z (a := e) (b := d) (by rw [he, hz']; ring)
  have eq (i : Fin r) : β (P i) * α D = α (P i) * β D := by
    have q := congrArg (fun x : ℚ => (x:ℝ)) (cross i)
    simp only [Rat.cast_mul, he', hv, hd, hz] at q
    apply mul_left_cancel₀ (mul_ne_zero hu.ne' hw'.ne')
    linarith
  refine ⟨β D / α D, div_nonneg_of_nonpos (hneg _ hβ hβ0).1.le hdata.1.le, ?_⟩
  funext L
  obtain ⟨b, hb⟩ := hs L (rc _)
  have eval (γ : CurveClass X) (hg : γ ∈ Cone a.f) : γ L = ∑ i, b i * γ (P i) :=
    (Session1.cone_eq (rc L) (rc (∑ i, b i • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hb hv) hg).trans (cone_sum hx hX hg P b)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hdata.1.ne,
    eval _ hβ.1, eval _ hα.1, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, eq]; ring

open Session4 in
include alg ch in
-- The positive-sign input is used in the same total dimension.
-- On the normalized floor, the connectedness conclusion comes from
-- the strictly smaller-dimensional program.
private theorem exceptional_endpoint_of_opposite (hp : p.Prime) (hd : InRange p X)
    {m : ℕ} (hX : topologicalKrullDim X.S = m) (ih : Through.{u} p (m-1))
    (a : Modification X W) (hw : IsNormal W.S) (hx : Regular X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B)
    (htwo : ∀ (Y T : Variety k), topologicalKrullDim Y.S = topologicalKrullDim X.S → InRange p Y → 3 ≤ topologicalKrullDim Y.S →
      ∀ d : Comparison.TwoFloors Y T, RankOne d.f.f → 0 < d.ρ → Comparison.HasFlip d) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  have hf : QFactorial X := fun D hD => ⟨1,one_pos,by simpa using hx.integralCartier D hD⟩
  apply endpoint_of_exceptional_steps hp
    (fun {_} r e hr => no_fractional_of_through hp ih r hr (e.trans hX)) hd a hf K B hb hr E hE he hs ha
  rintro ⟨Y,π,hπ,hY,L,G,H,hpair⟩ hdy hdata hrat hH v hv hnef hn
  change ∃ b : Modification Y W, b.f = π ∧ ∃ (m : ℕ) (F : Fin m → Prime Y),
    Enumerates b F ∧ Spanning b F ∧ ∀ i, G (F i) = 1 at hdata
  obtain ⟨b,hb',m,F,hF,hspan,hfloor⟩ := hdata
  subst π
  have hbase := (dimensionOfModification b).trans (dimensionOfModification a).symm
  have hYdim := hbase.trans hX
  have len : LengthOn Y := fun {_} j => lengthOn_of_through hp hdy hYdim ih j
  have gen : GenerationOn Y := fun {_} h => generationOn_of_through hp hdy hYdim ih h
  let s : Stage W := ⟨Y,b.f,hπ,hY,L,G,H,hpair⟩
  have hy := hpair.1.2.1.1
  have hD := Session5.ratAdd (Session5.ratOfCanonical hpair.1.2.1.2.1) hrat
  obtain ⟨n,hn',_⟩ := hpair.1.2.1.2.1
  have short (α) (hα : Extremal b.f α) (ha : α (L+G) < 0)
      (hj : ∃ i, α (F i).divisor < 0) :
      ∃ Z : Curve Y, OnRay α Z.cls ∧ 0 < -degree Z (L+G) ∧
        -degree Z (L+G) ≤ 2*((n:ℝ)-1) := by
    obtain ⟨j,hj⟩ := hj
    obtain ⟨Z,_,_,hz,hneg,hbd⟩ := len n hn' hY b.f hπ L G hpair α hα
      ⟨F j,hfloor j,hj⟩ ha
    exact ⟨Z,hz,hneg,hbd⟩
  obtain ⟨u,α,hu,huv,hwall,hα,hneg,hj,heq⟩ := rational_exceptional_threshold b hy hY (L+G) H
    (Session5.qcOfRat hY hD) (Session5.qcOfRat hY hH) v hv hnef hn F _
    (exceptional_ray b hy hw hY F hF hspan) short
  obtain ⟨Z,hz,hdeg,_⟩ := short α hα hneg hj
  obtain ⟨j,hj⟩ := hj
  have hflo : SeesFloor G α := ⟨F j,hfloor j,hj⟩
  obtain ⟨A,_,hA,_,_,hsupp⟩ := supportingDivisorOfThrough hp hdy hY hYdim ih b.f hπ L G hpair α hα hflo hneg
  obtain ⟨T,f,q,he,hq,hc,hR,hcurves,hdesc,hfac⟩ :=
    contractFloorOf len gen hY b.f hπ L G hpair α hα hflo hneg
  obtain ⟨hDneg,⟨i,hi⟩,hpos⟩ := exceptional_signs b hy hw hY F hF hspan
    (L+G) α hα hneg j hj A hA hsupp f q he hc.2.1 hcurves
  have hflip : Small f → FlipExists f L G := by
    intro hsmall
    obtain ⟨l,hl⟩ := hpos hsmall
    exact Session3.Zero.opposite_dimension hp hdy f hY hsmall hc hR L G hpair hDneg hrat (F i) (F l)
      (hfloor i) hi (hfloor l) hl
      (rankOneDescentOf len gen hY f hc hR L G hpair hDneg (F i) (hfloor i) hi)
      (fun Y' T' eq => htwo Y' T' (eq.trans hbase))
  obtain ⟨R,hR',hpull⟩ := descended_wall_class f hy hc.2.1
    (hdesc _ (rational_wall_class hy hY hD hH α heq Z hz hdeg) heq)
  obtain ⟨t,w,hneg',hnext⟩ := Session4.completeFloorWall (s := s) (u := u) hwall
    f hc hR q hq he hDneg hflip hfac R hR' hpull (F i) (hfloor i) hi
  exact ⟨u,Session4.mapOfWall w,t.K,t.B,t.C,t.fac,t.pair,hu,huv,
    Session4.transformsWallCanonical w,w.boundary,w.scaling,Session4.negativeAtWall w hu,
    hnext,w,hneg'⟩

include alg ch in
theorem exceptional_endpoint_of_fan (hp : p.Prime) (hd : InRange p X) (a : Modification X W)
    (hw : IsNormal W.S) (hx : Regular X) (K B : Divisor X)
    (hb : Dlt K B) (hr : RationalDiv B) {r : ℕ} (E : Fin r → Prime X)
    (hE : Enumerates a E) (he : ∀ i, B (E i) = 1) (hs : Spanning a E)
    (ha : AmpleFraction a.f B) {n : ℕ} (hX : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (fan : ∀ ρ : ℚ, 0 < ρ → Session3.Zero.SingleFan k p n ρ) :
    ∃ (φ : BirationalContraction a.f) (L G : Divisor φ.Y), QFactorial φ.Y ∧
      TransformsTo φ K L ∧ TransformsTo φ B G ∧ Dlt L G ∧
      Negative φ (K+B) (L+G) ∧ Nef φ.ρ (L+G) := by
  apply exceptional_endpoint_of_opposite hp hd hX ih a hw hx K B hb hr E hE he hs ha
  intro Y T heq hdy h3 d hR hpos
  exact Session3.Zero.Fan.opposite_of_fan hp hdy h3 (heq.trans hX) ih d hR hpos.le
    (fun hz => (hpos.ne' hz).elim) (fan d.ρ hpos)


def LcNearInput (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop :=
  ∀ {X : Variety k} (e : topologicalKrullDim X.S = δ) (hd : InRange p X) (hX : QFactorial X)
    (S : Prime X) (K B : Divisor X) (h : Plt K S.divisor) (he : 0 ≤ B)
    (hr : RationalDiv B) (hs : B S = 0) (N : PrimeNormalization S)
    (L Θ : Divisor N.T) (ha : IsDifferent N K B L Θ) (hk : KltPair L Θ),
    Along K (S.divisor+B) S.locus false

theorem LcNearInput.atDim {p : ℕ} {δ δ' : WithBot ℕ∞} (h : LcNearInput k p δ)
    (e : δ' = δ) : LcNearInput k p δ' := e.symm ▸ h

include alg ch in
theorem lc_of_comparison (hp : p.Prime) {δ : WithBot ℕ∞} (couple : Comparisons k p δ)
    (h3 : 3 ≤ δ) : LcNearInput k p δ := by
  intro X e hd hX S K B h he hr hs N L Θ ha hk
  refine Inversion.lcNear_of_exceptional hp hd hX h he hr hs ha hk ?_ saturatedSupport
  intro Y a hn hy hf K' G hdlt hrat r E hE he' ha'
  have hdy : InRange p Y := ⟨hd.1,by rw [Session4.dimensionOfModification a]; exact hd.2⟩
  have hspan := (exceptionalBasis a hdlt.1.2.1.1 hn hf hX E hE).1
  obtain ⟨n,hn'⟩ := Session4.dimensionNatural X
  have hδ := e.symm.trans hn'
  obtain ⟨φ,L',G',hfac,hL,hG,hdlt',_,hne⟩ :=
    exceptional_endpoint_of_opposite hp hdy ((Session4.dimensionOfModification a).trans hn')
      (couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3))
      a hn hy K' G hdlt hrat E hE he' hspan ha'
      (fun Z T eq => couple.positive Z T
        (eq.trans ((Session4.dimensionOfModification a).trans e)))
  exact ⟨φ,L',G',hfac,hL,hG,hdlt',hne⟩

/-! ### The order estimate (§13) -/

section
include alg ch

-- @proof budget:2 | 5987 | research
/-- The different of an effective rational boundary along a unit prime is
effective whenever the total adjoint is rational Cartier, even without
log canonicity or rational factoriality. -/
theorem effectiveDifferent (hp : p.Prime) (hx : IsNormal X.S) (S : Prime X)
    (K B : Divisor X) (hk : IsCanonical K) (he : 0 ≤ B) (hr : RationalDiv B)
    (hS : B S = 0) (hc : QCartier (K + S.divisor + B)) (N : PrimeNormalization S) :
    ∃ L Θ, IsDifferent N K B L Θ ∧ 0 ≤ Θ := by
  exact different_effective hp hx S K B hk he hS hc N

-- @proof budget:graphExistence | 6115 | hard
/-- The normalized graph separates the free part from the fixed divisor,
whose support is the inverse image of the common zero set. -/
theorem buildGraph (hp : p.Prime) (hx : IsNormal X.S) (G : Divisor X)
    (V : Set X.F) (h : LinearSystem G V) :
    ∃ (T : Variety k) (g : Modification T X) (D : Divisor T),
      GraphModel G V g D ∧ support D = g.f ⁻¹' BaseSet G V ∧
      ∀ E : Prime T, SystemOrder G V g E (D E) := by
  exact normalized_system_graph hx G V h

end

section
variable (A B : Type u) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/-- Project onto the ground field and clear one denominator for all the
generators of the finite module. -/
private theorem finiteFunctional [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B)) :
    ∃ ψ : B →ₗ[A] A, ψ 1 ≠ 0 := by
  let i := algebraMap A (FractionRing A)
  let j := algebraMap B (FractionRing B)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hij : Function.Injective (j.comp (algebraMap A B)) := hj.comp hinj
  let ι : FractionRing A →+* FractionRing B := IsFractionRing.lift hij
  let : Algebra (FractionRing A) (FractionRing B) := ι.toAlgebra
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (FractionRing A)
    (one_ne_zero : (1 : FractionRing B) ≠ 0)
  let f : B →ₗ[A] FractionRing A := {
    toFun b := φ (j b)
    map_add' b c := by rw [map_add, map_add]
    map_smul' a b := by
      have he : j (algebraMap A B a) = ι (i a) :=
        (IsFractionRing.lift_algebraMap hij a).symm
      have hm : j (a • b) = i a • j b := by
        rw [Algebra.smul_def, map_mul, he, Algebra.smul_def]
        rfl
      rw [hm, map_smul]
      exact (Algebra.smul_def _ _).symm }
  obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) S f
  let F : B →ₗ[A] FractionRing A := d.val • f
  have hf (b : B) : ∃ a, i a = F b := by
    have hb : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
    change IsLocalization.IsInteger A (F b)
    induction hb using Submodule.span_induction with
    | mem x hx => exact hd x hx
    | zero => rw [map_zero]; exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [map_add]; exact IsLocalization.isInteger_add hx hy
    | smul a x _ hx => rw [map_smul]; exact IsLocalization.isInteger_smul hx
  choose g hg using hf
  let ψ : B →ₗ[A] A := {
    toFun := g
    map_add' x y := hi (by rw [hg, map_add, map_add, hg, hg])
    map_smul' a x := hi (by
      change i (g (a • x)) = i (a * g x)
      rw [hg, map_smul, map_mul, hg, Algebra.smul_def]) }
  refine ⟨ψ, fun he => ?_⟩
  have h : i 0 = i d.val := by
    change g 1 = 0 at he
    rw [← he, hg]
    change d.val • φ (j 1) = _
    rw [map_one, hφ, Algebra.smul_def, mul_one]
  exact nonZeroDivisors.ne_zero d.property (hi h).symm

end

section
variable {k : Type u} [Field k] {σ : Type}
open MvPolynomial

private theorem coordinateFunctional {V : Type u} [AddCommGroup V] [Module k V]
    {x : V} (hx : x ≠ 0) : ∃ P : V →+ k, P x = 1 ∧ ∀ (a : k) (b : V), P (a • b) = a * P b := by
  obtain ⟨P,hP⟩ := Module.Projective.exists_dual_eq_one k hx
  exact ⟨P.toAddMonoidHom,hP,fun a b => P.map_smul a b⟩

/-- Extract coefficients with exponents in one residue class modulo q.
The coefficient-field functional uses no perfection assumption. -/
private theorem rootProjection (p : ℕ) [Fact p.Prime] [CharP k p]
    (b : MvPolynomial σ k) (hb : b ≠ 0) :
    ∃ (e : ℕ) (T : MvPolynomial σ k →+ MvPolynomial σ k), T b = 1 ∧
      ∀ f g, T (f ^ (p ^ e) * g) = f * T g := by
  have hp : p.Prime := Fact.out
  let e := b.totalDegree
  let q := p ^ e
  have he : b.totalDegree < q := Nat.lt_pow_self hp.one_lt
  have hq : 0 < q := pow_pos hp.pos _
  obtain ⟨m,hm⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hb)
  have hm' (j : σ) : m j < q :=
    ((le_degreeOf_of_mem_support j hm).trans (degreeOf_le_totalDegree b j)).trans_lt he
  have coeffproj : ∃ P : k →+ k, P (b.coeff m) = 1 ∧
      ∀ x y : k, P (x^q * y) = x * P y := by
    let : Module k k := Module.compHom k (iterateFrobenius k p e)
    exact coordinateFunctional (k := k) (mem_support_iff.mp hm)
  obtain ⟨P,hP,hP'⟩ := coeffproj
  let shift (d : σ →₀ ℕ) := m + q • d
  have inj : Function.Injective shift := by
    intro i j hij
    ext a
    have h' := congrArg (fun d : σ →₀ ℕ => d a) hij
    simp only [shift, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h'
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h')
  let T : MvPolynomial σ k →+ MvPolynomial σ k := {
    toFun g := ⟨Finsupp.mapRange P (map_zero P) (Finsupp.comapDomain shift g.coeff inj.injOn)⟩
    map_zero' := by
      apply MvPolynomial.ext
      intro d
      change P ((0 : MvPolynomial σ k).coeff (shift d)) = _
      simp
    map_add' g h := by
      apply MvPolynomial.ext
      intro d
      change P ((g+h).coeff (shift d)) = P (g.coeff (shift d)) + P (h.coeff (shift d))
      simp }
  have ht (g : MvPolynomial σ k) (d) : (T g).coeff d = P (g.coeff (shift d)) := rfl
  refine ⟨e, T, ?_, ?_⟩
  · apply MvPolynomial.ext
    intro d
    rw [ht, coeff_one]
    by_cases h : d = 0
    · simpa [h, shift] using hP
    have hv : b.coeff (shift d) = 0 := by
      by_contra h'
      have hz := mem_support_iff.mpr h'
      apply h
      ext j
      have hlt : shift d j < q :=
        ((le_degreeOf_of_mem_support j hz).trans (degreeOf_le_totalDegree b j)).trans_lt he
      simp only [shift, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hlt
      by_contra h0
      have hj : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr h0
      exact hlt.not_ge ((Nat.le_mul_of_pos_right q hj).trans (Nat.le_add_left _ _))
    rw [hv, map_zero, ite_eq_right (Ne.symm h)]
  · intro f g
    induction f using MvPolynomial.induction_on' with
    | add a b ha hb =>
      have hadd : (a+b)^(p^e) = a^(p^e) + b^(p^e) := map_add (iterateFrobenius _ p e) a b
      rw [hadd, add_mul, map_add, ha, hb, add_mul]
    | monomial r a =>
      apply MvPolynomial.ext
      intro d
      rw [monomial_pow, ht]
      by_cases h : r ≤ d
      · obtain ⟨z,rfl⟩ := exists_add_of_le h
        have hh : shift (r+z) = q • r + shift z := by
          unfold shift
          rw [smul_add, add_left_comm]
        rw [hh, coeff_monomial_mul, coeff_monomial_mul, ht]
        exact hP' a _
      · have hh : ¬q • r ≤ shift d := by
          intro hh
          apply h
          intro j
          by_contra! hlt
          have hle := Nat.mul_le_mul_left q (Nat.succ_le_iff.mpr hlt)
          rw [Nat.mul_succ] at hle
          have hz := hh j
          simp only [shift, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hz
          exact (hm' j).not_ge (by omega)
        rw [coeff_monomial_mul', coeff_monomial_mul', ite_eq_right hh, ite_eq_right h, map_zero]

private theorem finiteSplitting (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra (MvPolynomial σ k) R]
    [Module.Finite (MvPolynomial σ k) R]
    (hinj : Function.Injective (algebraMap (MvPolynomial σ k) R)) :
    ∃ ψ : R →ₗ[MvPolynomial σ k] MvPolynomial σ k, ψ 1 = 1 := by
  have : CharP (MvPolynomial σ k) p := charP_of_injective_ringHom (C_injective σ k) p
  have : CharP R p := charP_of_injective_algebraMap hinj p
  obtain ⟨F,hF⟩ := finiteFunctional _ _ hinj
  obtain ⟨e,T,hT,hT'⟩ := rootProjection p _ hF
  let ψ : R →ₗ[MvPolynomial σ k] MvPolynomial σ k := {
    toFun x := T (F ((iterateFrobenius R p e) x))
    map_add' x y := by rw [map_add, map_add, map_add]
    map_smul' a x := by
      rw [iterateFrobenius_def, Algebra.smul_def, mul_pow, ← map_pow,
        ← Algebra.smul_def, map_smul, smul_eq_mul, hT']
      rfl }
  refine ⟨ψ, ?_⟩
  change T (F ((iterateFrobenius R p e) 1)) = 1
  rwa [map_one]

end

section
open MvPolynomial
variable {k : Type u} [Field k] {σ : Type}

private theorem projectMonomial (d : σ →₀ ℕ) (a : k) (i : ℕ) (g : MvPolynomial σ k) :
    homogeneousComponent (d.degree+i) (monomial d a * g) =
      monomial d a * homogeneousComponent i g := by
  apply MvPolynomial.ext
  intro m
  by_cases h : d ≤ m
  · obtain ⟨z,rfl⟩ := exists_add_of_le h
    rw [coeff_homogeneousComponent, coeff_monomial_mul, coeff_monomial_mul,
      coeff_homogeneousComponent, map_add]
    by_cases he : z.degree = i <;> simp [he]
  · rw [coeff_homogeneousComponent, coeff_monomial_mul', coeff_monomial_mul', ite_eq_right h, ite_eq_right h]
    simp

/-- Restrict the homogeneous degree-i component of a splitting to each
summand in degree i, then extend additively. -/
private theorem gradedPolynomialSplit (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra (MvPolynomial σ k) R]
    [Module.Finite (MvPolynomial σ k) R]
    (hinj : Function.Injective (algebraMap (MvPolynomial σ k) R))
    (H : ℕ → AddSubgroup R) (h1 : 1 ∈ H 0)
    (hm : ∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a*b ∈ H (i+j))
    (ha : ∀ i (a : MvPolynomial σ k), a.IsHomogeneous i → algebraMap _ R a ∈ H i)
    (hd : ∀ b : R, ∃! f : ℕ →₀ R, (∀ i, f i ∈ H i) ∧ f.sum (fun _ z => z) = b) :
    ∃ φ : R →ₗ[MvPolynomial σ k] MvPolynomial σ k, φ 1 = 1 ∧
      ∀ i, ∀ b ∈ H i, (φ b).IsHomogeneous i := by
  obtain ⟨ψ,hψ⟩ := finiteSplitting p R hinj
  choose f hf using fun x => (hd x).exists
  have hadd (x y : R) : f (x+y) = f x + f y := by
    refine (hd _).unique (hf _) ⟨fun i => (H i).add_mem ((hf x).1 i) ((hf y).1 i), ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), (hf x).2, (hf y).2]
  have hh (i : ℕ) (x : R) (hx : x ∈ H i) : f x = Finsupp.single i x := by
    refine (hd _).unique (hf _) ⟨?_, Finsupp.sum_single_index rfl⟩
    intro j
    by_cases h : i = j
    · simpa [← h] using hx
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact (H j).zero_mem
  let F : R →+ MvPolynomial σ k := {
    toFun x := (f x).sum fun i b => homogeneousComponent i (ψ b)
    map_zero' := by rw [hh 0 _ (H _).zero_mem, Finsupp.single_zero, Finsupp.sum_zero_index]
    map_add' x y := by
      rw [hadd, Finsupp.sum_add_index' (fun i => by simp) (fun i a b => by simp)] }
  have hF (i : ℕ) (x : R) (hx : x ∈ H i) : F x = homogeneousComponent i (ψ x) := by
    change (f x).sum (fun j b => homogeneousComponent j (ψ b)) = _
    rw [hh i x hx, Finsupp.sum_single_index (by simp)]
  have linear (r : MvPolynomial σ k) (x : R) : F (r • x) = r • F x := by
    induction r using MvPolynomial.induction_on' with
    | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
    | monomial d a =>
      have h (i : ℕ) (x : R) (hx : x ∈ H i) :
          F (monomial d a • x) = monomial d a • F x := by
        have hmx : monomial d a • x ∈ H (d.degree+i) := by
          rw [Algebra.smul_def]
          exact hm _ _ _ (ha _ _ (isHomogeneous_monomial a rfl)) _ hx
        rw [hF _ _ hmx, hF _ _ hx, map_smul, smul_eq_mul, smul_eq_mul, projectMonomial]
      have hx := (hf x).2
      rw [Finsupp.sum] at hx
      calc
        _ = F (monomial d a • ∑ j ∈ (f x).support, f x j) := by rw [hx]
        _ = monomial d a • F (∑ j ∈ (f x).support, f x j) := by
          rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => h i _ ((hf x).1 i)
        _ = _ := by rw [hx]
  let φ : R →ₗ[MvPolynomial σ k] MvPolynomial σ k :=
    { F with map_smul' := linear }
  refine ⟨φ, ?_, fun i b hb => ?_⟩
  · change F 1 = 1
    rw [hF _ _ h1, hψ]
    simp
  · change (F b).IsHomogeneous i
    rw [hF i _ hb]
    exact homogeneousComponent_isHomogeneous i _

end

include ch in
-- @proof budget:retraction | 6072 | hard
/-- In positive characteristic a finite graded domain extension of a
polynomial ring splits by a degree-zero map. Under finite duality for the
projection this is a nonzero section of the dualizing sheaf twisted by
s plus one hyperplanes. The coefficient field may be imperfect. -/
theorem gradedRetraction (hp : p.Prime) (s : ℕ) (R : Type u) [CommRing R] [IsDomain R]
    [Algebra (Coordinates k s) R] [Module.Finite (Coordinates k s) R]
    (hinj : Function.Injective (algebraMap (Coordinates k s) R))
    (H : ℕ → AddSubgroup R) (hh : SectionGrading (k := k) s R H) :
    ∃ φ : R →ₗ[Coordinates k s] Coordinates k s, φ 1 = 1 ∧
      ∀ i, ∀ b ∈ H i, (φ b).IsHomogeneous i := by
  have : Fact p.Prime := ⟨hp⟩
  exact gradedPolynomialSplit p R hinj H hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
open MvPolynomial

/-- The product of the Nth powers does not belong to the ideal of the
(N+1)st powers, even allowing integral multipliers. -/
private theorem monomial_nonmembership (p : ℕ) [Fact p.Prime] [CharP k p]
    {σ : Type} [Fintype σ] (x : σ → L) (hx : AlgebraicIndependent k x)
    (g : σ → L) (hg : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (g i)) (N : ℕ) :
    (∏ i, x i ^ N) ≠ ∑ i, x i ^ (N+1) * g i := by
  intro he
  let A := MvPolynomial σ k
  let ι : A →+* L := (aeval x).toRingHom
  letI : Algebra A L := ι.toAlgebra
  have hi : Function.Injective (algebraMap A L) :=
    algebraicIndependent_iff_injective_aeval.mp hx
  have hm (i : σ) : algebraMap A L (X i) = x i := aeval_X x i
  let B := Algebra.adjoin A (Set.range g)
  have hfin : Module.Finite A B := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) ?_
    rintro _ ⟨i,rfl⟩
    exact (hx.aevalEquiv.toRingEquiv.isIntegral_iff rfl _).mpr (hg i)
  have hinj : Function.Injective (algebraMap A B) := fun _ _ h =>
    hi (congrArg (fun z : B => (z:L)) h)
  obtain ⟨ψ,hψ⟩ := finiteSplitting p B hinj
  let b : σ → B := fun i => ⟨g i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have eq : (∏ i, (X i : A) ^ N) • (1:B) = ∑ i, (X i : A) ^ (N+1) • b i := by
    apply Subtype.ext
    change B.val ((∏ i, (X i : A)^N) • (1:B)) =
      B.val (∑ i, (X i : A)^(N+1) • b i)
    have hc (t : A) (y : B) : B.val (t • y) = algebraMap A L t * B.val y := by
      rw [map_smul,Algebra.smul_def]
    simp only [map_sum,hc,map_one,map_prod,map_pow,hm,mul_one]
    exact he
  have e := congrArg ψ eq
  simp only [map_smul, hψ, map_sum, smul_eq_mul, mul_one] at e
  let d : σ →₀ ℕ := Finsupp.indicator Finset.univ (fun _ _ => N)
  have t := congrArg (fun f : MvPolynomial σ k => f.coeff d) e
  simp only [coeff_prod_X_pow,coeff_sum] at t
  have ht (i : σ) : ((X i : A)^(N+1) * ψ (b i)).coeff d = 0 := by
    rw [X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
    intro h
    have hh := h i
    simp [d,Finsupp.indicator_apply] at hh
  have hd : d = Finsupp.indicator Finset.univ (fun _ _ => N) := rfl
  rw [if_pos hd,Finset.sum_eq_zero (fun i _ => ht i)] at t
  exact one_ne_zero t

end

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {X : Variety k}

/-- A valuation ring containing the degree-one sections contains every
homogeneous global section. Apply properness to the restricted valuation
of the function field and trivialize at its center. -/
private theorem homogeneous_integral (hx : IsNormal X.S)
    (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (j : X.F →ₐ[k] L) (z : L) {σ : Type} (a : σ → X.F) {M : Divisor X}
    (gen : ∀ y : X.S, ∃ i, GeneratesAt M 1 (a i) y)
    {f : X.F} {d : ℕ} (hf : ∀ P : Prime X, 0 ≤ (ord P f : ℝ) + d*M P) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => j (a i) * z)) (j f * z^d) := by
  let A := Algebra.adjoin k (Set.range fun i => j (a i) * z)
  have hring := iInf_valuationSubring_superset (s := (A.toSubring : Set L))
  rw [Subring.closure_eq] at hring
  change j f * z^d ∈ (integralClosure A.toSubring L).toSubring
  rw [← hring, Subring.mem_iInf]
  rintro ⟨V,hV⟩
  change j f * z^d ∈ V
  by_cases h0 : f = 0
  · simp [h0]
  let U := V.comap j.toRingHom
  have hk (a : k) : algebraMap k X.F a ∈ U := by
    change j (algebraMap k X.F a) ∈ V
    rw [j.commutes]
    exact hV (A.algebraMap_mem a)
  let α := (algebraMap k X.F).codRestrict U.toSubring hk
  let i : Spec (.of X.F) ⟶ X.S := X.S.fromSpecStalk (genericPoint X.S)
  let g := Spec.map (CommRingCat.ofHom α)
  let u := CommRingCat.ofHom (algebraMap U X.F)
  have hsq : CommSq i (Spec.map u) X.toSpec g := by
    constructor
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
    unfold i g
    rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp]
    rfl
  have hc : UniversallyClosed X.toSpec := by
    have := isProper_of_isProjectiveMorphism X.toSpec hp
    infer_instance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨⟨⟨φ,hφ,_⟩⟩⟩ := hc.1 ⟨U,X.F,i,g,hsq⟩
  let y := φ (IsLocalRing.closedPoint U)
  have he : Scheme.stalkClosedPointTo φ ≫ u =
      X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ y)) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk y), Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hφ
  obtain ⟨l,ha,W,hy,hW⟩ := gen y
  obtain ⟨r,hr⟩ := Session1.germ_of_order_nonneg hx hy (f / a l^d) (by
    intro P hP
    have h' : (ord P (a l):ℝ) = - M P := by
      simpa using eq_neg_of_add_eq_zero_left (hW P hP)
    have he' := hf P
    rw [ord, Scheme.ord_div _ h0 (pow_ne_zero _ ha), Scheme.ord_pow]
    apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    unfold ord at h' he'
    rw [h']
    simpa using he')
  have hr' : f / a l ^ d ∈ U := by
    rw [← hr]
    change X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ y)) r ∈ U
    rw [← he]
    exact (Scheme.stalkClosedPointTo φ r).property
  have hx' : j (a l) * z ∈ V := hV (Algebra.subset_adjoin (Set.mem_range_self l))
  have ht : j (f / a l^d) * (j (a l)*z)^d ∈ V := mul_mem hr' (pow_mem hx' _)
  rwa [map_div₀, map_pow, mul_pow, ← mul_assoc, div_mul_cancel₀ _
    (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr ha))] at ht

end

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {s : ℕ}
  {M : Divisor X} {a : Fin (s+1) → X.F} {V : Fin (s+1) → X.S.Opens}

private theorem generates_generic (M : Divisor X) {t : X.F} (ht : t ≠ 0) :
    GeneratesAt M 1 t (genericPoint X.S) := by
  obtain ⟨D,hD,-⟩ := principalExists t ht
  have hc : IsClosed (support (D + M)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨ht,⟨_,hc.isOpen_compl⟩,?_,fun P hp => ?_⟩
  · intro h
    obtain ⟨Q,-,hQ⟩ := Set.mem_iUnion₂.mp h
    have he : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hq := Q.property
    rw [he, show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
    exact zero_ne_one hq
  rw [Nat.cast_one, one_mul, ← hD.2, ← Finsupp.add_apply]
  exact Finsupp.notMem_support_iff.mp fun h =>
    (show P.val ∉ support (D + M) from hp) (Set.mem_iUnion₂.mpr
      ⟨P,h,subset_closure (Set.mem_singleton _)⟩)

private theorem gen_value {n : ℕ} {x : X.F} {P : Prime X} (h : GeneratesAt M n x P.val) :
    (ord P x : ℝ) + n * M P = 0 := by
  obtain ⟨-,U,hU,e⟩ := h
  exact e P hU

private theorem algebraic_coefficients (hn : IsNormal X.S)
    (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (gen : ∀ y : X.S, ∃ i, GeneratesAt M 1 (a i) y)
    (hv : ∀ i, IsAffineOpen (V i) ∧ a i ≠ 0 ∧ IsSection M ⊤ 1 (a i) ∧
      ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (a i) x)
    {L : Type u} [Field L] [Algebra k L] (j : X.F →ₐ[k] L) (z : L) (hz : z ≠ 0)
    (t : X.F) :
    IsAlgebraic (Algebra.adjoin k (Set.range fun i => j (a i) * z)) (j t) := by
  let A := Algebra.adjoin k (Set.range fun i => j (a i) * z)
  obtain ⟨ha,ha0,hsec,he⟩ := hv 0
  have : Nonempty (V 0) := ⟨⟨_,(he _).mpr (generates_generic _ ha0)⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.S (V 0) ha
  let u := algebraMap Γ(X.S,V 0) X.S.functionField
  have hc (x : Γ(X.S,V 0)) : IsAlgebraic A (j (u x)) := by
    by_cases h0 : u x = 0
    · rw [h0, map_zero]
      exact isAlgebraic_zero
    have hx : x ≠ 0 := fun h => h0 (by rw [h,map_zero])
    obtain ⟨n,h⟩ := Session1.clear_poles (V := V 0) (W := ⊤) 0 M (u x) (a 0) h0 ha0
      (fun P hP => by
        rw [Finsupp.zero_apply,add_zero]
        exact_mod_cast Scheme.ord_algebraMap_section_nonneg (U := V 0) ⟨P.val,hP⟩ hx)
      (fun P hP => by simpa using gen_value ((he _).mp hP))
      (fun P hP hP' => by
        simpa using Session1.generator_boundary ha0 hsec P hP (mt (he _).mpr hP'))
    have hi : IsIntegral A (j (u x * a 0 ^ n) * z^n) :=
      homogeneous_integral hn hp j z a gen fun P => by
        simpa [Finsupp.smul_apply,nsmul_eq_mul] using h P trivial
    have hq : j (a 0) * z ∈ A := Algebra.subset_adjoin (Set.mem_range_self 0)
    have ht : IsAlgebraic A (j (a 0) * z) := isAlgebraic_algebraMap (⟨_,hq⟩ : A)
    rw [map_mul,map_pow,mul_assoc,← mul_pow] at hi
    have hq0 := mul_ne_zero ((map_ne_zero_iff j j.injective).mpr ha0) hz
    simpa only [mul_assoc,mul_inv_cancel₀ (pow_ne_zero n hq0),mul_one] using
      hi.isAlgebraic.mul (ht.pow n).inv
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,V 0) t
  rw [map_div₀,div_eq_mul_inv]
  exact (hc x).mul (hc y).inv

private theorem projective_independent (hn : IsNormal X.S)
    (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = s)
    (gen : ∀ y : X.S, ∃ i, GeneratesAt M 1 (a i) y)
    (hv : ∀ i, IsAffineOpen (V i) ∧ a i ≠ 0 ∧ IsSection M ⊤ 1 (a i) ∧
      ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (a i) x) :
    AlgebraicIndependent k (fun i => RatFunc.C (a i) * (RatFunc.X : RatFunc X.F)) := by
  let L := RatFunc X.F
  let j : X.F →ₐ[k] L := IsScalarTower.toAlgHom k X.F L
  let z : L := RatFunc.X
  let q := fun i => j (a i) * z
  let A := Algebra.adjoin k (Set.range q)
  have hc (t : X.F) : IsAlgebraic A (RatFunc.C t : L) :=
    algebraic_coefficients hn hp gen hv j z RatFunc.X_ne_zero t
  have hz : IsAlgebraic A z := by
    have h : IsAlgebraic A (j (a 0)*z) :=
      isAlgebraic_algebraMap (⟨q 0,Algebra.subset_adjoin (Set.mem_range_self 0)⟩ : A)
    have h' : IsAlgebraic A (j (a 0)) := hc _
    have h0 := (map_ne_zero_iff j j.injective).mpr (hv 0).2.1
    simpa only [← mul_assoc,inv_mul_cancel₀ h0,one_mul] using h'.inv.mul h
  have ht (f : Polynomial X.F) : IsAlgebraic A (algebraMap (Polynomial X.F) L f) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | monomial n t => rw [RatFunc.algebraMap_monomial]; exact (hc t).mul (hz.pow n)
  have : Algebra.IsAlgebraic A L := by
    constructor
    intro r
    induction r using RatFunc.induction_on with
    | f f g _ => rw [div_eq_mul_inv]; exact (ht f).mul (ht g).inv
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k q ?_).1
  have hdim : Cardinal.toNat (Algebra.trdeg k X.F) = s := by
    exact_mod_cast X.genericDimension.2.symm.trans hd
  have h1 : (s : Cardinal.{u}) ≤ Algebra.trdeg k X.F := by
    rw [← hdim]
    exact Cardinal.natCast_toNat_le _
  have h2 : (1 : Cardinal.{u}) ≤ Algebra.trdeg X.F L :=
    Cardinal.one_le_iff_pos.mpr (trdeg_pos X.F L)
  rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
    Cardinal.lift_id'.{0,u}, ← trdeg_add_eq k X.F (A := L)]
  push_cast
  exact add_le_add h1 h2

end

section
variable {k : Type u} [Field k] {X : Variety k} {s : ℕ}
  {M : Divisor X} {a : Fin (s+1) → X.F} {V : Fin (s+1) → X.S.Opens}

private theorem product_order {ι : Type} (b : ι → X.F) (hb : ∀ i, b i ≠ 0)
    (S : Finset ι) (P : Prime X) (D : Divisor X) :
    (ord P (∏ j ∈ S, b j) : ℝ) + S.card * D P =
      ∑ j ∈ S, ((ord P (b j) : ℝ) + D P) := by
  induction S using Finset.induction_on with
  | empty => simp [ord]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← ih]
    unfold ord
    rw [Scheme.ord_mul (hb i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hb j))]
    push_cast
    ring

private theorem clear_faces
    (hv : ∀ i, IsAffineOpen (V i) ∧ a i ≠ 0 ∧ IsSection M ⊤ 1 (a i) ∧
      ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (a i) x)
    (i : Fin (s+1)) {g : X.F}
    (hg : IsSection (-((s+1) • M)) (⨅ j, ⨅ _ : j ≠ i, V j) 1 g)
    (hg0 : g ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Prime X,
      0 ≤ (ord P (g * (∏ j ∈ Finset.univ.erase i, a j) ^ (n+1)) : ℝ) +
        ((n:ℝ)*s - 1) * M P := by
  let S := Finset.univ.erase i
  let U := ⨅ j, ⨅ _ : j ≠ i, V j
  let b := ∏ j ∈ S, a j
  have ha (i) := (hv i).2.1
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have he (P : Prime X) : (ord P b:ℝ) + (s • M) P =
      ∑ j ∈ S, ((ord P (a j) : ℝ) + M P) := by
    have hcard : S.card = s := by simp [S,Finset.card_erase_of_mem]
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    simpa only [hcard] using product_order _ ha S P M
  have hnonneg (P : Prime X) (j : Fin (s+1)) (_ : j ∈ S) :
      0 ≤ (ord P (a j) : ℝ) + M P := by
    simpa using (unroundedSectionTest _ _ _ _ (ha j)).mp (hv j).2.2.1 P trivial
  have hU (P : Prime X) : P.val ∈ U ↔ ∀ j, j ≠ i → P.val ∈ V j := by
    change P.val ∈ (U : Set X.S) ↔ _
    simp only [U,Opens.coe_iInf,Set.mem_iInter]
    apply forall_congr'
    intro j
    by_cases h : j = i <;> simp [h]
  have hzero (P : Prime X) (hP : P.val ∈ U) : (ord P b:ℝ) + (s • M) P = 0 := by
    rw [he]
    refine Finset.sum_eq_zero fun j hj => ?_
    simpa using gen_value (((hv j).2.2.2 _).mp ((hU P).mp hP j (Finset.mem_erase.mp hj).1))
  have hpos (P : Prime X) (_ : P.val ∈ (⊤ : X.S.Opens)) (hP : P.val ∉ U) :
      0 < (ord P b:ℝ) + (s • M) P := by
    rw [he]
    rw [hU] at hP
    push Not at hP
    obtain ⟨j,hj,hj'⟩ := hP
    refine Finset.sum_pos' (hnonneg P) ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,?_⟩
    simpa using Session1.generator_boundary (ha j) (hv j).2.2.1 P trivial
      (mt ((hv j).2.2.2 _).mpr hj')
  obtain ⟨m,hm⟩ := Session1.clear_poles (-((s+1) • M)) (s • M) g b hg0 hb
    (fun P hP => by simpa using (unroundedSectionTest _ _ _ _ hg0).mp hg P hP)
    hzero hpos
  refine (eventually_ge_atTop m).mono fun n hn P => ?_
  have hnn : 0 ≤ (ord P b : ℝ) + (s • M) P := (he P).symm ▸ Finset.sum_nonneg (hnonneg P)
  have h := hm P trivial
  change 0 ≤ (ord P (g*b^(n+1)):ℝ) + _
  unfold ord at h hnn ⊢
  rw [Scheme.ord_mul hg0 (pow_ne_zero _ hb),Scheme.ord_pow] at h ⊢
  simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at h hnn
  push_cast at h ⊢
  have hext : 0 ≤ (n:ℝ) + 1 - m := by exact sub_nonneg.mpr (by exact_mod_cast hn.trans n.le_succ)
  linarith only [h,mul_nonneg hext hnn]

end

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {s : ℕ}
  {M : Divisor X} {a : Fin (s+1) → X.F} {V : Fin (s+1) → X.S.Opens}

private theorem face_identity
    {R L : Type u} [Field R] [Field L] (j : R →+* L) (z : L)
    (a g : Fin (s+1) → R) (ha : ∀ i, a i ≠ 0) (h : ∑ i, g i = (∏ i, a i)⁻¹)
    {n d : ℕ} (hd : n+1+d = (s+1)*n) :
    (∏ i, (j (a i) * z) ^ n) =
      ∑ i, (j (a i) * z) ^ (n+1) *
        (j (g i * (∏ l ∈ Finset.univ.erase i, a l) ^ (n+1)) * z ^ d) := by
  let b := ∏ i, a i
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have aux (i : Fin (s+1)) :
      (j (a i) * z) ^ (n+1) *
        (j (g i * (∏ l ∈ Finset.univ.erase i, a l) ^ (n+1)) * z ^ d) =
      j (b^(n+1) * g i) * z^((s+1)*n) := by
    rw [← hd,mul_pow,mul_mul_mul_comm,← pow_add,← map_pow,← map_mul]
    congr 2
    rw [mul_comm (g i),← mul_assoc,← mul_pow,Finset.mul_prod_erase _ _ (Finset.mem_univ i)] <;> rfl
  simp_rw [aux]
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum,h,Finset.prod_pow,
    Finset.prod_mul_distrib,← map_prod, Finset.prod_const,Finset.card_univ,
    Fintype.card_fin, mul_pow,← map_pow,pow_mul]
  change j (b ^ n) * _ = j (b ^ (n+1) * b⁻¹) * _
  rw [pow_succ b n,mul_assoc (b^n) b b⁻¹,mul_inv_cancel₀ hb,mul_one]

private theorem top_projection (p : ℕ) [Fact p.Prime] [CharP k p]
    (hn : IsNormal X.S) (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (hs : 0 < s) (hd : topologicalKrullDim X.S = s)
    (hc : iSup V = ⊤)
    (hv : ∀ i, IsAffineOpen (V i) ∧ a i ≠ 0 ∧ IsSection M ⊤ 1 (a i) ∧
      ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (a i) x) :
    TopClass s V (-((s+1) • M)) := by
  have ha (i) := (hv i).2.1
  have hb : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  refine ⟨_, inv_ne_zero hb, ?_, ?_⟩
  · rw [unroundedSectionTest _ _ _ _ (inv_ne_zero hb)]
    intro P hP
    have hzero := product_order a ha Finset.univ P M
    rw [Finset.sum_eq_zero (fun j _ => by
      have hq : P.val ∈ V j := (iInf_le V j) hP
      simpa using gen_value (((hv j).2.2.2 _).mp hq)),Finset.card_univ,Fintype.card_fin] at hzero
    unfold ord at hzero ⊢
    rw [Scheme.ord_inv,Int.cast_neg,Nat.cast_one,one_mul,Finsupp.neg_apply,
      Finsupp.smul_apply,nsmul_eq_mul]
    linarith
  rintro ⟨g,hg,he⟩
  have gen (x : X.S) : ∃ i, GeneratesAt M 1 (a i) x := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc.ge (show x ∈ (⊤ : X.S.Opens) from trivial))
    exact ⟨i,((hv i).2.2.2 x).mp hi⟩
  have hev (i : Fin (s+1)) : ∀ᶠ n : ℕ in atTop, g i ≠ 0 → ∀ P : Prime X,
      0 ≤ (ord P (g i * (∏ j ∈ Finset.univ.erase i, a j) ^ (n+1)) : ℝ) +
        ((n:ℝ)*s - 1) * M P := by
    by_cases hi : g i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (clear_faces hv i (hg i) hi).mono fun _ h _ => h
  obtain ⟨n,hnpos,hg'⟩ := ((eventually_ge_atTop (1 : ℕ)).and (eventually_all.mpr hev)).exists
  let d := n*s - 1
  have hns : 1 ≤ n*s := Nat.mul_pos hnpos hs
  have hd' : n+1+d = (s+1)*n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm s n]
    unfold d
    omega
  let j := IsScalarTower.toAlgHom k X.F (RatFunc X.F)
  let z := (RatFunc.X : RatFunc X.F)
  let q := fun i => j (a i)*z
  let r := fun i => g i * (∏ l ∈ Finset.univ.erase i, a l) ^ (n+1)
  have hq : AlgebraicIndependent k q := projective_independent hn hp hd gen hv
  have hi (i) : IsIntegral (Algebra.adjoin k (Set.range q)) (j (r i) * z ^ d) := by
    by_cases h : g i = 0
    · rw [show r i = 0 by simp [r,h],map_zero,zero_mul]
      exact isIntegral_zero
    refine homogeneous_integral hn hp j z a gen (fun P => ?_)
    rw [show (d:ℝ) = (n:ℝ)*s - 1 by unfold d; rw [Nat.cast_sub hns]; push_cast <;> rfl]
    exact hg' i h P
  exact monomial_nonmembership p q hq _ hi n (face_identity j.toRingHom z a g ha he hd')

private theorem adjoint_of_projection (p : ℕ) [Fact p.Prime] [CharP k p]
    (hn : IsNormal X.S) (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (hs : 0 < s) (hd : topologicalKrullDim X.S = s)
    {K : Divisor X} (hk : DualityTest s K) (hm : Cartier M) (hc : iSup V = ⊤)
    (hv : ∀ i, IsAffineOpen (V i) ∧ a i ≠ 0 ∧ IsSection M ⊤ 1 (a i) ∧
      ∀ x : X.S, x ∈ V i ↔ GeneratesAt M 1 (a i) x) :
    ∃ f : X.F, f ≠ 0 ∧ IsSection (K + (s+1) • M) ⊤ 1 f := by
  have hD : Cartier (-((s+1) • M)) := by
    intro x
    obtain ⟨U,t,hx,ht,he⟩ := hm x
    refine ⟨U,(t^(s+1))⁻¹,hx,inv_ne_zero (pow_ne_zero _ ht),fun P hP => ?_⟩
    rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,he P hP]
    unfold ord
    rw [Scheme.ord_inv,Scheme.ord_pow]
    push_cast <;> rfl
  have hV (i) : IsAffineOpen (V i) ∧ (V i : Set X.S).Nonempty :=
    ⟨(hv i).1,_,((hv i).2.2.2 _).mpr (generates_generic M (hv i).2.1)⟩
  simpa only [sub_neg_eq_add] using
    (hk.2 _ hD V hV hc).mp (top_projection p hn hp hs hd hc hv)

end

include ch in
-- @proof budget:3 | 6046 | research
/-- Over any field of positive characteristic an ample generated Cartier
divisor on a normal projective s-fold gives a nonzero section of the
dualizing sheaf twisted by s plus one copies of the divisor. -/
theorem generatedAdjoint (hp : p.Prime) (hn : IsNormal X.S)
    (hx : Stacks.HProjective.IsHProjective X.toSpec)
    (s : ℕ) (hs : 0 < s) (hd : topologicalKrullDim X.S = s)
    (K M : Divisor X) (hk : DualityTest s K) (hm : GeneratedAmple M) :
    ∃ f : X.F, f ≠ 0 ∧ IsSection (K + (s+1) • M) ⊤ 1 f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,V,hcov,hgen⟩ := projectionCover hp hn hx s hd M hm
  exact adjoint_of_projection p hn hx hs hd hk hm.1 hcov hgen

include alg ch in
-- @proof budget:localize | 6162 | research
/-- On the actual generic fibre, the horizontal part of a canonical
divisor of the normal total space satisfies top-degree duality over the
base function field. The generic morphism need not be separable. -/
theorem localizeCanonical (hp : p.Prime) (hn : IsNormal X.S)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hdom : DenseRange π)
    (Z : Variety U.F) (i : Z.S ⟶ X.S)
    (hcart : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (s : ℕ) (hs : 0 < s) (hd : topologicalKrullDim Z.S = s)
    (K : Divisor X) (hk : IsCanonical K) :
    IsNormal Z.S ∧ ∃ L : Divisor Z, DualityTest s L ∧
      ∀ (P : Prime Z) (Q : Prime X), i P.val = Q.val → L P = K Q := by
  cases s with
  | zero => omega
  | succ s =>
    have : Fact p.Prime := ⟨hp⟩
    exact Canonical.localized hp hn π hπ hdom Z i hcart s hd K hk

open Stacks.HProjective in
include alg ch in
-- @supports budget:graph
-- @proof budget:maxAdjunction | 6155 | research
/-- For a maximal discrepancy-to-order ratio in codimension at least
two, adjunction on the maximizing component and localization at its
centre yield an effective adjoint with that index and a generated
ample polarization over the actual centre field. -/
theorem indexFibre (hp : p.Prime) (hn : IsNormal X.S)
    (K B G : Divisor X) (hk : IsCanonical K) (he : 0 ≤ B) (hr : RationalDiv B)
    (hc : QCartier (K+B)) (V : Set X.F) (hs : LinearSystem G V)
    (x : X.S) (h : Component (BaseSet G V) x) (s : ℕ) (hs' : 0 < s)
    (hd : Order.coheight x = s+1) (g : Modification Y X) (D : Divisor Y)
    (hg : GraphModel G V g D) (P : Prime Y) (hx : g.f P.val = x) (hw : 0 < D P)
    (t : ℚ) (ht : LogDiscrepancy g K B P ((t:ℝ)*D P))
    (hm : ∀ E : Prime Y, g.f E.val = x → 0 < D E → ∀ d,
      LogDiscrepancy g K B E d → d ≤ (t:ℝ)*D E) :
    ∃ (C : Variety k) (i : C.S ⟶ X.S), IsClosedImmersion i ∧ i ≫ X.toSpec = C.toSpec ∧
      i (genericPoint C.S) = x ∧ ∃ (Z : Variety C.F) (L M Θ : Divisor Z),
        IsNormal Z.S ∧ IsHProjective Z.toSpec ∧ topologicalKrullDim Z.S = s ∧
        DualityTest s L ∧ GeneratedAmple M ∧ 0 ≤ Θ ∧
        ∃ m : ℕ, 0 < m ∧ LinEq (m • (L+Θ+(t:ℝ) • M)) 0 := by
  obtain ⟨A,hA⟩ := NV.Standard.affineSystemExists hn
  let π : X.S ⟶ (Index.point k).S := X.toSpec
  letI : IsAffine (Index.point k).S := inferInstanceAs (IsAffine (Spec (.of k)))
  refine Index.assemble hp hn K B G hk he hr hc V hs x h s hs' hd g D hg P hx hw t ht hm
    (Comparison.LocalTest.cover hn (NV.Standard.affineSystemAmple hA π))
    ordinary_fibre_dim (effectiveDifferent hp hg.1 P) ?_
  intro T C hT f hf hdom Z i hcart hdZ L hL
  exact (localizeCanonical hp hT f hf hdom Z i hcart s hs' hdZ L hL).2

omit alg in
private theorem noZeros (hn : IsNormal X.S) [IsProper X.toSpec]
    {f : X.F} (hf : f ≠ 0) (h : ∀ P : Prime X, 0 ≤ (ord P f : ℝ)) :
    ∀ P : Prime X, (ord P f : ℝ) = 0 := by
  obtain ⟨s,hs,-⟩ := regularInCodimensionOne hn ⊤ f (fun P _ => by exact_mod_cast h P)
  have hne : s ≠ 0 := by intro e; rw [e, map_zero] at hs; exact hf hs.symm
  let : Field Γ(X.S,⊤) := (isField_of_universallyClosed k X.toSpec).toField
  intro P
  have hu := (isUnit_iff_ne_zero.mpr hne).map (X.S.presheaf.germ ⊤ P.val trivial).hom
  have hz := Scheme.ord_algebraMap_eq_zero_of_isUnit hu
  rw [X.S.algebraMap_germ_eq_germToFunctionField trivial _, hs] at hz
  exact_mod_cast hz

omit alg in
private theorem section_nonneg {D : Divisor X} {m : ℕ} {f : X.F} (hf : f ≠ 0)
    (h : IsSection D ⊤ m f) (P : Prime X) : 0 ≤ (ord P f : ℝ) + (m:ℝ) * D P := by
  have hz : 0 ≤ (ord P f : ℝ) + (⌊(m:ℝ) * D P⌋ : ℤ) := by
    exact_mod_cast (h.resolve_left hf) P trivial
  exact hz.trans (add_le_add_right (Int.floor_le _) _)

omit alg in
private theorem affinePoint [IsProper X.toSpec] (h : IsAffineOpen (⊤ : X.S.Opens)) :
    topologicalKrullDim X.S = 0 := by
  let : Field Γ(X.S,⊤) := (isField_of_universallyClosed k X.toSpec).toField
  have hspec : Subsingleton (Spec Γ(X.S,⊤)) := inferInstanceAs (Subsingleton (PrimeSpectrum Γ(X.S,⊤)))
  have hall : Subsingleton (⊤ : X.S.Opens) := h.isoSpec.hom.homeomorph.injective.subsingleton
  have : Subsingleton X.S := ⟨fun x y =>
    congrArg Subtype.val (hall.elim ⟨x,trivial⟩ ⟨y,trivial⟩)⟩
  exact topologicalKrullDim_eq_zero_of_subsingleton

omit alg in
private theorem index_of_adjoint (hn : IsNormal X.S)
    (hx : Stacks.HProjective.IsHProjective X.toSpec)
    (s : ℕ) (hs : 0 < s) (hd : topologicalKrullDim X.S = s)
    (K M Θ : Divisor X) (hadj : ∃ f : X.F, f ≠ 0 ∧ IsSection (K + (s+1) • M) ⊤ 1 f) (hm : GeneratedAmple M)
    (he : 0 ≤ Θ) (t : ℚ) (h : ∃ m : ℕ, 0 < m ∧ LinEq (m • (K+Θ+(t:ℝ) • M)) 0) :
    t ≤ (s:ℚ)+1 := by
  by_contra! hlt
  have := isProper_of_isProjectiveMorphism _ hx
  obtain ⟨f, hf, hsec⟩ := hadj
  obtain ⟨m, hm', g, hg, hG⟩ := h
  obtain ⟨Y,π,hiso,_,ha⟩ := hm.2.1
  have : IsAffine Y.S := .of_isIso Y.toSpec
  obtain ⟨d, hd', hA⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hm.1⟩) ha
  obtain ⟨n,b,V,hn',hb,hxV,hV,hgen⟩ := hA.2 ⟨⊤, isAffineOpen_top _⟩ (genericPoint X.S) trivial
  have hb' := ((hgen _).mp hxV).2.1
  have hbase : IsSection (d • M) ⊤ n b := by
    change IsSection (d • M) (π ⁻¹ᵁ (⊤ : Y.S.Opens)) n b at hb
    rwa [Scheme.Hom.preimage_top] at hb
  let q : ℚ := t - (s+1)
  have hq : 0 < q := sub_pos.mpr hlt
  have hqp : 0 < (q.num:ℝ) := by exact_mod_cast Rat.num_pos.mpr hq
  have hqd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have heq : (q.num:ℝ) = ((t:ℝ) - (s+1)) * q.den := by
    have ee : (q:ℝ) = (q.num:ℝ) / (q.den:ℝ) := Rat.cast_def q
    have e := (div_eq_iff hqd.ne').mp ee.symm
    simpa [q] using e
  let z := (f^m*g)^(q.den*n*d) * b^(q.num*m)
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hf) hg))
    (zpow_ne_zero _ hb')
  have hcoef (P : Prime X) : (ord P z : ℝ) =
      (q.den:ℝ)*n*d*m * ((ord P f:ℝ) + (K + (s+1) • M) P + Θ P) +
      (q.num:ℝ)*m * ((ord P b:ℝ) + (n:ℝ)*(d • M) P) := by
    specialize hG P
    simp only [sub_zero, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply, smul_eq_mul,
      ord] at hG
    simp only [z, ord, Scheme.ord_mul (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hf) hg))
      (zpow_ne_zero _ hb'), Scheme.ord_pow, Scheme.ord_zpow,
      Scheme.ord_mul (pow_ne_zero _ hf) hg, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply]
    push_cast
    rw [← hG, heq]
    ring
  have hlo (P : Prime X) :
      (q.num:ℝ)*m * ((ord P b:ℝ) + (n:ℝ)*(d • M) P) ≤ (ord P z:ℝ) := by
    rw [hcoef]
    apply le_add_of_nonneg_left
    have h1 := section_nonneg hf hsec P
    simp only [Nat.cast_one, one_mul] at h1
    exact mul_nonneg (by positivity) (add_nonneg h1 (he P))
  have hz0 := noZeros hn hz (fun P =>
    (mul_nonneg (by positivity : 0 ≤ (q.num:ℝ)*m) (section_nonneg hb' hbase P)).trans (hlo P))
  have hv : V = ⊤ := by
    apply top_unique
    intro x _
    refine (hgen x).mpr ⟨trivial, hb', ⊤, trivial, ?_⟩
    intro P _
    exact le_antisymm (nonpos_of_mul_nonpos_right ((hlo P).trans_eq (hz0 P)) (by positivity))
      (section_nonneg hb' hbase P)
  rw [hv] at hV
  have hdim := (affinePoint hV).symm.trans hd
  exact hs.ne' (by exact_mod_cast hdim.symm)

include ch in
-- @proof budget:index | 6107 | hard
/-- If the adjoint is rationally equivalent to minus t times a generated
ample Cartier divisor with effective boundary, t is at most s plus one. -/
theorem generatedIndex (hp : p.Prime) (hn : IsNormal X.S)
    (hx : Stacks.HProjective.IsHProjective X.toSpec)
    (s : ℕ) (hs : 0 < s) (hd : topologicalKrullDim X.S = s)
    (K M Θ : Divisor X) (hk : DualityTest s K) (hm : GeneratedAmple M)
    (he : 0 ≤ Θ) (t : ℚ) (h : ∃ m : ℕ, 0 < m ∧ LinEq (m • (K+Θ+(t:ℝ) • M)) 0) :
    t ≤ (s:ℚ)+1 := by
  exact index_of_adjoint hn hx s hs hd K M Θ
    (generatedAdjoint hp hn hx s hs hd K M hk hm) hm he t h

-- @proof budget:prime | 6141 | standard
/-- At a codimension-one common zero the fractional inequalities imply
that every positive order in the coefficient's integral coset is at least
one minus the boundary coefficient. -/
theorem primeEstimate (g : ℚ) (b : ℝ) (m : ℤ)
    (hf : ∀ j : ℤ, Int.fract ((j : ℝ) * (g : ℝ)) ≤ b)
    (hw : 0 < (g : ℝ) + m) : 1 - b ≤ (g : ℝ) + m := by
  have h := hf (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, Int.fract] at h
  have hl : ⌊-(g : ℝ)⌋ < m := Int.floor_lt.mpr (by linarith)
  have hs : (⌊-(g : ℝ)⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌊-(g : ℝ)⌋ + 1 ≤ m by omega)
  linarith

-- @proof budget:4 | 6113 | standard
/-- At the largest discrepancy-to-order ratio, the correction is effective
and vanishes at a maximizing component. A bound there controls every ratio. -/
theorem maximumRatio {r : ℕ} (hr : 0 < r) (A w : Fin r → ℚ) (hw : ∀ i, 0 < w i) :
    ∃ (t : ℚ) (j : Fin r), t = A j / w j ∧ (∀ i, 0 ≤ t * w i - A i) ∧
      t * w j - A j = 0 ∧ ∀ d : ℚ, t ≤ d → ∀ i, A i ≤ d * w i := by
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => A i / w i)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hj' (i) : A i ≤ A j / w j * w i := (div_le_iff₀ (hw i)).mp (hj i (Finset.mem_univ _))
  refine ⟨_, j, rfl, fun i => sub_nonneg.mpr (hj' i), ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (hw j).ne', sub_self]
  · exact fun d hd i => (hj' i).trans (mul_le_mul_of_nonneg_right hd (hw i).le)

section
include alg ch

-- @proof budget:graph | 5967 | research
/-- On a normalized graph a prime of positive minimum order lies over
each component of the common zero set. For every such prime the log
discrepancy is at most this order times the codimension of the component. -/
theorem graphOrder (hp : p.Prime) (hx : IsNormal X.S) (hd : 0 < topologicalKrullDim X.S)
    (K B G : Divisor X) (hk : IsCanonical K) (he : 0 ≤ B) (hb : ∀ P, B P ≤ 1)
    (hr : RationalDiv B) (hc : QCartier (K+B)) (hf : FractionBound B G)
    (V : Set X.F) (hs : LinearSystem G V) (x : X.S) (hC : Component (BaseSet G V) x)
    (c : ℕ) (hcod : Order.coheight x = c) (g : Modification Y X) (D : Divisor Y)
    (hg : GraphModel G V g D) :
    (∃ E : Prime Y, g.f E.val = x ∧ 0 < D E) ∧
    ∀ E : Prime Y, g.f E.val = x → 0 < D E → SystemOrder G V g E (D E) ∧
      ∃ d, LogDiscrepancy g K B E d ∧ d ≤ (c : ℝ) * D E := by
  obtain ⟨hex,hord⟩ := fixedCentre hp hx G V hs x hC g D hg
  have hy := hg.1
  obtain ⟨L,⟨hL,hpush⟩,huniq⟩ := canonicalLift g hx hy K hk
  obtain ⟨N,hN,_,hn⟩ := pullbackExists hx hy g (K+B) (Bounded.qCartierReal hc)
  let A (P : Prime Y) := 1 + L P - N P
  have disc (P : Prime Y) : LogDiscrepancy g K B P (A P) :=
    ⟨L,hL,hpush,by simpa [A] using hN P⟩
  have uniq (P : Prime Y) (r : ℝ) (hr : LogDiscrepancy g K B P r) : r = A P := by
    obtain ⟨J,hJ,hjp,hpb⟩ := hr
    have heq := huniq J ⟨hJ,hjp⟩
    subst J
    have hh := hpb.unique (hN P) hx
    unfold A
    linarith
  have hc0 : c ≠ 0 := by
    intro e
    obtain ⟨f,hf,hf0⟩ := hs.2.1.1
    obtain ⟨M,hM⟩ := hs.2.2 f hf hf0
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp (hC.1 f hf M hM)
    have hle := Order.coheight_anti (show x ≤ P.val from specializes_iff_mem_closure.mpr hp)
    simp [P.property,hcod,e] at hle
  refine ⟨hex, fun E heE hw => ⟨hord E, A E, disc E, ?_⟩⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  by_cases h0 : s = 0
  · subst s
    let P : Prime X := ⟨x,by simpa using hcod⟩
    have hv : g.f E.val = P.val := heE
    have hadj : A E = 1 - B P := by
      unfold A
      rw [hpush P E hv,hn P E hv,Finsupp.add_apply]
      ring
    obtain ⟨f,_,M,hM,hME⟩ := (hord E).1
    have hmrc : RCartier M := by
      have hp : Cartier (M-G) := fun _ =>
        ⟨⊤,f,trivial,hM.1.1,fun Q _ => hM.1.2 Q⟩
      simpa using Session1.realAdd (Session1.realCartier hp) (Bounded.qCartierReal hs.1)
    obtain ⟨R,hR,_,hr⟩ := pullbackExists hx hy g M hmrc
    have hDM : D E = M P := (hME.unique (hR E) hx).trans (hr P E hv)
    obtain ⟨q,hq⟩ := Session5.ratOfQC hs.1 P
    have heq : D E = (q:ℝ) + ord P f := by
      rw [hDM, ← hq, ← hM.1.2 P, Finsupp.sub_apply]
      ring
    rw [heq] at hw
    simpa [hadj,heq] using primeEstimate q (B P) (ord P f)
      (fun j => by rw [← hq]; exact hf j P) hw
  let F := D.support.filter fun P => g.f P.val = x ∧ 0 < D P
  have mem (P : Prime Y) (hP : g.f P.val = x) (hp' : 0 < D P) : P ∈ F :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp'.ne',hP,hp'⟩
  obtain ⟨P,hP,hmax⟩ := F.exists_max_image (fun Q => A Q / D Q) ⟨E,mem E heE hw⟩
  obtain ⟨_,hxP,hdP⟩ := Finset.mem_filter.mp hP
  obtain ⟨j,hj⟩ := Session5.ratOfCanonical hL P
  obtain ⟨u,hu⟩ := Bounded.rationalCoeff hx hy hc (hN P)
  obtain ⟨w,hw'⟩ := Session5.ratOfQC hg.2.1 P
  let t := (1 + j - u) / w
  have hte : (t:ℝ) = A P / D P := by simp [t,A,hj,hu,hw']
  have htop (Q : Prime Y) (hQ : g.f Q.val = x) (hdQ : 0 < D Q) :
      A Q ≤ (t:ℝ) * D Q := by
    rw [hte]
    exact (div_le_iff₀ hdQ).mp (hmax Q (mem Q hQ hdQ))
  have hd' : LogDiscrepancy g K B P ((t:ℝ)*D P) := by
    rw [hte,div_mul_cancel₀ _ hdP.ne']
    exact disc P
  obtain ⟨C,_,_,_,_,Z,L',M,Θ,hz,hproj,hdim,hL',ha,he',hrel⟩ :=
    indexFibre hp hx K B G hk he hr hc V hs x hC s (Nat.pos_of_ne_zero h0)
      (by simpa using hcod) g D hg P hxP hdP t hd' (fun Q hQ hp' d hd =>
        (uniq _ _ hd).trans_le (htop Q hQ hp'))
  letI := C.scalars
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap k C.F).injective p
  have : Infinite C.F := Infinite.of_injective (algebraMap k C.F) (algebraMap k C.F).injective
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,V',hCov,hgen⟩ := projectionCoverOfInfinite hz hproj s hdim M ha
  have hadj := adjoint_of_projection p hz hproj (Nat.pos_of_ne_zero h0) hdim hL' ha.1 hCov hgen
  have ht := index_of_adjoint hz hproj s (Nat.pos_of_ne_zero h0) hdim L' M Θ hadj ha he' t hrel
  exact (htop E heE hw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hw.le)

omit alg ch in
private lemma pullbackCoeff_add_smul {g : Modification Y X} {A D : Divisor X}
    {E : Prime Y} {a b : ℝ} (ha : PullbackCoeff g A E a)
    (hb : PullbackCoeff g D E b) (s : ℝ) :
    PullbackCoeff g (A + s • D) E (a + s*b) := by
  obtain ⟨U, n, c, f, hU, hf, hc, rfl⟩ := ha
  obtain ⟨V, m, d, l, hV, hl, hd, rfl⟩ := hb
  refine ⟨U ⊓ V, n+m, Fin.append c (fun i => s * d i), Fin.append f l, ⟨hU, hV⟩,
    ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using hf j
    · intro j; simpa using hl j
  · intro P hP
    simp [hc P hP.1, hd P hP.2, Fin.sum_univ_add, Finset.mul_sum, mul_assoc]
  · simp [Fin.sum_univ_add, Finset.mul_sum, mul_assoc]

-- @proof budget:weights | 5973 | standard
/-- Nonnegative weights on any chosen members of the system sum to at
most the codimension if the weighted pair is lc at the component. The
inequality is strict when the pair is klt there. -/
theorem graphWeights (hp : p.Prime) (hx : IsNormal X.S) (hd : 0 < topologicalKrullDim X.S)
    (K B G : Divisor X) (hk : IsCanonical K) (he : 0 ≤ B) (hb : ∀ P, B P ≤ 1)
    (hr : RationalDiv B) (hc : QCartier (K+B)) (hf : FractionBound B G)
    (V : Set X.F) (hs : LinearSystem G V) (x : X.S) (hC : Component (BaseSet G V) x)
    (c : ℕ) (hcod : Order.coheight x = c) {r : ℕ}
    (D : Fin r → Divisor X) (b : Fin r → ℝ)
    (hm : ∀ i, 0 ≤ b i ∧ ∃ f ∈ V, Member G f (D i)) (strict : Bool)
    (hl : NearPoint K (B + ∑ i, b i • D i) x strict) :
    (∑ i, b i) ≤ (c : ℝ) ∧ (strict = true → (∑ i, b i) < (c : ℝ)) := by
  obtain ⟨Y, g, F, hg, -, -⟩ := buildGraph hp hx G V hs
  obtain ⟨⟨E, hxE, hFE⟩, horder⟩ :=
    graphOrder hp hx hd K B G hk he hb hr hc hf V hs x hC c hcod g F hg
  obtain ⟨-, d, ⟨L, hL, hpush, hpull⟩, hle⟩ := horder E hxE hFE
  obtain ⟨d', ⟨L', hL', hpush', hpull'⟩, hle', hlt'⟩ :=
    hl.2 Y hg.1 g E (by rw [hxE]; exact subset_closure (Set.mem_singleton x))
  have hcanon : L' = L :=
    (canonicalLift g hx hg.1 K hk).unique ⟨hL', hpush'⟩ ⟨hL, hpush⟩
  subst L'
  obtain ⟨M, hM, -⟩ := hg.2.2.2
  have hmem (i : Fin r) : ∃ w, F E ≤ w ∧ PullbackCoeff g (D i) E w := by
    obtain ⟨f, hf', hd'⟩ := (hm i).2
    obtain ⟨hn, -, hp'⟩ := hM f hf' _ hd'
    exact ⟨_, le_add_of_nonneg_right (hn E), hp' E⟩
  choose w hw hw' using hmem
  have hsums (s : Finset (Fin r)) : PullbackCoeff g (K+B+∑ i ∈ s, b i • D i) E
      (1 + L E - d + ∑ i ∈ s, b i * w i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hpull
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        add_comm (b a • D a), add_comm (b a * w a), ← add_assoc, ← add_assoc]
      exact pullbackCoeff_add_smul ih (hw' a) (b a)
  have hpfull := hsums Finset.univ
  rw [add_assoc K B] at hpfull
  have hval := (pullbackCoeffUnique hx hg.1 g E _ hl.1.2.2).unique hpfull hpull'
  have hlower : (∑ i, b i) * F E ≤ ∑ i, b i * w i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (hm i).1
  exact ⟨le_of_mul_le_mul_right (by linarith) hFE,
    fun htrue => lt_of_mul_lt_mul_right (by linarith [hlt' htrue]) hFE.le⟩

end

/-! ### Graph programs and charts (§14)

T is a fixed model of the common function field. Every chart carries an
identification with it, so orders, marks and prescriptions can be compared
without changing types. A chart need not be a point of failure. -/

include alg ch in
-- @proof graph:1 | 6260 | hard
/-- At a generic dlt crossing, primitive positive orders on the floor
parameters are realized by a single prime. Discrepancies of the new
subboundary and orders of functions with residual part avoiding the
stratum are the corresponding weighted sums. -/
theorem replaceFloors (hp : p.Prime) (hd : InRange p X)
    (hX : QFactorial X) (K B : Divisor X) (h : Dlt K B)
    {r : ℕ} (S : Fin r → Prime X) (hi : Function.Injective S)
    (x : X.S) (hc : Order.coheight x = r) (hr : 0 < r) (hx : SNCAt B x)
    (hf : ∀ i, B (S i) = 1 ∧ x ∈ (S i).locus)
    (w : Fin r → ℕ) (hw : ∀ i, 0 < w i)
    (hprim : ∀ m : ℕ, (∀ i, m ∣ w i) → m = 1) :
    ∃ (Y : Variety k) (a : Modification Y X) (F : Prime Y),
      IsNormal Y.S ∧ a.f F.val = x ∧
      (∀ i, PullbackCoeff a (S i).divisor F (w i)) ∧
      (∀ q : Fin r → ℝ, LogDiscrepancy a K
        (B - ∑ i, q i • (S i).divisor) F (∑ i, (w i : ℝ) * q i)) ∧
      ∀ (t : X.F) (d : Fin r → ℤ) (M : Divisor X),
        Principal (M + ∑ i, (d i : ℝ) • (S i).divisor) t → x ∉ support M →
        ord F (a.pull t) = ∑ i, (w i : ℤ) * d i := by
  exact weighted_crossing_prime hp hX K B h S hi x hc hr hx hf w hw hprim

-- @proof graph:2 | 6351 | standard
/-- The first homogeneous coordinate of a generated graph system beginning
with one vanishes to the maximum pole order of its rational coordinates,
with zero included among the candidates. -/
theorem coordinateOrder (E : Prime X) (u : Finset X.F) (hu : 1 ∈ u)
    (hne : 0 ∉ u) (d : ℤ) (he : ∀ f ∈ u, 0 ≤ d + ord E f)
    (hfree : ∃ f ∈ u, d + ord E f = 0) :
    IsGreatest ((fun f => -ord E f) '' (u : Set X.F)) d ∧ 0 ≤ d := by
  obtain ⟨f, hf, hz⟩ := hfree
  refine ⟨⟨⟨f, hf, (show -ord E f = d by omega)⟩, ?_⟩, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact neg_le_iff_add_nonneg.mpr (he g hg)
  · simpa [ord, Scheme.ord_one] using he 1 hu

variable {T : Variety k}

namespace Chart

end Chart

omit alg in
private theorem nonneg_over_prime (a : Modification Y W) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (S : Prime Y) (D : Prime W) (he : a.f S.val = D.val)
    (f : W.F) : 0 ≤ ord S (a.pull f) ↔ 0 ≤ ord D f := by
  have hs := primeStalkDVR hy S
  have hd : IsDiscreteValuationRing (W.S.presheaf.stalk (a.f S.val)) := by
    rw [he]
    exact primeStalkDVR hw D
  rw [ord, ord, ← he]
  constructor
  · intro h
    by_contra! hn
    have hf : f ≠ 0 := fun e => by simp [e, Scheme.ord_zero] at hn
    have hi : 1 ≤ W.S.ord f⁻¹ (a.f S.val) := by rw [Scheme.ord_inv]; omega
    obtain ⟨t, ht⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
      (le_trans (by decide : (0 : ℤ) ≤ 1) hi)
    have hnz : t ≠ 0 := fun e => (inv_ne_zero hf) (by simpa [e] using ht.symm)
    have hnon := (Scheme.mem_maximalIdeal_iff_one_le_ord hnz).mpr (by rw [ht]; exact hi)
    have hmap := map_nonunit (a.f.stalkMap S.val).hom t hnon
    have hnz' : a.f.stalkMap S.val t ≠ 0 := by
      intro e
      have hzero := a.pull_stalk S.val t
      rw [e, ht, map_zero, map_inv₀] at hzero
      exact (inv_ne_zero ((map_ne_zero_iff a.pull a.pull.injective).mpr hf)) hzero.symm
    have hhi := (Scheme.mem_maximalIdeal_iff_one_le_ord hnz').mp hmap
    rw [a.pull_stalk, ht, map_inv₀, Scheme.ord_inv] at hhi
    omega
  · intro h
    obtain ⟨t, rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr h
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_, a.pull_stalk S.val t⟩

-- @proof graph:4 | 6539 | hard
/-- On a bare chart, restoring the floor DVR to the complement ring
recovers the affine coordinate ring. The complement also contains a
function with a pole of order one on the missing divisor. -/
theorem restoreDVR (Z : Chart T) :
    Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1 := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  have hy : IsNormal Z.Y.S := Z.data.2.1.1.2.1.1
  have hs := primeStalkDVR hy Z.S
  have ht := primeStalkDVR hw Z.D
  have equiv (f : Z.W.F) : 0 ≤ ord Z.S (Z.a.pull f) ↔ 0 ≤ ord Z.D f :=
    nonneg_over_prime Z.a hy hw Z.S Z.D Z.image f
  constructor
  · ext f
    let g := Z.a.pull.symm (Z.ι f)
    have he : 0 ≤ Z.v f ↔ 0 ≤ ord Z.D g := by
      simpa [Chart.v, g] using equiv g
    simp only [Set.mem_sep_iff, he]
    change IsSection _ _ _ g ↔ (Z.ι f = 0 ∨ ∀ P, P ≠ Z.D → 0 ≤ ord P g) ∧ 0 ≤ ord Z.D g
    have hz : g = 0 ↔ Z.ι f = 0 := map_eq_zero_iff _ Z.a.pull.symm.injective
    by_cases h : g = 0
    · exact iff_of_true (.inl h) ⟨.inl (hz.mp h), by simp [h, ord, Scheme.ord_zero]⟩
    simp only [IsSection, h, false_or, ← hz, Finsupp.zero_apply, mul_zero, Int.floor_zero,
      add_zero]
    exact ⟨fun H => ⟨fun P _ => H P trivial, H Z.D trivial⟩,
      fun ⟨H, hD⟩ P _ => if e : P = Z.D then e.symm ▸ hD else H P e⟩
  · have := Z.affine
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (Z.Y.S.presheaf.stalk Z.S.val)
    let g : Z.W.F := Z.a.pull.symm ((germ Z.Y Z.S.val t)⁻¹)
    have hg : ord Z.S (Z.a.pull g) = -1 := by
      simp only [ord, g, RingEquiv.apply_symm_apply, Scheme.ord_inv,
        Scheme.ord_algebraMap_irreducible ht, germ]
    obtain ⟨s, hs0, hsd, hclear⟩ := clearOtherPoles hw Z.affine Z.D g
    have hsu : ord Z.S (Z.a.pull s) = 0 := by
      have h₁ := (equiv s).mpr hsd.ge
      have h₂ := (equiv s⁻¹).mpr (by simp [ord, Scheme.ord_inv, show Z.W.S.ord s Z.D.val = 0 from hsd])
      simp only [map_inv₀, ord, Scheme.ord_inv] at h₂
      exact le_antisymm (neg_nonneg.mp h₂) h₁
    have hg0 : Z.a.pull g ≠ 0 := fun e => by simp [e, ord, Scheme.ord_zero] at hg
    refine ⟨Z.ι.symm (Z.a.pull (s*g)), ?_, ?_⟩
    · rw [Chart.C, Set.mem_preimage, RingEquiv.apply_symm_apply]
      exact .inr fun P hP => by rw [RingEquiv.symm_apply_apply]; exact hclear P hP
    · rw [Chart.v, RingEquiv.apply_symm_apply, map_mul, ord,
        Scheme.ord_mul ((map_ne_zero_iff Z.a.pull Z.a.pull.injective).mpr hs0) hg0]
      change ((ord Z.S (Z.a.pull s) + ord Z.S (Z.a.pull g) : ℤ) : ℝ) = -1
      simp [hsu, hg]

omit alg ch in
theorem dimension_nat_in_range (hr : InRange p X) :
    ∃ n : ℕ, topologicalKrullDim X.S = n := by
  have hbot : topologicalKrullDim X.S ≠ ⊥ :=
    Order.krullDim_ne_bot_iff.mpr ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hlt : b < (p : ℕ∞) := WithBot.coe_lt_coe.mp (hb.trans_lt hr.2)
  lift b to ℕ using (hlt.trans (ENat.natCast_lt_top _)).ne
  exact ⟨b, hb.symm⟩

omit alg in
private theorem affineRing (Z : Chart T) :
    ∃ R : Subring T.F, Z.A = (R : Set T.F) ∧ ∀ t : k, scalar T t ∈ R := by
  obtain ⟨F, hF⟩ := (chartBase Z).1
  exact ⟨_, hF, fun t => Subring.subset_closure (.inl ⟨t, rfl⟩)⟩

include alg ch in
theorem complement_of_transition (hp : p.Prime) (hd : InRange p T) 
    (next : ∀ {X W : Variety k}, topologicalKrullDim X.S = topologicalKrullDim T.S → ∀ (hd : InRange p X)
    (a : Modification X W) (hW : IsAffine W.S) (K B : Divisor X) (S : Prime X)
    (h : NegativeFloor a K S B) (D : Prime W) (hD : a.f S.val = D.val)
    (hf : ¬ FlipExists a K (S.divisor+B)) (F : Finset X.F)
    (hF : (F : Set X.F) ⊆ Complement a D),
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s) (Z : Chart T)
    (hf : Z.Failed) : ¬FiniteType T Z.C := by
  rintro ⟨F, hF⟩
  have hsub : (F : Set T.F) ⊆ Z.C := by
    rw [hF]
    exact fun _ h => Subring.subset_closure (Or.inr h)
  have hfail : ¬FlipExists Z.a Z.K (Z.S.divisor + 0) := by simpa [Chart.Failed] using hf
  obtain ⟨Y, -, hY, s, -, hs0, -, hinv, hC⟩ :=
    next (chart_dim hp hd Z) ⟨hd.1, (chart_dim hp hd Z).trans_lt hd.2⟩ Z.a Z.affine Z.K 0 Z.S Z.data Z.D Z.image hfail
      (F.image Z.ι) (by
        rintro f hf'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf'
        exact hsub hx)
  obtain ⟨R, he, hs⟩ := affineRing Y
  have hle : Z.C ⊆ Z.ι ⁻¹' (R : Set Z.Y.F) := by
    rw [hF]
    apply (show Subring.closure _ ≤ R.comap Z.ι.toRingHom from Subring.closure_le.mpr ?_)
    rintro f (⟨t, rfl⟩ | h)
    · change Z.ι (scalar T t) ∈ R
      rw [Z.const]
      exact hs t
    · change Z.ι f ∈ R
      rw [he] at hY
      exact hY (Finset.mem_image.mpr ⟨f, h, rfl⟩)
  have hsub' : Complement Z.a Z.D ⊆ R := by
    intro f hf'
    have h := hle (a := Z.ι.symm f) (by simpa [Chart.C])
    simpa using h
  obtain ⟨heq, f, hf', hv⟩ := restoreDVR Y
  have hm : f ∈ Y.A := by
    rw [hC] at hf'
    obtain ⟨m, hm⟩ := hf'
    rw [he] at hinv ⊢
    have hmul := R.mul_mem (R.pow_mem hinv m) (hsub' hm)
    rwa [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul] at hmul
  rw [heq] at hm
  linarith [hm.2]

include alg in
private theorem dlt_subtract {K B A : Divisor X} (hf : QFactorial X) (h : Dlt K B)
    (ha : 0 ≤ A) (hle : A ≤ B) : Dlt K (B-A) := by
  have hx := h.1.2.1.1
  have rc := realCartierOfFactorial hf
  have compare (Y : Variety k) (hy : IsNormal Y.S) (a : Modification Y X) (P : Prime Y) :
      ∃ d u : ℝ, 0 ≤ d ∧ 0 ≤ u ∧ LogDiscrepancy a K B P d ∧ LogDiscrepancy a K (B-A) P (d+u) := by
    obtain ⟨d, ⟨L, hL, he, hd⟩, hpos⟩ := h.1.2.2 Y hy a P
    obtain ⟨G, hG, -⟩ := pullbackExists hx hy a A (rc _)
    refine ⟨d, G P, hpos, effectivePullback a hx hy A G (rc _) ha hG P, ⟨L, hL, he, hd⟩,
      L, hL, he, ?_⟩
    have hp' := pullbackCoeff_add_smul hd (hG P) (-1)
    rw [neg_one_smul, add_assoc K B, ← sub_eq_add_neg B A, neg_one_mul,
      show 1 + L P - d + -G P = 1 + L P - (d + G P) by ring] at hp'
    exact hp'
  obtain ⟨V, hs, hv⟩ := h.2
  refine ⟨⟨sub_nonneg.mpr hle, ⟨hx, h.1.2.1.2.1, rc _⟩, ?_⟩, V, ?_, ?_⟩
  · intro Y hy a P
    obtain ⟨d, u, hd, hu, -, hp⟩ := compare Y hy a P
    exact ⟨d+u, hp, add_nonneg hd hu⟩
  · intro x hx
    obtain ⟨hr, n, t, hn, ht, j, hj, he⟩ := hs x hx
    let f : {P : Prime X // (B-A) P ≠ 0 ∧ x ∈ P.locus} →
        {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} := fun P =>
      ⟨P.val, fun hB => P.property.1 (by
        rw [Finsupp.sub_apply, hB, le_antisymm ((hle P.val).trans_eq hB) (ha P.val), sub_self]),
        P.property.2⟩
    have hfinj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun R => R.val) e)
    exact ⟨hr, n, t, hn, ht, j ∘ f, hj.comp hfinj, fun P => he (f P)⟩
  · rintro Y hy a P ⟨L, hL, he, hp⟩
    obtain ⟨d, u, hd, hu, hd', M, hM, he', hp'⟩ := compare Y hy a P
    have heq := (canonicalLift a hx hy K h.1.2.1.2.1).unique ⟨hL, he⟩ ⟨hM, he'⟩
    subst M
    have ee := (pullbackCoeffUnique hx hy a P _ (rc _)).unique hp hp'
    exact hv Y hy a P ((show d = 0 by linarith) ▸ hd')

include alg in
/-- When the spanning floor coordinates of a nef dlt adjoint are positive
and rationally independent, an ample fractional part rules out zero
extremal degrees, so the adjoint is ample. -/
theorem nefIsAmpleOfLength (len : LengthOn X) (hX : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B A : Divisor X) (h : Dlt K B)
    (ha : Ample π A) (he : 0 ≤ A) (hb : A ≤ B) (hf : ∀ P, B P = 1 → A P = 0)
    {r : ℕ} (E : Fin r → Prime X) (hE : ∀ i, B (E i) = 1)
    (hs : ∀ D : Divisor X, RCartier D → ∃ t : Fin r → ℝ, NumEq π D (∑ i, t i • (E i).divisor))
    (a : Fin r → ℝ) (hi : Independent a) (hp' : ∀ i, 0 < a i)
    (heq : NumEq π (K+B) (∑ i, a i • (E i).divisor)) (hn : Nef π (K+B)) :
    Ample π (K+B) := by
  have hx := h.1.2.1.1
  have rc := realCartierOfFactorial hX
  let D := K + (B-A)
  have hD : D+A = K+B := by unfold D; rw [add_assoc, sub_add_cancel]
  by_contra hna
  have hnot : ¬ Nef π D := fun hD' => hna (by simpa [hD] using hD'.2 A ha 1 one_pos)
  have hup : Ample π (D + (2:ℝ) • A) := by
    rw [two_smul ℝ A, ← add_assoc, hD]
    simpa using hn.2 A ha 1 one_pos
  obtain ⟨t, ht, -, htnef, α, hα, hz, -⟩ :=
    first_parameter hπ hx hX D A 2 (by norm_num) hnot hup
  have hpos := (ampleConeCriterion π hπ hx _ (rc _)).mp ha _ hα.1 hα.2.1
  rw [Session1.cone_linear hx (rc _) (rc _) _ hα.1] at hz
  have ht1 : 1 ≤ t := by
    by_contra! hlt
    apply hna
    have e : D + t • A + (1-t) • A = K+B := by
      rw [add_assoc, ← add_smul, add_sub_cancel, one_smul, hD]
    exact e ▸ htnef.2 A ha (1-t) (sub_pos.mpr hlt)
  have hαD : α D < 0 := by linarith [mul_pos ht hpos]
  have hzero : α (K+B) = 0 := by
    have hge := Session1.cone_nonneg (rc _) ((nefCurveCriterion π hπ hx _ (rc _)).mp hn) hα.1
    refine le_antisymm ?_ hge
    rw [← hD]
    have hlin := Session1.cone_linear hx (rc D) (rc A) 1 hα.1
    rw [one_smul, one_mul] at hlin
    rw [hlin]
    linarith [mul_le_mul_of_nonneg_right ht1 hpos.le]
  let P (i : Fin r) := (E i).divisor
  have eval (β : CurveClass X) (hβ : β ∈ Cone π) (L : Divisor X)
      (b : Fin r → ℝ) (hb : NumEq π L (∑ i, b i • P i)) :
      β L = ∑ i, b i * β (P i) :=
    (Session1.cone_eq (rc L) (rc (∑ i, b i • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hb hv) hβ).trans (cone_sum hx hX hβ P b)
  have hsum := (eval α hα.1 (K+B) a heq).symm.trans hzero
  have hneg : ∃ i, α (P i) < 0 := by
    by_contra! hge
    have h0 (i) := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hp' j).le (hge j))).mp hsum i (Finset.mem_univ _)
    have hzP (i) := (mul_eq_zero.mp (h0 i)).resolve_left (hp' i).ne'
    obtain ⟨b, hb⟩ := hs A (rc _)
    rw [eval α hα.1 A b hb] at hpos
    simp [hzP] at hpos
  obtain ⟨i, hi'⟩ := hneg
  obtain ⟨n, hn, _⟩ := h.1.2.1.2.1
  obtain ⟨Z, _, _, ⟨u, hu, hZ⟩, hneg', _⟩ := len n hn hX π hπ
    K (B-A) (dlt_subtract hX h he hb) α hα
      ⟨E i, by rw [Finsupp.sub_apply, hf _ (hE i), hE i, sub_zero], hi'⟩ hαD
  have hdeg (L : Divisor X) : degree Z L = u * α L := by
    simpa [Curve.cls, rc] using congrFun hZ L
  have hu' : 0 < u := lt_of_le_of_ne hu (by
    intro e
    rw [hdeg, ← e, zero_mul] at hneg'
    linarith)
  have hrat (j : Fin r) : RationalDiv (P j) := by
    intro Q
    by_cases h : E j = Q
    · exact ⟨1, by simp [P, Prime.divisor, h]⟩
    · exact ⟨0, by simp [P, Prime.divisor, h]⟩
  choose v hv using fun j => Session5.ratDegree hx hX (hrat j) Z
  have hsum' : ∑ j, (v j:ℝ) * a j = 0 := by
    rw [← mul_zero u, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hv j, hdeg]; ring
  have qi := hv i
  rw [hdeg, hi v hsum' i, Rat.cast_zero] at qi
  exact (mul_neg_of_pos_of_neg hu' hi').ne qi

-- @proof graph:evaluation | 6749 | standard
/-- Sections of nonnegative multiples of an effective divisor, evaluated
without the grading variable, exhaust the functions regular off its support. -/
theorem ungradedSections (L : Divisor X) (hL : 0 ≤ L) (hi : IntegralDiv L) :
    (⋃ m : ℕ, {f : X.F | IsSection L ⊤ m f}) =
      {f | f = 0 ∨ ∀ P : Prime X, L P = 0 → 0 ≤ ord P f} := by
  exact ungradedSections_eq L hL hi

-- @proof graph:7 | 6765 | standard
/-- For either graph program the irrational data are now the adjoint
coordinates. Eliminating the common wall parameter against the rational
scaling vector again makes the two rational degree vectors proportional. -/
theorem graphWall {r : ℕ} (a : Fin r → ℝ) (hi : Independent a)
    (h v w : Fin r → ℚ) (s : ℝ)
    (hv : ∑ i, (a i - s * (h i : ℝ)) * (v i : ℝ) = 0)
    (hw : ∑ i, (a i - s * (h i : ℝ)) * (w i : ℝ) = 0) :
    ∀ i, (∑ j, h j * w j) * v i = (∑ j, h j * v j) * w i := by
  have hv' : (∑ i, (v i : ℝ) * a i) = s * ((∑ j, h j * v j : ℚ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← hv]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw' : (∑ i, (w i : ℝ) * a i) = s * ((∑ j, h j * w j : ℚ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← hw]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply independent_cross hi v w
  rw [hv', hw']
  ring

include alg in
/-- For a rationally independent positive exceptional adjoint and
rational scaling, the first wall has one negative ray and is strictly
below an ample upper parameter. The primes need only span on this base. -/
theorem markedWallOfLength (len : LengthOn X) (hf : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B H : Divisor X)
    (hb : Dlt K B) (ha : AmpleFraction π B) {r : ℕ}
    (E : Fin r → Prime X) (he : ∀ i, B (E i) = 1)
    (hs : ∀ D : Divisor X, RCartier D → ∃ c : Fin r → ℝ,
      NumEq π D (∑ i, c i • (E i).divisor))
    (a : Fin r → ℝ) (hi : Independent a) (hpos : ∀ i, 0 < a i)
    (h : Fin r → ℚ) (hk : NumEq π (K+B) (∑ i, a i • (E i).divisor))
    (hh : NumEq π H (-∑ i, (h i:ℝ) • (E i).divisor))
    (s : ℝ) (ht : 0 < s) (hu : Ample π (K+B+s • H)) (hn : ¬Nef π (K+B)) :
    ∃ (t : ℝ) (α : CurveClass X), 0 < t ∧ t < s ∧ Extremal π α ∧
      α (K+B) < 0 ∧ Nef π (K+B+t • H) ∧
      ∀ β ∈ Cone π, β (K+B+t • H) = 0 ↔ OnRay α β := by
  have hx := hb.1.2.1.1
  have rc := realCartierOfFactorial hf
  let D := K+B
  let A := D+s • H
  let P (i : Fin r) := (E i).divisor
  obtain ⟨t, htp, hts, hnef, α, hα, hα0, hface⟩ :=
    first_parameter hπ hx hf D H s ht hn hu
  have hDline (β : CurveClass X) (hβ : β ∈ Cone π) :
      β D = ∑ i, a i * β (P i) :=
    (Session1.cone_eq (rc D) (rc (∑ i, a i • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hk hv) hβ).trans (cone_sum hx hf hβ P a)
  have hline (β : CurveClass X) (hβ : β ∈ Cone π) :
      β H = -(∑ i, (h i:ℝ) * β (P i)) := by
    have heq := Session1.cone_eq (rc H) (rc (-∑ i, (h i:ℝ) • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hh hv) hβ
    have h₁ := Session1.cone_linear hx (rc 0) (rc (∑ i, (h i:ℝ) • P i)) (-1) hβ
    have hz := Session1.cone_linear hx (rc 0) (rc 0) 1 hβ
    simp at hz
    simpa [heq, hz, cone_sum hx hf hβ P (fun i => (h i:ℝ))] using h₁
  have hneg (β : CurveClass X) (hβ : Extremal π β) (hβ0 : β (D+t • H) = 0) :
      β D < 0 ∧ 0 < β H ∧ SeesFloor B β := by
    have hp' := (ampleConeCriterion π hπ hx A (rc _)).mp hu β hβ.1 hβ.2.1
    unfold A at hp'
    rw [Session1.cone_linear hx (rc _) (rc _) s hβ.1] at hp'
    rw [Session1.cone_linear hx (rc _) (rc _) t hβ.1] at hβ0
    have hH : 0 < β H := by
      by_contra! hn'
      linarith [mul_le_mul_of_nonpos_right hts.le hn']
    have hD : β D < 0 := by linarith [mul_pos htp hH]
    refine ⟨hD,hH,?_⟩
    obtain ⟨i,hi'⟩ : ∃ i, β (P i) < 0 := by
      by_contra! hpos'
      rw [hDline β hβ.1] at hD
      exact hD.not_ge (Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (hpos' i))
    exact ⟨E i,he i,hi'⟩
  have hdata := hneg _ hα hα0
  refine ⟨t,α,htp,hts,hα,hdata.1,hnef,hface ?_⟩
  have hratP (i : Fin r) : RationalDiv (P i) := by
    intro Q
    by_cases h' : E i = Q
    · exact ⟨1,by simp [P,Prime.divisor,h']⟩
    · exact ⟨0,by simp [P,Prime.divisor,h']⟩
  obtain ⟨n,hn',-⟩ := hb.1.2.1.2.1
  have data (β : CurveClass X) (hβ : Extremal π β) (hβ0 : β (D+t • H) = 0) :
      ∃ (u : ℝ) (v : Fin r → ℚ), 0 < u ∧ (∀ i, (v i:ℝ) = u * β (P i)) ∧
        ((∑ j, h j * v j : ℚ):ℝ) = -(u * β H) ∧
        ∑ i, (a i - t*(h i:ℝ)) * (v i:ℝ) = 0 := by
    obtain ⟨hD,_,hfl⟩ := hneg _ hβ hβ0
    obtain ⟨Z,-,-,⟨u,hu',e⟩,hneg',-⟩ :=
      len n hn' hf π hπ K B hb β hβ hfl hD
    have hdeg (L : Divisor X) : degree Z L = u * β L := by
      simpa [Curve.cls,rc] using congrFun e L
    have hu'' : 0 < u := lt_of_le_of_ne hu' (by
      intro e'
      rw [hdeg,← e',zero_mul] at hneg'
      linarith)
    choose v hv using fun i => Session5.ratDegree hx hf (hratP i) Z
    have hv' (i) : (v i:ℝ) = u * β (P i) := (hv i).symm.trans (hdeg _)
    refine ⟨u,v,hu'',hv',?_,?_⟩
    · rw [hline _ hβ.1,mul_neg,neg_neg,Finset.mul_sum]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [hv',mul_left_comm]
    · rw [Session1.cone_linear hx (rc _) (rc _) t hβ.1,hDline _ hβ.1,hline _ hβ.1] at hβ0
      calc
        _ = u * ((∑ i, a i * β (P i)) + t * (-(∑ i, (h i:ℝ) * β (P i)))) := by
          rw [mul_neg,← sub_eq_add_neg,Finset.mul_sum _ _ t,← Finset.sum_sub_distrib,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hv']; ring
        _ = 0 := by rw [hβ0,mul_zero]
  intro β hβ hβ0
  obtain ⟨u,v,hu',hv,he',hve⟩ := data _ hα hα0
  obtain ⟨w,z,hw',hz,hz',hze⟩ := data _ hβ hβ0
  have cross := graphWall a hi h v z t hve hze
  have eq (i : Fin r) : β (P i) * α H = α (P i) * β H := by
    have q := congrArg (fun x : ℚ => (x:ℝ)) (cross i)
    simp only [Rat.cast_mul, he', hv, hz, hz'] at q
    apply mul_left_cancel₀ (mul_ne_zero hu'.ne' hw'.ne')
    linarith
  refine ⟨β H / α H, (div_pos (hneg _ hβ hβ0).2.1 hdata.2.1).le, ?_⟩
  funext L
  obtain ⟨b,hb'⟩ := hs L (rc _)
  have eval (γ : CurveClass X) (hg : γ ∈ Cone π) : γ L = ∑ i, b i * γ (P i) :=
    (Session1.cone_eq (rc L) (rc (∑ i, b i • P i))
      (fun _ hv => Session1.degree_eq hx (rc _) (rc _) hb' hv) hg).trans (cone_sum hx hf hg P b)
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hdata.2.1.ne',
    eval _ hβ.1,eval _ hα.1,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,eq]; ring

-- @proof graph:8 | 6867 | standard
/-- The marked wall identity evaluated at the final floor gives a
strictly positive discrepancy margin from the auxiliary and point terms. -/
theorem wallMargin {r : ℕ} (w q b d τ z : Fin r → ℝ) (t l : ℝ)
    (hw : ∀ i, 0 < w i) (hl : 0 < l) (hz : ∀ i, 0 ≤ z i) (hp : ∃ i, 0 < z i)
    (ht : ∀ i, 0 ≤ τ i) (h : ∑ i, w i * (q i - b i - t*d i - τ i - l*z i) = 0) :
    (∑ i, w i*q i) - (∑ i, w i*b i) - t * (∑ i, w i*d i) =
      (∑ i, w i*τ i) + l * (∑ i, w i*z i) ∧
    0 < (∑ i, w i*τ i) + l * (∑ i, w i*z i) := by
  constructor
  · rw [← sub_eq_zero, ← h, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨j, hj⟩ := hp
    apply add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (ht i))
    exact mul_pos hl (Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hz i))
      ⟨j, Finset.mem_univ _, mul_pos (hw j) hj⟩)

omit alg in
private theorem chart_ideal (Z : Chart T) :
    0 ∈ Z.m ∧ (1 : T.F) ∉ Z.m ∧
    (∀ f ∈ Z.m, ∀ g ∈ Z.m, f - g ∈ Z.m) ∧
    (∀ f ∈ Z.A, ∀ g ∈ Z.m, f * g ∈ Z.m) := by
  obtain ⟨R, hR, _⟩ := affineRing Z
  have hx : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  refine ⟨⟨by rw [hR]; exact R.zero_mem, 0, not_isUnit_zero, by simp⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, t, ht, he⟩
    apply ht
    have h1 : t = 1 := by
      apply IsFractionRing.injective (Z.W.S.presheaf.stalk Z.w) Z.W.S.functionField
      simpa using he
    rw [h1]
    exact isUnit_one
  · rintro f ⟨hf, s, hs, es⟩ g ⟨hg, t, ht, et⟩
    have h₁ : s ∈ IsLocalRing.maximalIdeal _ := hs
    have h₂ : t ∈ IsLocalRing.maximalIdeal _ := ht
    refine ⟨by rw [hR] at hf hg ⊢; exact R.sub_mem hf hg,
      s-t, ?_, ?_⟩
    · exact (show s - t ∈ IsLocalRing.maximalIdeal _ from
        (IsLocalRing.maximalIdeal (Z.W.S.presheaf.stalk Z.w)).sub_mem h₁ h₂)
    rw [map_sub, es, et, map_sub, map_sub]
  · rintro f hf g ⟨hg, t, ht, et⟩
    obtain ⟨r, hr, -⟩ := regularInCodimensionOne hx ⊤ (Z.a.pull.symm (Z.ι f)) (by
      intro P hP
      rcases hf with hz | hn
      · simp [hz, ord]
      · simpa using hn P hP)
    let s := Z.W.S.presheaf.germ ⊤ Z.w trivial r
    have es : germ Z.W Z.w s = Z.a.pull.symm (Z.ι f) :=
      (Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.w) (U := ⊤) trivial r).trans hr
    refine ⟨by rw [hR] at hf hg ⊢; exact R.mul_mem hf hg,
      s*t, fun h => ht (isUnit_of_mul_isUnit_right h), ?_⟩
    rw [map_mul, es, et, map_mul, map_mul]

omit alg in
private theorem tower_character (Z : ℕ → Chart T) (hs : ∀ i, Transition (Z i) (Z (i+1)))
    (he : ∀ i, ∀ f ∈ (Z i).A, ∃ t : k, f - scalar T t ∈ (Z i).m) :
    ∃ χ : T.F → k, Character T (⋃ i, (Z i).A) χ ∧
      ∀ i, ∀ f ∈ (Z i).A, χ f = 0 ↔ f ∈ (Z i).m := by
  let := T.scalars
  let c := algebraMap k T.F
  have ha : Monotone (fun i => (Z i).A) := monotone_nat_of_le_succ fun i => (hs i).1
  have hm : Monotone (fun i => (Z i).m) :=
    monotone_nat_of_le_succ fun i => by rw [(hs i).2.1]; exact Set.inter_subset_right
  have unique (i) (f : T.F) (x y : k) (hx : f - c x ∈ (Z i).m)
      (hy : f - c y ∈ (Z i).m) : x = y := by
    obtain ⟨_, h1, hsub, hmul⟩ := chart_ideal (Z i)
    obtain ⟨R, hR, hc⟩ := affineRing (Z i)
    have h : c (x-y) ∈ (Z i).m := by
      rw [map_sub, show c x - c y = (f - c y) - (f - c x) by ring]
      exact hsub _ hy _ hx
    by_contra hn
    have hu := hmul (c (x-y)⁻¹) (by rw [hR]; exact hc _) _ h
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hn), map_one] at hu
    exact h1 hu
  let χ (f : T.F) : k :=
    if h : ∃ t : k, ∃ i, f - c t ∈ (Z i).m then h.choose else 0
  have eq (i) (f : T.F) (x : k) (hx : f - c x ∈ (Z i).m) : χ f = x := by
    have h : ∃ t : k, ∃ j, f - c t ∈ (Z j).m := ⟨x, i, hx⟩
    rw [show χ f = h.choose by simp only [χ, dite_eq_left h]]
    obtain ⟨j, hj⟩ := h.choose_spec
    exact unique (max j i) f _ _ (hm (le_max_left _ _) hj) (hm (le_max_right _ _) hx)
  have rep (i) (f : T.F) (hf : f ∈ (Z i).A) : f - c (χ f) ∈ (Z i).m := by
    obtain ⟨x, hx⟩ := he i f hf
    rw [eq i f x hx]
    exact hx
  refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
  · intro t
    apply eq 0 (c t) t
    rw [sub_self]
    exact (chart_ideal _).1
  · intro f hf g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    let n := max i j
    have hf' : f ∈ (Z n).A := ha (le_max_left _ _) hi
    have hg' : g ∈ (Z n).A := ha (le_max_right _ _) hj
    have hx := rep n f hf'
    have hy := rep n g hg'
    obtain ⟨hz, -, hsub, hmul⟩ := chart_ideal (Z n)
    have hadd (u) (hu : u ∈ (Z n).m) (v) (hv : v ∈ (Z n).m) : u+v ∈ (Z n).m := by
      simpa using hsub _ hu _ (hsub _ hz _ hv)
    constructor
    · apply eq n
      rw [map_add, add_sub_add_comm]
      exact hadd _ hx _ hy
    · apply eq n
      obtain ⟨R, hR, hc⟩ := affineRing (Z n)
      have h := hadd _ (hmul _ hf' _ hy) _ (hmul (c (χ g)) (by rw [hR]; exact hc _) _ hx)
      rw [map_mul]
      convert h using 1
      ring
  · intro i f hf
    constructor
    · intro h
      simpa only [h, map_zero, sub_zero] using rep i f hf
    · intro h
      apply eq i
      simpa only [map_zero, sub_zero] using h

-- @proof graph:9 | 6926 | hard
/-- If successive charts prescribe all bounded pole modules, the affine
and complement rings have the same union. The union of the marked local
rings is the localization of the first complement at the limiting character. -/
theorem cofinality (Z : ℕ → Chart T) (hs : ∀ i, Transition (Z i) (Z (i+1)))
    (hp : ∀ i : ℕ, ∀ f ∈ (Z 0).C, -((i:ℝ)+1) ≤ (Z 0).v f → f ∈ (Z (i+1)).A)
    (he : ∀ i, ∀ f ∈ (Z i).A, ∃ t : k, f - scalar T t ∈ (Z i).m) :
    (Z 0).C ⊆ (⋃ i, (Z i).A) ∧ (⋃ i, (Z i).A) = (⋃ i, (Z i).C) ∧
    ∃ χ : T.F → k, Character T (Z 0).C χ ∧
      (⋃ i, (Z i).R) = {f | ∃ d ∈ (Z 0).C, χ d ≠ 0 ∧ d*f ∈ (Z 0).C} := by
  let A := ⋃ i, (Z i).A
  have mono : Monotone (fun i => (Z i).A) := monotone_nat_of_le_succ fun i => (hs i).1
  have incl (i) : (Z i).A ⊆ (Z i).C := by rw [(restoreDVR _).1]; exact fun _ h => h.1
  have ha0 : (Z 0).C ⊆ A := by
    intro f hf
    obtain ⟨i, hi⟩ := exists_nat_gt (-(Z 0).v f)
    exact Set.mem_iUnion.mpr ⟨i+1, hp i f hf (by linarith)⟩
  have ha (i) : (Z i).C ⊆ A := by
    induction i with
    | zero => exact ha0
    | succ i ih =>
      obtain ⟨s, _, hs0, _, hi, hC⟩ := (hs i).2.2.1
      rw [hC]
      rintro f ⟨m, hm⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ih hm)
      let n := max j (i+1)
      have hj' : s^m*f ∈ (Z n).A := mono (le_max_left _ _) hj
      have hi' : s⁻¹ ∈ (Z n).A := mono (le_max_right _ _) hi
      obtain ⟨R, hR, _⟩ := affineRing (Z n)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [hR] at hj' hi' ⊢
      have hmul := R.mul_mem (R.pow_mem hi' m) hj'
      rwa [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul] at hmul
  obtain ⟨χ, hc, hz⟩ := tower_character Z hs he
  refine ⟨ha0, Set.Subset.antisymm (Set.iUnion_mono incl) (Set.iUnion_subset ha), χ,
    ⟨hc.1, fun _ hf _ hg => hc.2 _ (ha0 hf) _ (ha0 hg)⟩, ?_⟩
  let L := {f : T.F | ∃ d ∈ (Z 0).C, χ d ≠ 0 ∧ d*f ∈ (Z 0).C}
  have hc0 : χ 0 = 0 := by simpa [scalar] using hc.1 0
  have hc1 : χ 1 = 1 := by simpa [scalar] using hc.1 1
  have one : (1 : T.F) ∈ (Z 0).C :=
    .inr fun P _ => by simp [ord]
  have mul (x y : T.F) (hx : x ∈ (Z 0).C) (hy : y ∈ (Z 0).C) :
      x*y ∈ (Z 0).C := by
    let e := ((Z 0).ι.trans (Z 0).a.pull.symm)
    by_cases hx0 : x = 0
    · exact .inl (by simp [hx0])
    by_cases hy0 : y = 0
    · exact .inl (by simp [hy0])
    have hx' := hx.resolve_left ((map_ne_zero_iff _ (Z 0).ι.injective).mpr hx0)
    have hy' := hy.resolve_left ((map_ne_zero_iff _ (Z 0).ι.injective).mpr hy0)
    refine .inr fun P hP => ?_
    change 0 ≤ ord P (e (x*y))
    rw [map_mul, ord, Scheme.ord_mul ((map_ne_zero_iff e e.injective).mpr hx0)
      ((map_ne_zero_iff e e.injective).mpr hy0)]
    exact add_nonneg (hx' P hP) (hy' P hP)
  have mulL (x y : T.F) (hx : x ∈ L) (hy : y ∈ L) : x*y ∈ L := by
    obtain ⟨d, hd, hd', hdx⟩ := hx
    obtain ⟨e, he, he', hey⟩ := hy
    refine ⟨d*e, mul _ _ hd he, ?_, ?_⟩
    · rw [(hc.2 _ (ha0 hd) _ (ha0 he)).2]
      exact mul_ne_zero hd' he'
    · rw [mul_mul_mul_comm]
      exact mul _ _ hdx hey
  have invL (x : T.F) (hx : x ∈ L) (hx' : x ∈ A) (hn : χ x ≠ 0) : x⁻¹ ∈ L := by
    obtain ⟨d, hd, hd', hdx⟩ := hx
    refine ⟨d*x, hdx, ?_, ?_⟩
    · rw [(hc.2 _ (ha0 hd) _ hx').2]
      exact mul_ne_zero hd' hn
    · rwa [mul_assoc, mul_inv_cancel₀ (show x ≠ 0 by rintro rfl; exact hn hc0), mul_one]
  have hbase : (Z 0).C ⊆ L :=
    fun x hx => ⟨1, one, hc1.trans_ne one_ne_zero, by simpa using hx⟩
  have hstep (i) : (Z i).C ⊆ L := by
    induction i with
    | zero => exact hbase
    | succ i ih =>
      obtain ⟨s, hsC, hs0, hsA, hinv, hC⟩ := (hs i).2.2.1
      have hne : χ s ≠ 0 := by
        have h := (hc.2 s (ha i hsC) s⁻¹ (Set.mem_iUnion.mpr ⟨i+1, hinv⟩)).2
        rw [mul_inv_cancel₀ hs0, hc1] at h
        exact left_ne_zero_of_mul (h.symm.trans_ne one_ne_zero)
      have hpow (m : ℕ) : s⁻¹ ^ m ∈ L := by
        induction m with
        | zero => rw [pow_zero]; exact hbase one
        | succ m h => rw [pow_succ]; exact mulL _ _ h (invL _ (ih hsC) (ha i hsC) hne)
      rw [hC]
      rintro f ⟨m, hm⟩
      have h := mulL _ _ (hpow m) (ih hm)
      rwa [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs0), one_mul] at h
  refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) ?_
  · rintro f ⟨d, hd, hn, hdf⟩
    have hne := mt (hz i d hd).mp hn
    have hd0 : d ≠ 0 := fun h => hne (h ▸ hc0)
    have h := mulL _ _
      (invL _ (hstep i (incl i hd)) (Set.mem_iUnion.mpr ⟨i, hd⟩) hne)
      (hstep i (incl i hdf))
    rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at h
  · rintro f ⟨d, hd, hn, hdf⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha0 hd)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ha0 hdf)
    have hi' : d ∈ (Z (max i j)).A := mono (le_max_left _ _) hi
    exact Set.mem_iUnion.mpr ⟨max i j, d, hi', mt (hz _ d hi').mpr hn,
      mono (le_max_right _ _) hj⟩

/-! ### Thresholds and the limiting valuation (§16) -/

omit alg in
private theorem normal_regular (hy : Regular Y) : IsNormal Y.S :=
  ⟨fun _ => inferInstance, fun x => by
    have := hy x
    exact isIntegrallyClosed_of_isRegularLocalRing _⟩

omit alg in
private theorem strict_order (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (P : Prime X) (E : Prime Y) (he : a.f E.val = P.val) :
    ∀ f, ((fun u => (ord P u : ℝ)) ∘ a.pull.symm) f = 1 * (ord E f : ℝ) := by
  intro f
  simp only [Function.comp_apply,← a.ord_pull hx hy E P he,RingEquiv.apply_symm_apply,one_mul]

omit alg in
private theorem prime_test_eq (hx : IsNormal X.S) (P : Prime X) {K : Divisor X} {d : ℝ}
    (h : Test K 0 (fun u => (ord P u : ℝ)) d) : d = 1 := by
  obtain ⟨Y,hy,a,L,G,_,hl,hg,x,r,t,b,hc,hd,ht,hv,heq⟩ := h
  have hn := normal_regular hy
  obtain ⟨E,he,-⟩ := a.primeOver hx P
  have hh := strict_order hx hn a P E he
  have hdiv : Divisorial Y ((fun u => (ord P u : ℝ)) ∘ a.pull.symm) :=
    ⟨Y,hn,.identity Y,E,1,one_pos,hh⟩
  have hcenter := hdiv.center_unique hc (center_of_prime_order hn E one_pos hh)
  subst x
  have := primeStalkDVR hn E
  have h1 : r = 1 := by
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at hd
    exact_mod_cast hd.symm
  subst r
  have ht' : Irreducible (t 0) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [← ht, Set.range_eq_singleton (f := t) (y := t 0) (fun i => by rw [Subsingleton.elim i 0])]
  have hb := value_of_prime_order hn E one_pos hh hv
  rw [Finsupp.sub_apply,hl P E he,hg.pushesTo hx hn P E he,add_zero,sub_self,mul_zero] at hb
  have horder := hh (germ Y E.val (t 0))
  simp only [Function.comp_apply,ord,germ,Scheme.ord_algebraMap_irreducible ht',Int.cast_one,
    mul_one] at horder
  rw [heq,hb,zero_add,Finset.univ_unique,Finset.sum_singleton]
  exact horder

omit alg in
private theorem vanishing_value (P : Prime X) {D : Divisor X} (hd : D P = 0)
    {v : X.F → ℝ} (hv : Center X v P.val) : Value v D 0 := by
  let V : X.S.Opens := ⟨(support D)ᶜ,
    (show IsClosed (support D) from isClosed_biUnion_finset (fun _ _ => isClosed_closure)).isOpen_compl⟩
  have hm : P.val ∈ V := by
    intro h
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp h
    have hp : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
    have he : P = Q := by
      by_contra hn
      have hlt : P.val < Q.val :=
        ⟨hp, fun hge => hn (Subtype.ext ((show Q.val ⤳ P.val from hp).antisymm hge).eq.symm)⟩
      have hgt := Order.coheight_strictAnti hlt (by simp [Q.property])
      simp [P.property,Q.property] at hgt
    exact Finsupp.mem_support_iff.mp hQ (he ▸ hd)
  refine ⟨P.val,V,0,Fin.elim0,Fin.elim0,hv,hm,fun i => Fin.elim0 i,?_,by simp⟩
  intro Q hQ
  have hzero : D Q = 0 := by
    by_contra hn
    exact hQ (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩)
  simp [hzero]

include alg ch in
theorem discrepancy_prime (hp : p.Prime) (hx : IsNormal X.S) (P : Prime X)
    (K : Divisor X) (hk : IsCanonical K) (hK : RCartier (K+0)) :
    Discrepancy X (fun f => (ord P f : ℝ)) 1 := by
  let v : X.F → ℝ := fun f => ord P f
  have := primeStalkDVR hx P
  have hw : Weight X v := by
    refine ⟨by simp [v,ord],?_,?_,?_⟩
    · intro c
      letI := X.scalars
      have h : ord P (algebraMap k X.F c) = 0 := by
        by_cases hc : c = 0
        · simp [hc,ord]
        let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
        exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map f.hom) (Opens.mem_top _)
      change (ord P (algebraMap k X.F c):ℝ) = 0
      exact_mod_cast h
    · intro f g hf hg
      simp [v,ord,Scheme.ord_mul hf hg]
    · intro f g _ _ h
      change min (Scheme.ord f P.val : ℝ) (Scheme.ord g P.val : ℝ) ≤
        (Scheme.ord (f+g) P.val : ℝ)
      exact_mod_cast Scheme.ord_add (x := P.val) h
  have hc : Center X v P.val := center_of_prime_order hx P one_pos (fun u => (one_mul _).symm)
  refine ⟨K,⟨hx,hk,hK⟩,⟨hw,P.val,hc⟩,?_,?_⟩
  · exact fun _ ht => (prime_test_eq hx P ht).le
  intro d hd
  apply hd
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,a,_,hy,-⟩ := initialResolution hfrob hx
  have hn := normal_regular (Y := Y) hy
  obtain ⟨L,⟨hL,hpush⟩,-⟩ := canonicalLift a hx hn K hk
  obtain ⟨G,hG,_,hg⟩ := pullbackExists hx hn a _ hK
  obtain ⟨E,he,-⟩ := a.primeOver hx P
  have := primeStalkDVR hn E
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk E.val)
  have hstrict := strict_order hx hn a P E he
  have hcen := center_of_prime_order hn E one_pos hstrict
  refine ⟨Y,hy,a,L,G,hL,hpush,hG,E.val,1,fun _ => t,0,hcen,?_,?_,?_,?_⟩
  · simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (Y.S.presheaf.stalk E.val)
  · simpa only [Set.range_const] using ht.maximalIdeal_eq.symm
  · exact vanishing_value E (by
      rw [Finsupp.sub_apply,hpush P E he,hg P E he,add_zero,sub_self]) hcen
  · have horder := hstrict (germ Y E.val t)
    simp only [Function.comp_apply,ord,germ,Scheme.ord_algebraMap_irreducible ht,
      Int.cast_one,mul_one] at horder
    rw [zero_add,Finset.univ_unique,Finset.sum_singleton]
    exact horder.symm

include alg ch in
-- @proof pt:1 | 7529 | hard
/-- The bare floor order is divisorial and has fixed discrepancy equal
to its positive rational slope, including when the subboundary is negative. -/
theorem fixedDiscrepancy (hp : p.Prime) (Z : Chart T) :
    Z.PrimeOrder Z.v ∧ Z.Q Z.v Z.q ∧ 0 < Z.q := by
  have hx := Z.data.2.1.1.2.1.1
  have hk := Z.data.2.1.1.2.1.2.1
  have rc := realCartierOfFactorial Z.data.1
  have eq : Z.v ∘ Z.ι.symm = fun f => (ord Z.S f : ℝ) := by
    funext f
    simp [Chart.v]
  refine ⟨?_,?_,Z.slope.1⟩
  · unfold Chart.PrimeOrder
    rw [eq]
    exact ⟨Z.Y,hx,.identity Z.Y,Z.S,1,one_pos,fun f => (one_mul _).symm⟩
  · unfold Chart.Q
    rw [eq]
    refine ⟨1,1,discrepancy_prime hp hx Z.S Z.K hk (rc _),?_,by ring⟩
    obtain ⟨V,n,c,f,hV,hf,he⟩ := (rc Z.S.divisor).localData Z.S.val
    refine ⟨Z.S.val,V,n,c,f,center_of_prime_order hx Z.S one_pos (fun _ => (one_mul _).symm),
      hV,hf,he,?_⟩
    simpa [Prime.divisor] using he Z.S hV

omit alg in
lemma plt_subtract {K B D : Divisor X} (hq : QFactorial X) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (h : Plt K (B+D)) : Plt K B := by
  have hx := h.1.2.1.1
  have hrc := realCartierOfFactorial hq
  have pull (Y : Variety k) (hy : IsNormal Y.S) (a : Modification Y X) (E : Prime Y) :
      ∃ u, 0 ≤ u ∧ PullbackCoeff a D E u := by
    obtain ⟨G, hp, -⟩ := pullbackExists hx hy a D (hrc D)
    exact ⟨_, effectivePullback a hx hy D G (hrc D) hd hp E, hp E⟩
  refine ⟨⟨hb, ⟨hx, h.1.2.1.2.1, hrc _⟩, ?_⟩, ?_⟩
  · intro Y hy a E
    obtain ⟨d, ⟨L, hL, he, hp⟩, hd⟩ := h.1.2.2 Y hy a E
    obtain ⟨u, hu, hp'⟩ := pull Y hy a E
    refine ⟨d+u, ⟨L, hL, he, ?_⟩, add_nonneg hd hu⟩
    have hh := pullbackCoeff_add_smul hp hp' (-1)
    rw [neg_one_smul, ← add_assoc, add_neg_cancel_right, neg_one_mul,
      show 1 + L E - d + -u = 1 + L E - (d+u) by ring] at hh
    exact hh
  · rintro Y hy a E hE d ⟨L, hL, he, hp⟩
    obtain ⟨u, hu, hp'⟩ := pull Y hy a E
    have hh := pullbackCoeff_add_smul hp hp' 1
    rw [one_smul, add_assoc K B, one_mul] at hh
    have hd : LogDiscrepancy a K (B+D) E (d-u) :=
      ⟨L, hL, he, by rw [show 1 + L E - (d-u) = 1 + L E - d + u by ring]; exact hh⟩
    exact (h.2 Y hy a E hE (d-u) hd).trans_le (sub_le_self _ hu)

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y : Variety k}

private def divisorial_order (a : Modification Y X) (P : Prime Y) : X.F → ℝ :=
  fun f => ord P (a.pull f)

private theorem divisorial_weight (hy : IsNormal Y.S) (a : Modification Y X) (P : Prime Y) :
    Weight X (divisorial_order a P) := by
  refine ⟨by simp [divisorial_order,ord],fun c => ?_,?_,?_⟩
  · change (ord P (a.pull (algebraMap k X.F c)) : ℝ) = 0
    rw [a.pull_constants]
    by_cases hc : c = 0
    · simp [hc,ord]
    let g := (Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop
    exact Int.cast_eq_zero.mpr
      (Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map g.hom) (Opens.mem_top _))
  · intro f g hf hg
    simp only [divisorial_order,ord,map_mul,
      Scheme.ord_mul ((map_ne_zero a.pull).mpr hf) ((map_ne_zero a.pull).mpr hg),Int.cast_add]
  · intro f g hf hg hfg
    simp only [divisorial_order,ord,map_add]
    have := primeStalkDVR hy P
    exact_mod_cast Scheme.ord_add (x := P.val) (show a.pull f + a.pull g ≠ 0 from by
      rw [← map_add]; exact (map_ne_zero a.pull).mpr hfg)

private theorem lower_on_span {v : X.F → ℝ} (hw : Weight X v) {I : Finset X.F} {m : ℝ}
    (hm : ∀ f ∈ I, m ≤ v f) {g : X.F} (hg : g ∈ Submodule.span k (I : Set X.F))
    (hg0 : g ≠ 0) : m ≤ v g := by
  induction hg using Submodule.span_induction with
  | mem f hf => exact hm f hf
  | zero => exact (hg0 rfl).elim
  | add a b _ _ ha hb =>
    by_cases h : a = 0
    · rw [h,zero_add] at hg0 ⊢
      exact hb hg0
    by_cases h' : b = 0
    · rw [h',add_zero] at hg0 ⊢
      exact ha hg0
    exact (le_min (ha h) (hb h')).trans (hw.2.2.2 a b h h' hg0)
  | smul c a _ ha =>
    rw [Algebra.smul_def] at hg0 ⊢
    obtain ⟨hc,h⟩ := mul_ne_zero_iff.mp hg0
    rw [hw.2.2.1 _ _ hc h,hw.2.1 c,zero_add]
    exact ha h

theorem prime_minimum (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (v : X.F → ℝ) :
    IsLeast {r | ∃ f ∈ I, f ≠ 0 ∧ r = v f} (idealOrder I v) := by
  obtain ⟨t,ht,hmin⟩ := I.exists_min_image v hi
  have h : IsLeast {r | ∃ f ∈ I, f ≠ 0 ∧ r = v f} (v t) := by
    refine ⟨⟨t,ht,fun e => hz (e ▸ ht),rfl⟩,?_⟩
    rintro _ ⟨f,hf,-,rfl⟩
    exact hmin f hf
  have he : idealOrder I v = v t := h.csInf_eq
  rw [he]
  exact h

private theorem snc_truncate {D G : Divisor X} {x : X.S}
    (h : SNCAt D x) (hG : ∀ P, G P ≠ 0 → D P ≠ 0) : SNCAt G x := by
  obtain ⟨hx,n,t,hd,hs,j,hj,he⟩ := h
  let e : {P : Prime X // G P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} := fun P => ⟨_,hG _ P.property.1,P.property.2⟩
  exact ⟨hx,n,t,hd,hs,j ∘ e,hj.comp (fun _ _ h => Subtype.ext (congrArg (fun p : {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} => p.val) h)),
    fun P => he (e P)⟩

end

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X W Y T U : Variety k}

private theorem function_system (hx : IsNormal X.S) (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t) :
    LinearSystem (0 : Divisor X) (Submodule.span k (I : Set X.F)) := by
  have hzero : Cartier (0 : Divisor X) := (Session1.restrict_zero (𝟙 X.S)).1
  obtain ⟨s,hs⟩ := hi
  refine ⟨⟨1,one_pos,by simpa using hzero⟩, ⟨⟨s,Submodule.subset_span hs,
    fun e => hz (e ▸ hs)⟩,?_⟩,fun f hf hf0 => ?_⟩
  · obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (Submodule.fg_span (R := k) I.finite_toSet)
    refine ⟨n,g,fun z => ?_⟩
    change z ∈ Submodule.span k (I : Set X.F) ↔ _
    rw [← hg, Submodule.mem_span_range_iff_exists_fun k]
    simp_rw [Algebra.smul_def,eq_comm (a := z)]
  · obtain ⟨G,hG,-⟩ := principalExists f hf0
    refine ⟨G,by simpa using hG,fun P => ?_⟩
    rw [Finsupp.zero_apply,hG.2]
    refine lower_on_span (divisorial_weight hx (.identity X) P) (m := 0) ?_ hf hf0
    intro t ht
    have ht0 : t ≠ 0 := fun e => hz (e ▸ ht)
    exact (show 0 ≤ (ord P t:ℝ) by
      simpa using (unroundedSectionTest _ _ _ _ ht0).mp (ha t ht) P trivial)

private theorem function_base (hx : IsNormal X.S) (I : Finset X.F)
    {x : X.S} (h : ∀ g ∈ I, ∃ t : X.S.presheaf.stalk x, ¬ IsUnit t ∧ germ X x t = g) :
    x ∈ BaseSet (0 : Divisor X) (Submodule.span k (I : Set X.F)) := by
  have hstalk (f : X.F) (hf : f ∈ Submodule.span k (I : Set X.F)) :
      ∃ t ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk x), germ X x t = f := by
    induction hf using Submodule.span_induction with
    | mem f hf => exact h f hf
    | zero => exact ⟨0,Ideal.zero_mem _,map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu,rfl⟩ := ha
      obtain ⟨v,hv,rfl⟩ := hb
      exact ⟨_,Ideal.add_mem _ hu hv,map_add _ _ _⟩
    | smul c f _ hf =>
      obtain ⟨u,hu,rfl⟩ := hf
      let z := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
      let v := X.S.presheaf.germ ⊤ x trivial z
      have hv : germ X x v = algebraMap k X.F c :=
        X.S.algebraMap_germ_eq_germToFunctionField trivial z
      exact ⟨_,Ideal.mul_mem_left _ v hu,by rw [map_mul,hv,Algebra.smul_def]⟩
  intro f hf D hd
  obtain ⟨u,hu,huf⟩ := hstalk f hf
  have hp : Principal D f := by simpa using hd.1
  by_contra hn
  let V : X.S.Opens := ⟨(support D)ᶜ,(support_closed D).isOpen_compl⟩
  obtain ⟨a,ha⟩ := Session1.germ_unit_of_order_zero hx (V := V) hn f hp.1 (by
    intro P hP
    have he : D P = 0 := by_contra fun hne => hP (support_of_coeff hne)
    exact Int.cast_eq_zero (α := ℝ) |>.mp ((hp.2 P).symm.trans he))
  have eq : u = a := (IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField)
    (huf.trans ha.2.symm)
  exact hu (eq.symm ▸ ha.1)

private theorem graph_value (hx : IsNormal X.S) (I : Finset X.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    {a : Modification Y X} {D : Divisor Y}
    (hg : GraphModel (0 : Divisor X) (Submodule.span k (I : Set X.F)) a D)
    (v : X.F → ℝ) (hv : Centered X v) :
    Value (v ∘ a.pull.symm) D (idealOrder I v) := by
  obtain ⟨hy,_,_,M,hM,hfree⟩ := hg
  have hvalue (f : X.F) (hf : f ∈ Submodule.span k (I : Set X.F)) (h0 : f ≠ 0)
      (P : Prime Y) : D P + M f P = (ord P (a.pull f) : ℝ) ∧ 0 ≤ M f P := by
    obtain ⟨H,hH⟩ := (function_system hx I hi hz ha).2.2 _ hf h0
    obtain ⟨hm,_,hpull⟩ := hM f hf H hH
    have hpr : Principal H f := by simpa using hH.1
    exact ⟨(hpull P).unique (Bounded.coeffPrincipal hpr) hx,hm P⟩
  obtain ⟨hw,x,hx'⟩ := hv.pull a
  obtain ⟨t,ht,ht0,hn⟩ := hfree x
  let U : Y.S.Opens := ⟨(support (M t))ᶜ,(support_closed _).isOpen_compl⟩
  have hU : x ∈ U := hn
  have hD (P : Prime Y) (h : P.val ∈ U) : D P = (ord P (a.pull t) : ℝ) := by
    have hm : M t P = 0 := by_contra fun h' => h (support_of_coeff h')
    simpa [hm] using (hvalue t ht ht0 P).1
  have he : idealOrder I v = v t := by
    have hmin := prime_minimum I hi hz v
    refine le_antisymm
      (lower_on_span hv.1 (fun f hf => hmin.2 ⟨f,hf,fun e => hz (e ▸ hf),rfl⟩) ht ht0) ?_
    obtain ⟨f,hf,hf0,hval⟩ := hmin.1
    have he : (v ∘ a.pull.symm) (a.pull (f / t)) = v f - v t := by
      simp only [Function.comp_apply,RingEquiv.symm_apply_apply,div_eq_mul_inv,
        hv.1.2.2.1 f _ hf0 (inv_ne_zero ht0),hv.1.inverse,sub_eq_add_neg]
    rw [hval,← sub_nonneg,← he]
    obtain ⟨u,hu⟩ := Session1.germ_of_order_nonneg hy hU (a.pull (f/t)) (by
      intro P hP
      rw [map_div₀,ord,Scheme.ord_div _ ((map_ne_zero a.pull).mpr hf0)
        ((map_ne_zero a.pull).mpr ht0)]
      obtain ⟨h₁,h₂⟩ := hvalue _ (Submodule.subset_span hf) hf0 P
      have hbound : (ord P (a.pull t) : ℝ) ≤ ord P (a.pull f) := by linarith [hD P hP]
      exact sub_nonneg.mpr (Int.cast_le.mp hbound))
    rw [← hu]
    exact hx'.nonneg hw _
  exact ⟨x,U,1,fun _ => 1,fun _ => a.pull t,hx',hU,
    fun _ => (map_ne_zero a.pull).mpr ht0,fun P hp => by simpa using hD P hp,by simpa using he⟩


private theorem graph_minimum (hx : IsNormal X.S) (I : Finset X.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    {a : Modification Y X} {D : Divisor Y}
    (hg : GraphModel (0 : Divisor X) (Submodule.span k (I : Set X.F)) a D)
    (b : Modification T Y) (c : Modification T X) (he : b.f ≫ a.f = c.f)
    (ht : IsNormal T.S) (E : Prime T) :
    PullbackCoeff b D E (idealOrder I (divisorial_order c E)) := by
  obtain ⟨hy,hq,-,M,hM,hfree⟩ := hg
  obtain ⟨d,hd,-⟩ := pullbackCoeffUnique hy ht b E D (Bounded.qCartierReal hq)
  let v := divisorial_order c E
  have hmin := prime_minimum I hi hz v
  have hvalue (t : X.F) (ht' : t ∈ Submodule.span k (I : Set X.F)) (ht0 : t ≠ 0) :
      d ≤ v t ∧ (b.f E.val ∉ support (M t) → d = v t) := by
    obtain ⟨H,hH⟩ := (function_system hx I hi hz ha).2.2 _ ht' ht0
    obtain ⟨hm,hc,hpull⟩ := hM t ht' H hH
    have hpr : Principal H t := by simpa using hH.1
    have hcar : RCartier H := Session1.realCartier
      (fun _ => ⟨⊤,t,trivial,ht0,fun P _ => hpr.2 P⟩)
    have hr := Session1.realCartier hc.1
    obtain ⟨w,hw,-⟩ := pullbackCoeffUnique hy ht b E _ hr
    have heq : d + w = v t :=
      ((pullCoeffComposite he hx hy hcar hpull E _).mp
        (Bounded.coeffAdd hd hw)).unique (Bounded.coeffPrincipal hpr) hx
    refine ⟨heq ▸ le_add_of_nonneg_right (Bounded.coeffNonneg hy ht hr hm hw), fun h => ?_⟩
    let U : Y.S.Opens := ⟨(support (M t))ᶜ,(support_closed _).isOpen_compl⟩
    have hw' : PullbackCoeff b (M t) E 0 := by
      refine ⟨U,0,Fin.elim0,Fin.elim0,h,fun i => Fin.elim0 i,fun P hP => ?_,by simp⟩
      have h0 : M t P = 0 := by_contra fun hne => hP (support_of_coeff hne)
      simp [h0]
    rwa [hw.unique hw' hy,add_zero] at heq
  have hle : d ≤ idealOrder I v := by
    obtain ⟨f,hf,hf0,h⟩ := hmin.1
    rw [h]
    exact (hvalue _ (Submodule.subset_span hf) hf0).1
  have hge : idealOrder I v ≤ d := by
    obtain ⟨g,hg,hg0,hn⟩ := hfree (b.f E.val)
    rw [(hvalue g hg hg0).2 hn]
    exact lower_on_span (divisorial_weight ht c E)
      (fun f hf => hmin.2 ⟨f,hf,fun e => hz (e ▸ hf),rfl⟩) hg hg0
  exact (le_antisymm hle hge) ▸ hd

private def IdealPrincipalization (a : Modification Y X) (I : Finset X.F)
    (H : Divisor Y) : Prop :=
  ∀ (T : Variety k), IsNormal T.S → ∀ (b : Modification T Y) (c : Modification T X),
    b.f ≫ a.f = c.f → ∀ P : Prime T,
      PullbackCoeff b H P (idealOrder I (divisorial_order c P))

private theorem order_on_model {a : Modification Y X} {I : Finset X.F} {H : Divisor Y}
    (hy : IsNormal Y.S) (h : IdealPrincipalization a I H) (P : Prime Y) :
    H P = idealOrder I (divisorial_order a P) :=
  (identityCoeff _ _ (h Y hy (.identity Y) a (Category.id_comp _) P)).symm

private theorem compare_discrepancies [PerfectField k]
    {K B : Divisor X} (h : SubPair K B) {a : Modification Y X} (hy : IsNormal Y.S)
    (b : Modification T Y) (c : Modification T X) (he : b.f ≫ a.f = c.f)
    (ht : IsNormal T.S) (P : Prime Y) (Q : Prime T) (hq : b.f Q.val = P.val)
    {r d : ℝ} (hr : LogDiscrepancy c K B Q r) (hd : LogDiscrepancy a K B P d) :
    r = d := by
  obtain ⟨L,hL,hl,hk⟩ := hd
  obtain ⟨N,hN,hn,hq'⟩ := hr
  obtain ⟨N',⟨hN',hn'⟩,-⟩ := canonicalLift b hy ht L hL
  have en := (canonicalLift c h.1 ht K h.2.1).unique ⟨hN,hn⟩
    ⟨hN', PushesTo.compose he h.1 hy hl hn'⟩
  subst N'
  obtain ⟨G,hG,hcg,-⟩ := pullbackExists h.1 hy a _ h.2.2
  have hh := Bounded.coeffSource hy ht hcg
    ((pullCoeffComposite he h.1 hy h.2.2 hG Q _).mpr hq') P hq
  rw [hn' P Q hq] at hh
  linarith only [hh,hk.unique (hG P) h.1]

private theorem threshold_lower [IsAlgClosed k]
    (f : X.S ⟶ U.S) {I : Finset X.F}
    {K B : Divisor X} (h : SubPair K B)
    {a : Modification Y X} {L G H : Divisor Y} {s : ℝ}
    (hy : Regular Y) (hL : IsCanonical L) (hl : PushesTo a L K)
    (hG : PullsTo a (K+B) (L+G)) (hH : IdealPrincipalization a I H)
    (hs : ∀ x, SNCAt (G+s • H) x)
    (hbound : ∀ P : Prime Y, f (a.f P.val) = genericPoint U.S → G P + s * H P ≤ 1) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧
      ∀ (M : Variety k), IsNormal M.S → ∀ (b : Modification M X) (E : Prime M),
        f (b.f E.val) ∈ V → ∀ d, LogDiscrepancy b K B E d →
          s * idealOrder I (divisorial_order b E) ≤ d := by
  let D := G+s • H
  let R : Divisor Y := D.mapRange (fun c => min c 1) (min_eq_left zero_le_one)
  have hR (P : Prime Y) : R P = min (D P) 1 := rfl
  have he (P) (h : R P ≠ 0) : D P ≠ 0 := fun e => h (by simp [hR,e])
  have hlc : SubLC L R :=
    (sncSubLC L R ⟨hy.normal,hL,hy.realCartier _⟩
      (fun x => snc_truncate (hs x) he)).mpr fun P => min_le_right _ _
  let F := D.support.filter (fun P => R P ≠ D P)
  obtain ⟨V,hV,havoid⟩ := removeVertical (a.f ≫ f) F (by
    intro P hP hhor
    have hh : D P ≤ 1 := hbound P hhor
    exact (Finset.mem_filter.mp hP).2 (min_eq_left hh))
  refine ⟨V,hV,fun M hm b E hE d hd => ?_⟩
  obtain ⟨Z,c,q,hz,hcomm⟩ := commonModel h.1 a b
  let u := Resolution.compose a c
  obtain ⟨Q,hQ,-⟩ := q.primeOver hm E
  have hi : idealOrder I (divisorial_order u Q) = idealOrder I (divisorial_order b E) := by
    congr 1
    funext t
    unfold divisorial_order
    rw [← q.ord_pull hm hz Q E hQ, b.pull_comp q u hcomm.symm]
  have horder := hH Z hz c u rfl Q
  rw [hi] at horder
  let W := (a.f ≫ f) ⁻¹ᵁ V
  have hmem : c.f Q.val ∈ W := by
    change f ((c.f ≫ a.f) Q.val) ∈ V
    rw [hcomm,Scheme.Hom.comp_apply,hQ]
    exact hE
  have hagree (P : Prime Y) (hP : P.val ∈ W) : R P = D P := by
    by_contra hne
    have hne' : D P ≠ 0 := fun e => hne (by simp [hR,e])
    have hp : P ∈ F := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne',hne⟩
    exact Set.disjoint_left.mp (havoid P hp) (subset_closure (Set.mem_singleton _)) hP
  obtain ⟨r,⟨N,hN,hn,hR'⟩,hr⟩ := hlc.2 Z hz c Q
  have hp : PullbackCoeff c (L+G+s • H) Q (1 + N Q - r) := by
    obtain ⟨O,n,z,g,ho,hg,hg',heq⟩ := hR'
    refine ⟨W ⊓ O,n,z,g,⟨hmem,ho⟩,hg,fun P hP => ?_,heq⟩
    rw [add_assoc]
    change (L + D) P = _
    rw [← hg' P hP.2]
    simp only [Finsupp.add_apply,hagree P hP.1]
  let t := s * idealOrder I (divisorial_order b E)
  have hlower : LogDiscrepancy u K B Q (r+t) := by
    refine ⟨N,hN,PushesTo.compose rfl h.1 hy.normal hl hn,?_⟩
    apply (pullCoeffComposite rfl h.1 hy.normal h.2.2 hG Q _).mp
    have hsub := Bounded.coeffLinear hp horder (-s)
    rw [neg_smul,← sub_eq_add_neg,add_sub_cancel_right] at hsub
    convert hsub using 1
    unfold t
    ring
  have ht := compare_discrepancies h hm q u hcomm.symm hz E Q hQ hlower hd
  exact (le_add_of_nonneg_left hr : t ≤ r+t).trans_eq ht

private theorem rational_pullback {D : Divisor X} (hx : IsNormal X.S)
    (hd : RationalDiv D) {a : Modification Y X} {P : Prime Y} {d : ℝ}
    (h : PullbackCoeff a D P d) : ∃ r : ℚ, d = (r : ℝ) := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  have hrat (q : ℚ) : φ (q:ℝ) = q := by
    have hh := φ.map_smul q (1:ℝ)
    simpa [← Rat.cast_smul_eq_qsmul ℝ,hφ] using hh
  have hcast {n : ℕ} (c : Fin n → ℝ) (m : Fin n → ℤ) :
      (φ (∑ i, c i * (m i : ℝ)) : ℝ) = ∑ i, (φ (c i) : ℝ) * m i := by
    rw [map_sum,Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (c i),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,mul_comm]
  refine ⟨φ d,h.unique ?_ hx⟩
  obtain ⟨V,n,c,g,hv,hg,he,hh⟩ := h
  refine ⟨V,n,fun i => φ (c i),g,hv,hg,fun Q hQ => ?_,?_⟩
  · rw [← hcast c (fun i => ord Q (g i)),← he Q hQ]
    obtain ⟨t,ht⟩ := hd Q
    rw [ht,hrat]
  · rw [hh,hcast c (fun i => ord P (a.pull (g i)))]

private theorem threshold_ratio [IsAlgClosed k]
    {I : Finset X.F} (hi : I.Nonempty) (hz : 0 ∉ I)
    (f : X.S ⟶ U.S) {K B : Divisor X} (h : SubPair K B) (hk : Klt K B) (hr : RationalDiv B)
    {a : Modification Y X} {L G H : Divisor Y}
    (hy : Regular Y) (hL : IsCanonical L) (hl : PushesTo a L K)
    (hG : PullsTo a (K+B) (L+G)) (hH : IdealPrincipalization a I H)
    (hs : ∀ t : ℝ, ∀ x, SNCAt (G+t • H) x)
    (hp : ∃ P : Prime Y, f (a.f P.val) = genericPoint U.S ∧ 0 < H P) :
    ∃ (P : Prime Y) (s : ℚ), f (a.f P.val) = genericPoint U.S ∧
      0 < s ∧ 0 < H P ∧ LogDiscrepancy a K B P (s * H P) ∧
      ∀ E : Prime Y, f (a.f E.val) = genericPoint U.S → G E + s * H E ≤ 1 := by
  have hu : ∀ E, G E < 1 :=
    (kltOnResolution K B h a hy.normal L G hL hl hG (by simpa using hs 0)).mp hk
  let F := H.support.filter fun P => f (a.f P.val) = genericPoint U.S ∧ 0 < H P
  have mem (P : Prime Y) (he : f (a.f P.val) = genericPoint U.S) (h : 0 < H P) : P ∈ F :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h.ne',he,h⟩
  obtain ⟨Q,hQ,hQ'⟩ := hp
  obtain ⟨P,hP,hmin⟩ := F.exists_min_image (fun P => (1-G P) / H P) ⟨Q,mem Q hQ hQ'⟩
  obtain ⟨-,he,hpos⟩ := Finset.mem_filter.mp hP
  obtain ⟨l,hl'⟩ := Session5.ratOfCanonical hL P
  obtain ⟨d,hd⟩ := rational_pullback h.1 (Session5.ratAdd
    (Session5.ratOfCanonical h.2.1) hr) (hG P)
  obtain ⟨t,-,-,ht⟩ := (prime_minimum I hi hz (divisorial_order a P)).1
  have hv : H P = (ord P (a.pull t) : ℝ) := (order_on_model hy.normal hH P).trans ht
  let s := (1+l-d) / (ord P (a.pull t) : ℚ)
  have hsv : (s:ℝ) = (1-G P) / H P := by
    unfold s
    push_cast
    rw [← hl',← hd,Finsupp.add_apply,hv]
    ring
  have hspos : 0 < (s:ℝ) := hsv.symm ▸ div_pos (sub_pos.mpr (hu P)) hpos
  refine ⟨P,s,he,by exact_mod_cast hspos,hpos,⟨L,hL,hl,?_⟩,fun E hE => ?_⟩
  · rw [hsv,div_mul_cancel₀ _ hpos.ne',show 1 + L P - (1 - G P) = (L+G) P by
      rw [Finsupp.add_apply]; ring]
    exact hG P
  by_cases h0 : 0 < H E
  · have hle : (s:ℝ) * H E ≤ 1-G E := (le_div_iff₀ h0).mp (hsv.trans_le (hmin E (mem E hE h0)))
    linarith
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hspos.le (le_of_not_gt h0))).trans
    (hu E).le

end

include alg ch in
private theorem discrete_at_threshold (hp : p.Prime)
    (K B : Divisor X) (h : SubPair K B)
    (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    (v : X.F → ℝ) (hr : ∀ f, ∃ q : ℚ, v f = q)
    (s : ℝ) (hv : PairDiscrepancy K B v (s * idealOrder I v))
    (x : X.S) (hc : Center X v x)
    (ho : ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (P : Prime Y),
      a.f P.val ⤳ x → ∀ d, PairDiscrepancy K B (divisorial_order a P) d →
        s * idealOrder I (divisorial_order a P) ≤ d) : Discrete v := by
  letI := X.scalars
  let V := Submodule.span k (I : Set X.F)
  obtain ⟨W,g,D,hg,_,_⟩ := buildGraph hp h.1 0 V (function_system h.1 I hi hz ha)
  have hw := hg.1
  obtain ⟨N,⟨hN,hn⟩,-⟩ := canonicalLift g h.1 hw K h.2.1
  obtain ⟨A,hA,hA',-⟩ := pullbackExists h.1 hw g _ h.2.2
  have hpair : SubPair N (A-N) := ⟨hw,hN,by simpa using hA'⟩
  have hrD := Bounded.qCartierReal hg.2.1
  obtain ⟨Y,b,L,G,H,hy,hL,hl,hG,hH,hs⟩ := Session3.resolvePencil hp hpair D hrD
  let a := Resolution.compose g b
  have hreg : Regular Y := fun z => (hs 0 z).1
  have hpush : PushesTo a L K := PushesTo.compose rfl h.1 hw hn hl
  have hpull : PullsTo a (K+B) (L+G) := PullsTo.compose rfl h.1 hw hA
    (by simpa using hG) h.2.2
  let w := v ∘ a.pull.symm
  have hsub : SubPair L G := ⟨hy,hL,hreg.realCartier _⟩
  have hQ : PairDiscrepancy L G w (s * idealOrder I v) :=
    (crepantChange hp hy a K B L G h hsub hpush hpull v _).mp hv
  obtain ⟨y,hy'⟩ := hQ.2.1.2
  have he : a.f y = x := hv.2.1.1.center_unique (hy'.downstairs a) hc
  have hle (P : Prime Y) (hP : y ∈ P.locus) : (G + s • H) P ≤ 1 := by
    have hsp : a.f P.val ⤳ x := by
      rw [← he]; exact (specializes_iff_mem_closure.mpr hP).map a.f.continuous
    have hineq := ho Y hy a P hsp _
      (pair_discrepancy_prime hp a hy K B h L hL hpush P _ (hpull P))
    have hmin := (hH P).unique (graph_minimum h.1 I hi hz ha hg b a rfl hy P) hw
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hmin]
    rw [Finsupp.add_apply] at hineq
    linarith
  obtain ⟨d,hd⟩ := hQ.ordinary_exists hreg
  obtain ⟨u,hu⟩ := RCartier.value_exists G (hreg.realCartier _) hQ.2.1
  have h0 : SubPair L 0 := ⟨hy,hL,hreg.realCartier _⟩
  have hQ' : PairDiscrepancy L G w (d-u) :=
    (hd.pair_zero h0).subtract hreg (by simpa using hu)
  have hH' : Value w H (idealOrder I v) :=
    (graph_value h.1 I hi hz ha hg v hv.2.1).pull (hv.2.1.pull g).1 hw b hH
  have hd' : Value w (G + s • H) d := by
    have hh := hu.add hQ.2.1.1 (hH'.boundary_smul s)
    rwa [show u + s*idealOrder I v = d by linarith [hQ'.2.2.unique hQ.2.2]] at hh
  obtain ⟨r,hr',hdisc⟩ := discrete_snc_eq hp hreg w (fun f => hr _) d hd _ _ (hs s y) hy' hle hd'
  exact ⟨r,hr',fun f => by simpa [w] using hdisc (a.pull f)⟩


include alg ch in
private theorem generic_threshold (hp : p.Prime) (f : X.S ⟶ U.S)
    (K B : Divisor X) (h : SubPair K B) (hk : Klt K B) (hr : RationalDiv B)
    (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    (hc : ∃ x : X.S, f x = genericPoint U.S ∧ ∀ g ∈ I, ∃ t : X.S.presheaf.stalk x,
      ¬ IsUnit t ∧ germ X x t = g) :
    ∃ (V : U.S.Opens) (Y : Variety k) (a : Modification Y X) (P : Prime Y) (s : ℚ),
      (V : Set U.S).Nonempty ∧ IsNormal Y.S ∧ f (a.f P.val) = genericPoint U.S ∧
      0 < s ∧ 0 < idealOrder I (fun t => (ord P (a.pull t) : ℝ)) ∧
      LogDiscrepancy a K B P (s * idealOrder I (fun t => (ord P (a.pull t) : ℝ))) ∧
      ∀ (M : Variety k), IsNormal M.S → ∀ (b : Modification M X) (E : Prime M),
        f (b.f E.val) ∈ V → ∀ d, LogDiscrepancy b K B E d →
          (s:ℝ) * idealOrder I (fun t => (ord E (b.pull t) : ℝ)) ≤ d := by
  letI := X.scalars
  let V := Submodule.span k (I : Set X.F)
  obtain ⟨W,g,D,hg,hsup,-⟩ := buildGraph hp h.1 0 V (function_system h.1 I hi hz ha)
  have hw := hg.1
  obtain ⟨N,⟨hN,hn⟩,-⟩ := canonicalLift g h.1 hw K h.2.1
  obtain ⟨A,hA,hA',-⟩ := pullbackExists h.1 hw g _ h.2.2
  have hpair : SubPair N (A-N) := ⟨hw,hN,by simpa using hA'⟩
  have hrD := Bounded.qCartierReal hg.2.1
  obtain ⟨Y,b,L,G,H,hy,hL,hl,hG,hH,hs⟩ := Session3.resolvePencil hp hpair D hrD
  let a := Resolution.compose g b
  have hreg : Regular Y := fun x => (hs 0 x).1
  have hpush : PushesTo a L K := PushesTo.compose rfl h.1 hw hn hl
  have hpull : PullsTo a (K+B) (L+G) := PullsTo.compose rfl h.1 hw hA
    (by simpa using hG) h.2.2
  have hprincipal : IdealPrincipalization a I H := by
    intro T ht q c he P
    let r := Resolution.compose b q
    have hcomm : r.f ≫ g.f = c.f := by
      change (q.f ≫ b.f) ≫ g.f = _
      rw [Category.assoc]
      exact he
    exact (pullCoeffComposite (c := r) rfl hw hy hrD hH P _).mpr
      (graph_minimum h.1 I hi hz ha hg r c hcomm ht P)
  have hh : ∃ P : Prime Y, f (a.f P.val) = genericPoint U.S ∧ 0 < H P := by
    obtain ⟨x,hx,hx'⟩ := hc
    obtain ⟨y,hy'⟩ := Resolution.surjective a x
    have hmem : y ∈ support H := by
      rw [pull_support_eq hw hy hg.2.1 hg.2.2.1 hH,hsup]
      change a.f y ∈ BaseSet (0 : Divisor X) V
      rw [hy']
      exact function_base h.1 I hx'
    obtain ⟨P,hP,hyP⟩ := Set.mem_iUnion₂.mp hmem
    have hle := ((specializes_iff_mem_closure.mpr hyP).map a.f.continuous).map f.continuous
    rw [hy',hx] at hle
    exact ⟨P,(hle.antisymm (genericPoint_specializes _)).eq, lt_of_le_of_ne
      (effectivePullback b hw hy D H hrD hg.2.2.1 hH P) (Ne.symm (Finsupp.mem_support_iff.mp hP))⟩
  obtain ⟨P,s,hP,hsp,hpos,hlog,hbound⟩ :=
    threshold_ratio hi hz f h hk hr hreg hL hpush hpull hprincipal hs hh
  obtain ⟨U',hU,hlo⟩ := threshold_lower f h hreg hL hpush hpull hprincipal (hs s) hbound
  rw [order_on_model hy hprincipal P] at hpos hlog
  exact ⟨U',Y,a,P,s,hU,hy,hP,hsp,hpos,hlog,hlo⟩

omit alg in
lemma chart_weight {Y : Chart T} {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) :
    Weight T v := by
  obtain ⟨_, _, ⟨_, _, ⟨hw, _⟩, _⟩, _⟩ := hq
  have he (f : T.F) : (v ∘ Y.ι.symm) (Y.ι f) = v f := by simp
  refine ⟨by simpa using hw.1, ?_, ?_, ?_⟩
  · intro t
    have hc : Y.ι.symm (scalar Y.Y t) = scalar T t := by rw [← Y.const, RingEquiv.symm_apply_apply]
    exact congrArg v hc.symm |>.trans (hw.2.1 t)
  · intro f g hf hg
    have hm := hw.2.2.1 (Y.ι f) (Y.ι g) (by simpa) (by simpa)
    rwa [← map_mul, he, he, he] at hm
  · intro f g hf hg hfg
    have hm := hw.2.2.2 (Y.ι f) (Y.ι g) (by simpa) (by simpa) (by simpa [← map_add])
    rwa [← map_add, he, he, he] at hm

omit alg in
lemma order_generated {X : Chart T} {I : Finset T.F} (hI : GeneratesIdeal X I)
    (hne : I.Nonempty) {v : T.F → ℝ} (hw : Weight T v) (hv : NonnegativeOn X.A v) :
    idealOrder X.m v = idealOrder I v := by
  obtain ⟨f, hf⟩ := hne
  have hf' : f ≠ 0 := by rintro rfl; exact hI.2.1 hf
  have hbd : BddBelow {t | ∃ g ∈ X.m, g ≠ 0 ∧ t = v g} :=
    ⟨0, fun t ⟨g, hg, _, e⟩ => e.symm ▸ hv g hg.1⟩
  have hsub : {t | ∃ g ∈ (I : Set T.F), g ≠ 0 ∧ t = v g} ⊆
      {t | ∃ g ∈ X.m, g ≠ 0 ∧ t = v g} :=
    fun t ⟨g, hg, hg', e⟩ => ⟨g, hI.1 hg, hg', e⟩
  refine le_antisymm (csInf_le_csInf hbd ⟨v f, f, hf, hf', rfl⟩ hsub)
    (le_csInf ⟨v f, f, hI.1 hf, hf', rfl⟩ ?_)
  rintro t ⟨g, hg, hg', rfl⟩
  obtain ⟨a, ha, he⟩ := hI.2.2 g hg
  obtain ⟨i, hi, hp, hle⟩ :=
    hw.term_of_sum I (fun i => a i * i) (by rw [← he]; exact hg')
  have hai := left_ne_zero_of_mul hp
  have hi' := right_ne_zero_of_mul hp
  rw [hw.2.2.1 _ _ hai hi', ← he] at hle
  exact (csInf_le (hbd.mono hsub) ⟨i, hi, hi', rfl⟩).trans
    ((le_add_of_nonneg_left (hv _ (ha i hi))).trans hle)

omit alg in
private theorem point_nonzero (Y : Chart T) : ∃ f ∈ Y.m, f ≠ 0 := by
  have hw : IsNormal Y.W.S := Y.data.2.2.2.2.2.2.1.2.1
  have := Y.affine
  let V : Y.W.S.Opens := ⟨Y.D.locusᶜ,isClosed_closure.isOpen_compl⟩
  have hg : genericPoint Y.W.S ∈ V := by
    intro h
    have he := (specializes_iff_mem_closure.mpr h).antisymm (genericPoint_specializes Y.D.val)
    have hp := Y.D.property
    rw [he.eq, show Order.coheight (genericPoint Y.W.S) = 0 from Order.coheight_top _] at hp
    exact zero_ne_one hp
  obtain ⟨r,hr,hrx⟩ := (isAffineOpen_top Y.W.S).exists_basicOpen_le (V := V)
    ⟨genericPoint _,hg⟩ trivial
  let f := Y.ι.symm (Y.a.pull (Y.W.S.germToFunctionField ⊤ r))
  have eq (y : Y.W.S) : germ Y.W y (Y.W.S.presheaf.germ ⊤ y trivial r) =
      Y.a.pull.symm (Y.ι f) := by
    simp only [f, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    exact Y.W.S.algebraMap_germ_eq_germToFunctionField trivial _
  have hA : f ∈ Y.A := by
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR hw P
    have hn : 0 ≤ Scheme.ord (Y.a.pull.symm (Y.ι f)) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,eq P.val⟩
    simpa [ord] using hn
  refine ⟨f,⟨hA,_,fun hu => hr ((Y.W.S.mem_basicOpen r Y.w trivial).mpr hu) Y.onFloor,eq Y.w⟩,?_⟩
  intro e
  have h' := eq (genericPoint Y.W.S)
  rw [e,map_zero,map_zero] at h'
  exact Scheme.algebraMap_functionField_ne_zero
    ((Y.W.S.mem_basicOpen r _ trivial).mp hrx).ne_zero h'

omit alg in
theorem point_generators (Z : Chart T) :
    ∃ I : Finset T.F, I.Nonempty ∧ GeneratesIdeal Z I := by
  letI := T.scalars
  obtain ⟨F,hF⟩ := (chartBase Z).1
  let A := Algebra.adjoin k (F : Set T.F)
  have hA : Z.A = (A : Set T.F) := by
    rw [hF]
    change (Subring.closure (Set.range (algebraMap k T.F) ∪ (F : Set T.F)) : Set T.F) = _
    rw [← Algebra.adjoin_eq_ring_closure]
    rfl
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite F.finite_toSet
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨hz,-,hsub,hm⟩ := chart_ideal Z
  let m : Ideal A := {
    carrier := {f | f.val ∈ Z.m}
    zero_mem' := hz
    add_mem' := by
      intro x y hx hy
      have := hsub _ hx _ (hsub _ hz _ hy)
      simpa using this
    smul_mem' := fun x _ hy => hm x.val (by rw [hA]; exact x.property) _ hy }
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian m
  let I := (S.erase 0).image fun a => a.val
  have hgen : GeneratesIdeal Z I := by
    refine ⟨?_,?_,?_⟩
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      have : g ∈ m := by
        rw [← hS]
        exact Submodule.subset_span (Finset.mem_erase.mp hg).2
      exact this
    · intro h
      obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp hg).1 (Subtype.ext he)
    · intro g hg
      let b : A := ⟨g, by change g ∈ (A : Set T.F); rw [← hA]; exact hg.1⟩
      have hb : b ∈ Submodule.span A (S : Set A) := hS.symm ▸ (show b ∈ m from hg)
      obtain ⟨c,_,he⟩ := Submodule.mem_span_finset.mp hb
      let a : T.F → T.F := fun f => if hf : f ∈ A then (c ⟨f,hf⟩).val else 0
      have ha (x : A) : a x.val = (c x).val := by simp [a,x.property]
      refine ⟨a,?_,?_⟩
      · intro f hf
        obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hf
        rw [ha,hA]
        exact (c x).property
      · unfold I
        rw [Finset.sum_image
          (show Set.InjOn (fun x : A => x.val) ↑(S.erase 0) from Subtype.val_injective.injOn)]
        simp_rw [ha]
        rw [Finset.sum_erase _ (by simp)]
        have he' := congrArg A.val he.symm
        simp only [map_sum,smul_eq_mul,map_mul] at he'
        exact he'
  refine ⟨I,?_,hgen⟩
  obtain ⟨g,hg,hg'⟩ := point_nonzero Z
  obtain ⟨a,_,he⟩ := hgen.2.2 g hg
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at he
  exact hg' he

omit alg in
theorem regular_on_chart (Y : Chart T) {f : T.F} (hf : f ∈ Y.A) (x : Y.Y.S) :
    ∃ t : Y.Y.S.presheaf.stalk x, germ Y.Y x t = Y.ι f := by
  have hw : IsNormal Y.W.S := Y.data.2.2.2.2.2.2.1.2.1
  obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Y.a.pull.symm (Y.ι f)) (by
    intro P hP
    rcases hf with e|h
    · simp [e,ord]
    · simpa using h P hP)
  let t := Y.W.S.presheaf.germ ⊤ (Y.a.f x) trivial r
  have ht : germ Y.W (Y.a.f x) t = Y.a.pull.symm (Y.ι f) :=
    (Y.W.S.algebraMap_germ_eq_germToFunctionField (x := Y.a.f x) (U := ⊤) trivial r).trans hr
  exact ⟨Y.a.f.stalkMap x t,by rw [germ,Y.a.pull_stalk,show algebraMap _ _ t = _ from ht,
    RingEquiv.apply_symm_apply]⟩

omit alg in
lemma chart_nonnegative {Y : Chart T} {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) :
    NonnegativeOn Y.A v := by
  have hw := chart_weight hq
  obtain ⟨_,_,⟨_,_,⟨-,x,hx⟩,-⟩,-⟩ := hq
  intro f hf
  obtain ⟨r,hr⟩ := regular_on_chart Y hf x
  by_cases e : r = 0
  · have hf0 : f = 0 := Y.ι.injective (hr.symm.trans (by rw [e,map_zero,map_zero]))
    rw [hf0, hw.1]
  simpa only [Function.comp_apply,hr,RingEquiv.symm_apply_apply] using (hx r e).1

omit alg in
private theorem point_image (Y : Chart T) :
    ∃ J : Finset Y.Y.F, J.Nonempty ∧ 0 ∉ J ∧
      (∀ t ∈ J, IsSection (0 : Divisor Y.Y) ⊤ 1 t) ∧
      (∃ x : Y.Y.S, ∀ t ∈ J, ∃ r : Y.Y.S.presheaf.stalk x, ¬ IsUnit r ∧ germ Y.Y x r = t) ∧
      ∀ v d, Y.Q v d → idealOrder Y.m v = idealOrder J (v ∘ Y.ι.symm) := by
  obtain ⟨I,hi,hI⟩ := point_generators Y
  refine ⟨I.image Y.ι, hi.image _, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
    exact hI.2.1 ((map_eq_zero Y.ι).mp he ▸ hg)
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR Y.data.2.1.1.2.1.1 P
    have hn : 0 ≤ Scheme.ord (Y.ι g) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (regular_on_chart Y (hI.1 hg).1 _)
    simpa [ord] using hn
  · obtain ⟨x,hx⟩ := Resolution.surjective Y.a Y.w
    refine ⟨x,fun t ht => ?_⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    have hh : ∃ r : Y.W.S.presheaf.stalk (Y.a.f x), ¬ IsUnit r ∧
        germ Y.W (Y.a.f x) r = Y.a.pull.symm (Y.ι g) := by
      rw [hx]
      exact (hI.1 hg).2
    obtain ⟨r,hr,he⟩ := hh
    refine ⟨Y.a.f.stalkMap x r,fun h => hr ((isUnit_map_iff (Y.a.f.stalkMap x).hom _).mp h),?_⟩
    rw [germ,Y.a.pull_stalk,show algebraMap _ _ r = _ from he,RingEquiv.apply_symm_apply]
  intro v d hq
  have hw := chart_weight hq
  have hn := chart_nonnegative hq
  rw [order_generated hI hi hw hn,idealOrder,idealOrder]
  congr 1
  ext s
  constructor
  · rintro ⟨f,hf,hf0,rfl⟩
    exact ⟨_,Finset.mem_image_of_mem Y.ι hf,(map_ne_zero _).mpr hf0,by simp⟩
  · rintro ⟨g,hg,hg0,rfl⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨f,hf,(map_ne_zero _).mp hg0,by simp⟩

omit alg in
private theorem scale_minimum {J : Finset X.F} (hj : J.Nonempty) (hz : 0 ∉ J) (v : X.F → ℝ)
    {r : ℝ} (hr : 0 < r) : idealOrder J (fun f => r * v f) = r * idealOrder J v := by
  have h := prime_minimum J hj hz v
  obtain ⟨f,hf,hf0,he⟩ := h.1
  exact IsLeast.csInf_eq (s := {s | ∃ g ∈ (J : Set X.F), g ≠ 0 ∧ s = r * v g}) (by
    refine ⟨⟨f,hf,hf0,by rw [he]⟩,?_⟩
    rintro _ ⟨g,hg,hg0,rfl⟩
    exact mul_le_mul_of_nonneg_left (h.2 ⟨g,hg,hg0,rfl⟩) hr.le)

include alg ch in
private theorem discrepancy_of_log (hp : p.Prime) {K B : Divisor X} (h : SubPair K B)
    {a : Modification Y X} (hy : IsNormal Y.S) {P : Prime Y} {d : ℝ}
    (hd : LogDiscrepancy a K B P d) :
    PairDiscrepancy K B (divisorial_order a P) d := by
  obtain ⟨L,hL,hl,hp'⟩ := hd
  obtain ⟨G,hG,hc,-⟩ := pullbackExists h.1 hy a _ h.2.2
  have h' : SubPair L (G-L) := ⟨hy,hL,by simpa using hc⟩
  have hG' : PullsTo a (K+B) (L+(G-L)) := by simpa using hG
  apply (crepantChange hp hy a K B L (G-L) h h' hl hG' _ _).mpr
  have he : (divisorial_order a P ∘ a.pull.symm) = fun f => (ord P f:ℝ) := by
    ext f
    simp [divisorial_order]
  have hd' : d = 1-(G-L) P := by
    rw [Finsupp.sub_apply]
    linarith only [hp'.unique (hG P) h.1]
  rw [he,hd']
  exact pair_at_prime hp (fun {_} hX E N hn hk => discrepancy_prime hp hX E N hn hk) h' P

open Stacks.HProjective in
private def chart_point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

include alg ch in
theorem pair_minimum (hp : p.Prime) (K B : Divisor X) (h : SubPair K B)
    (hk : Klt K B) (hr : RationalDiv B) (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    (hc : ∃ x : X.S, ∀ g ∈ I, ∃ t : X.S.presheaf.stalk x, ¬ IsUnit t ∧ germ X x t = g) :
    ∃ s : ℚ, 0 < s ∧
      (∃ w, Divisorial X w ∧ 0 < idealOrder I w ∧ PairDiscrepancy K B w (s * idealOrder I w)) ∧
      ∀ w d, Divisorial X w → PairDiscrepancy K B w d → (s:ℝ) * idealOrder I w ≤ d := by
  have : Subsingleton (chart_point k).S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let π : X.S ⟶ (chart_point k).S := X.toSpec
  obtain ⟨x,hx⟩ := hc
  obtain ⟨V,Y,a,P,s,⟨y,hy⟩,hY,-,hs,hpos,hlog,hmin⟩ :=
    generic_threshold hp π K B h hk hr I hi hz ha ⟨x,Subsingleton.elim _ _,hx⟩
  refine ⟨s,hs,⟨divisorial_order a P,⟨Y,hY,a,P,1,one_pos,fun _ => (one_mul _).symm⟩,
    hpos,discrepancy_of_log hp h hY hlog⟩,?_⟩
  rintro w d ⟨M,hm,b,E,r,hr,he⟩ hw
  obtain ⟨L,⟨hL,hl⟩,-⟩ := canonicalLift b h.1 hm K h.2.1
  obtain ⟨G,hG,-⟩ := pullbackExists h.1 hm b _ h.2.2
  let t := 1+L E-G E
  have ht : LogDiscrepancy b K B E t := ⟨L,hL,hl,by unfold t; rw [sub_sub_cancel]; exact hG E⟩
  have hv : π (b.f E.val) ∈ V := by rwa [Subsingleton.elim (π (b.f E.val)) y]
  have hbound := hmin M hm b E hv _ ht
  have heq : w = fun f => r * divisorial_order b E f := funext he
  rw [heq] at hw ⊢
  have hd := hw.2.2.unique ((discrepancy_of_log hp h hm ht).rescale hr).2.2
  rw [hd,scale_minimum hi hz _ hr,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hbound hr.le

include alg ch in
-- @proof pt:minimum | 7607 | hard
/-- For sub-klt rational markings the threshold at a marked point is
positive and is computed by a divisorial order with a rational ratio. -/
theorem computesThreshold (hp : p.Prime) (Z : Chart T) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) :
    ∃ r : ℚ, 0 < r ∧ IsLeast (Ratios Z B.val) (r : ℝ) := by
  have hpos : ∀ v d, Z.PrimeOrder v → Z.Q v d → B.val v < d :=
    fun v d hv hd => by simpa using hb v hv d hd
  obtain ⟨H,hH,hk,hr,hfor,hback⟩ :=
    Chart.marked_subpair hp (fun {_} hX E N hn hk => discrepancy_prime hp hX E N hn hk) Z B hpos
  obtain ⟨I,hi,hz,ha,hc,he⟩ := point_image Z
  obtain ⟨s,hs,⟨w,hw,horder,hd⟩,hmin⟩ := pair_minimum hp Z.K H hH hk hr I hi hz ha hc
  refine ⟨s,hs,?_,?_⟩
  · have hq := hback w _ hd
    have heq : (w ∘ Z.ι) ∘ Z.ι.symm = w := by ext f; simp
    have he' := he _ _ hq
    rw [heq] at he'
    refine ⟨w ∘ Z.ι,_,by rwa [Chart.PrimeOrder,heq],hq,he'.symm ▸ horder,?_⟩
    rw [add_sub_cancel_right,he',mul_div_cancel_right₀ _ horder.ne']
  · rintro t ⟨v,d,hv,hq,hi,rfl⟩
    apply (le_div_iff₀ hi).mpr
    rw [he v d hq]
    exact hmin _ _ hv (hfor v d hq)

omit alg in
theorem descendant_data {Z Y : Chart T} (ha : Descendant Z Y) :
    Z.A ⊆ Y.A ∧ Z.m ⊆ Y.m ∧ (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
      (∀ v d, Y.Q v d → Z.Q v d) := by
  induction ha with
  | refl => exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, fun _ _ h => h⟩
  | tail _ h ih =>
    obtain ⟨hA, hm, _, _, hprime, hQ⟩ := h.1
    exact ⟨ih.1.trans hA, ih.2.1.trans (hm ▸ Set.inter_subset_right),
      fun v h => ih.2.2.1 v (hprime v h), fun v d h => ih.2.2.2 v d (hQ v d h)⟩

include alg ch in
-- @proof pt:monotone | 7608 | standard
/-- Thresholds for the same sub-klt background do not decrease when
passing to a descendant. -/
theorem thresholdMonotone (hp : p.Prime) (Z Y : Chart T) (ha : Descendant Z Y)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    threshold Z B.val ≤ threshold Y B.val := by
  obtain ⟨hA, hm, hprime, hQ⟩ := descendant_data ha
  let B' : Marks Y :=
    ⟨B.count, B.f, fun i => ⟨hA (B.regular i).1, (B.regular i).2⟩, B.e, B.effective⟩
  have hb' : Positive Y B'.val Y.m 0 := by
    intro v hv d hd
    change B.val v + 0 * idealOrder Y.m v < d
    simpa only [zero_mul, add_zero] using hb v (hprime v hv) d (hQ v d hd)
  obtain ⟨r, hr, hr'⟩ := computesThreshold hp Z B hb
  obtain ⟨s, hs, hs'⟩ := computesThreshold hp Y B' hb'
  change sInf (Ratios Z B.val) ≤ sInf (Ratios Y B'.val)
  rw [hr'.csInf_eq, hs'.csInf_eq]
  obtain ⟨v, d, hv, hvd, hpY, he⟩ := hs'.1
  have hne : ∃ f ∈ Z.m, f ≠ 0 := by
    obtain ⟨w, a, _, _, hw, _⟩ := hr'.1
    by_contra hn
    have hempty : {t | ∃ f ∈ Z.m, f ≠ 0 ∧ t = w f} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f, hf, hf', _⟩ => hn ⟨f, hf, hf'⟩
    rw [idealOrder, hempty, Real.sInf_empty] at hw
    exact lt_irrefl _ hw
  have hle : idealOrder Y.m v ≤ idealOrder Z.m v := by
    obtain ⟨f, hf, hf'⟩ := hne
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} := by
      by_contra hn
      rw [idealOrder, Real.sInf_of_not_bddBelow hn] at hpY
      exact lt_irrefl _ hpY
    exact csInf_le_csInf hbd ⟨v f, f, hf, hf', rfl⟩
      fun _ ⟨g, hg, hg', e⟩ => ⟨g, hm hg, hg', e⟩
  have hpos : 0 < d - B.val v := sub_pos.mpr (by
    simpa only [zero_mul, add_zero] using hb v (hprime _ hv) d (hQ _ _ hvd))
  rw [he]
  exact (hr'.2 ⟨v, d, hprime _ hv, hQ _ _ hvd, hpY.trans_le hle, rfl⟩).trans
    (div_le_div_of_nonneg_left hpos.le hpY hle)

section
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {K B D : Divisor X} {N : PrimeNormalization P} {L Θ Γ : Divisor N.T}

/-- Vary one marking while keeping the rational residue form fixed. -/
private theorem different_add (h : IsDifferent N K B L Θ)
    (hr : ProperRestriction N.ν D Γ) (hz : D P = 0) (t : ℝ) :
    IsDifferent N K (B + t • D) L (Θ + t • Γ) := by
  obtain ⟨hb,J,hj,hres,m,c,A,ha,he,h⟩ := h
  obtain ⟨n,b,F,hf,hd,g⟩ := hr
  refine ⟨by simp [hz,hb],J,hj,hres,m+n,Fin.append c (fun i => t*b i),
    Fin.append A F,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hf]
  · rw [← add_assoc,he,hd]
    simp [Fin.sum_univ_add,Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [← add_assoc,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,
      Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left,Fin.append_right,mul_assoc]

private theorem normalized_generic (N : PrimeNormalization P) :
    N.ν (genericPoint N.T.S) = P.val := by
  have hmem : N.ν (genericPoint N.T.S) ∈ P.locus := by
    rw [← N.image]
    exact ⟨_,rfl⟩
  have hP : P.val ∈ Set.range N.i := by rw [N.image]; exact subset_closure rfl
  obtain ⟨x,hx⟩ := hP
  obtain ⟨y,hy⟩ := Resolution.surjective N.n x
  have h : N.ν (genericPoint N.T.S) ⤳ N.ν y :=
    (genericPoint_specializes y).map N.ν.continuous
  have he : N.ν y = P.val := (congrArg N.i hy).trans hx
  exact ((he ▸ h : N.ν (genericPoint N.T.S) ⤳ P.val).antisymm
    (specializes_iff_mem_closure.mpr hmem)).eq

/-- For a rational marking its proper restriction retains real Cartier
equations, by correcting a line bundle trivialization at the generic point. -/
private theorem proper_rational (hx : IsNormal X.S) (N : PrimeNormalization P)
    (hc : QCartier D) (hz : D P = 0) :
    ∃ J : Divisor N.T, RCartier J ∧ ProperRestriction N.ν D J := by
  obtain ⟨m,hm,hM⟩ := hc
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨G,_,hG,t,s,⟨V,hV,ht,he⟩,hs,h⟩ := Session1.restrictCartier_exists hx N.ν hM
  have hp := normalized_generic N
  have ht0 : ord P t = 0 := by
    have h0 := he P (hp ▸ hV)
    simp [hz] at h0
    exact_mod_cast h0.symm
  have := primeStalkDVR hx P
  have hr : ∃ u : X.S.presheaf.stalk P.val,
      algebraMap _ X.S.functionField u = t ∧ IsUnit u := by
    obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg t).mpr
      (show 0 ≤ X.S.ord t P.val from ht0.ge)
    have hu0 : u ≠ 0 := fun e => ht (hu.symm.trans (by simp [e]))
    refine ⟨u,hu,?_⟩
    by_contra hn
    have hle := (Scheme.mem_maximalIdeal_iff_one_le_ord hu0).mp hn
    rw [hu,show X.S.ord t P.val = 0 from ht0] at hle
    omega
  rw [← hp] at hr
  obtain ⟨r,hr,hr'⟩ := hr
  let v := N.ν.stalkMap (genericPoint N.T.S) r
  have hv : v ≠ 0 := (hr'.map (N.ν.stalkMap (genericPoint N.T.S)).hom).ne_zero
  have htv : RestrictsFunction N.ν t v := ⟨r,hr,rfl⟩
  obtain ⟨A,ha,-⟩ := principalExists s hs
  obtain ⟨B,hb,-⟩ := principalExists v hv
  have hcA : Cartier A := fun _ => ⟨⊤,s,trivial,ha.1,fun Q _ => ha.2 Q⟩
  have hcB : Cartier B := fun _ => ⟨⊤,v,trivial,hb.1,fun Q _ => hb.2 Q⟩
  have hcar := Session1.cartier_add (Session1.cartier_add hG (Session1.cartier_neg hcA)) hcB
  refine ⟨(m:ℝ)⁻¹ • (G-A+B),Session1.realSmul (Session1.realCartier
    (by simpa only [sub_eq_add_neg] using hcar)) _,1,fun _ => (m:ℝ)⁻¹,fun _ => m • D,
    fun _ => hM,?_,fun Q => ?_⟩
  · ext E
    simp [nsmul_eq_mul,inv_mul_cancel_left₀ hpos.ne']
  obtain ⟨a,b,ha',hb',hb0,hq⟩ := h Q
  refine ⟨fun _ => a,fun _ => b*v,fun _ => ⟨ha',?_,mul_ne_zero hb0 hv⟩,?_⟩
  · simpa only [div_mul_cancel₀ _ ht] using Session1.restrict_mul hb' htv
  · rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,Finsupp.sub_apply,hq,ha.2,hb.2,
      Finset.univ_unique,Finset.sum_singleton,ord,ord,ord,ord,
      Scheme.ord_mul hs hb0,Scheme.ord_mul hb0 hv,Int.cast_add,Int.cast_add,add_sub_cancel_left]

private theorem klt_reduce {A B K : Divisor Y} (h : KltPair K A) (hc : RCartier (K+B))
    (h0 : 0 ≤ B) (hle : B ≤ A) : KltPair K B := by
  refine ⟨⟨h.1.1,h.1.2.1,hc⟩,h0,fun T ht a => ?_⟩
  obtain ⟨L,hL,hl,he⟩ := h.2.2 T ht a
  obtain ⟨D,hd,_⟩ := pullbackExists h.1.1 ht a _ hc
  refine ⟨L,hL,hl,fun E => ?_⟩
  obtain ⟨d,hd',hlt⟩ := he E
  have hnon := (hd'.add_smul (hd E) (-1)).nonneg h.1.1
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  exact ⟨D E,hd E,by linarith⟩

end

include alg ch in
private theorem marked_lower (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    {S : Prime X} {K F : Divisor X} (h : Plt K S.divisor) (hf : 0 ≤ F)
    {N : PrimeNormalization S} {L Θ Θ' : Divisor N.T}
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K F L Θ') :
    0 ≤ Θ ∧ Θ ≤ Θ' := by
  have hbound (P : Prime N.T) : 0 ≤ Θ P ∧ Θ P ≤ Θ' P := by
    obtain ⟨m,l,hm,he,he',-⟩ := markedDifferent hp hd K F h hX hf h1.1 N L Θ Θ' h0 h1 P
    refine ⟨?_,?_⟩
    · rw [he,sub_nonneg,div_le_iff₀ (Nat.cast_pos.mpr hm),one_mul]
      exact_mod_cast hm
    rw [he']
    exact le_add_of_nonneg_right (div_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf i)) (Nat.cast_nonneg _))
  exact ⟨fun P => (hbound P).1,fun P => (hbound P).2⟩

include alg ch in
/-- Separate a variable real multiple from the rest of the marking.
The resulting coefficient on the normalization is effective, and the
same residue form works at all real parameters. -/
private theorem marking_pencil (hp : p.Prime) (hd : InRange p X) (hX : QFactorial X)
    {S : Prime X} {K F G : Divisor X} (h : Plt K S.divisor)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hrf : RationalDiv F) (hrg : RationalDiv G)
    (hfs : F S = 0) (hgs : G S = 0) {N : PrimeNormalization S} {L Θ : Divisor N.T}
    {c : ℝ} (ha : IsDifferent N K (F+c • G) L Θ) :
    ∃ A H : Divisor N.T, 0 ≤ A ∧ 0 ≤ H ∧ RCartier H ∧ Θ = A + c • H ∧
       ∀ r : ℝ, IsDifferent N K (F+r • G) L (A+r • H) := by
  obtain ⟨H,hH,hG⟩ := proper_rational h.1.2.1.1 N (Session5.qcOfRat hX hrg) hgs
  obtain ⟨D,-,hD⟩ := proper_rational h.1.2.1.1 N (Session5.qcOfRat hX hrf) hfs
  let A := Θ + (-c) • H
  have hA : IsDifferent N K F L A := by
    simpa [A] using different_add ha hG hgs (-c)
  have h0 : IsDifferent N K 0 L (A-D) := by
    simpa [sub_eq_add_neg] using different_add hA hD hfs (-1)
  have h1 : IsDifferent N K G L (A-D+H) := by simpa using different_add h0 hG hgs 1
  obtain ⟨hl,hu⟩ := marked_lower hp hd hX h hf h0 hA
  have he := (marked_lower hp hd hX h hg h0 h1).2
  exact ⟨A,H,hl.trans hu,(by
    have hh : (A-D)+0 ≤ (A-D)+H := by simpa using he
    exact le_of_add_le_add_left hh),hH,
    by simp [A],different_add hA hG hgs⟩

omit alg in
private theorem rational_scale {D : Divisor X} (h : RationalDiv D) (q : ℚ) :
    RationalDiv ((q:ℝ) • D) := by
  intro P
  obtain ⟨a,ha⟩ := h P
  exact ⟨q*a,by rw [Finsupp.smul_apply,smul_eq_mul,ha,Rat.cast_mul]⟩

private theorem rational_limit {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hf : Continuous f) (h : ∀ r : ℚ, 0 < r → (r:ℝ) < c → f r ≤ d) :
    f c ≤ d := by
  have hmem : c ∈ closure {r | f r ≤ d} := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (max_lt (sub_lt_self c he) hc)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
    refine ⟨r,h r (by exact_mod_cast h₂) hr',?_⟩
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hr')]
    linarith
  rwa [(isClosed_le hf (continuous_const (y := d))).closure_eq] at hmem

include alg ch in
private theorem marked_along (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim X.S)) (hd : InRange p X) (hX : QFactorial X)
    {S : Prime X} {K F G : Divisor X} (h : Plt K S.divisor)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hrf : RationalDiv F) (hrg : RationalDiv G)
    (hfs : F S = 0) (hgs : G S = 0) {N : PrimeNormalization S} {L Θ : Divisor N.T}
    {c : ℝ} (ha : IsDifferent N K (F+c • G) L Θ) (hk : KltPair L Θ)
    (r : ℚ) (hr : 0 < r) (hrc : (r:ℝ) < c) :
    Along K (S.divisor+(F+(r:ℝ) • G)) S.locus false := by
  obtain ⟨A,H,hA,hH,hcar,hΘ,hdiff⟩ :=
    marking_pencil hp hd hX h hf hg hrf hrg hfs hgs ha
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hK : RCartier (L + (A+(r:ℝ) • H)) := by
    have hh := Session1.realAdd hk.1.2.2 (Session1.realSmul hcar ((r:ℝ)-c))
    rwa [hΘ,add_assoc,add_assoc,← add_smul,add_sub_cancel] at hh
  have hle : (A+(r:ℝ) • H) ≤ Θ := by
    rw [hΘ]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hrc.le hH)
  exact nearby rfl hd hX S K _ h (add_nonneg hf (smul_nonneg hr'.le hg))
    (Session5.ratAdd hrf (rational_scale hrg r)) (hdiff r).1 N L _ (hdiff r)
    (klt_reduce hk hK (add_nonneg hA (smul_nonneg hr'.le hH)) hle)

include alg ch in
private theorem marked_value (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim X.S)) (hd : InRange p X) (hX : QFactorial X)
    {S : Prime X} {K F G : Divisor X} (h : Plt K S.divisor)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hrf : RationalDiv F) (hrg : RationalDiv G)
    (hfs : F S = 0) (hgs : G S = 0) {N : PrimeNormalization S} {L Θ : Divisor N.T}
    {c : ℝ} (hc : 0 < c) (ha : IsDifferent N K (F+c • G) L Θ) (hk : KltPair L Θ)
    {B : Divisor X} {v : X.F → ℝ} {b g d : ℝ} {x : X.S}
    (hq : PairDiscrepancy K B v d) (hx : Center X v x) (hs : ∃ y ∈ S.locus, x ⤳ y)
    (hb : Value v (S.divisor + F - B) b) (hv : Value v G g) :
    b + c*g ≤ d := by
  apply rational_limit (f := fun r => b + r*g) hc
    (continuous_const.add (continuous_id.mul continuous_const))
  intro r hr hrc
  have h' := marked_along hp nearby hd hX h hf hg hrf hrg hfs hgs ha hk r hr hrc
  have hval : Value v (S.divisor + (F + (r:ℝ) • G) - B) (b+(r:ℝ)*g) := by
    rw [← add_assoc,add_sub_right_comm]
    exact hb.plus hq.2.1.1 (hv.boundary_smul _)
  obtain ⟨y,hy,hxy⟩ := hs
  obtain ⟨hp',V,hV,hV'⟩ := h'
  have h' : Along K (S.divisor + (F + (r:ℝ) • G)) {x} false :=
    ⟨hp',V,Set.singleton_subset_iff.mpr (hxy.mem_open V.isOpen (hV hy)),hV'⟩
  exact sub_nonneg.mp (h'.pair_nonneg hp (hq.shift_factorial hX hval) hx rfl)

include alg ch in
private theorem dlt_one_floor (hp : p.Prime) {K B : Divisor X} (S : Prime X) (h : Plt K B)
    (hu : ∀ P, B P = 1 → S = P) : Dlt K B := by
  have hx := h.1.2.1.1
  obtain ⟨V,hV,hs⟩ := snc_at_prime hp hx S B
  refine ⟨h.1,V,hs,fun T ht a E he => ?_⟩
  by_cases hcod : Order.coheight (a.f E.val) = 1
  · let P : Prime X := ⟨_,hcod⟩
    obtain ⟨L,hL,hl,hg⟩ := he
    obtain ⟨D,hd,-,hp⟩ := pullbackExists hx ht a _ h.1.2.1.2.2
    have heq := hg.unique (hd E) hx
    rw [hl P E rfl,hp P E rfl,Finsupp.add_apply] at heq
    have hsp : S = P := by
      apply hu
      linarith
    exact (show P.val ∈ V from hsp ▸ hV)
  exact (lt_irrefl _ (h.2 T ht a E hcod 0 he)).elim

include alg ch in
private theorem dlt_bare (hp : p.Prime) {K : Divisor X} {S : Prime X} (h : Plt K S.divisor) :
    Dlt K S.divisor := by
  refine dlt_one_floor hp S h (fun P hP => ?_)
  by_contra hn
  simp [Prime.divisor,hn] at hP

include alg ch in
private theorem strict_by_interpolation (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim X.S)) (hd : InRange p X)
    (hX : QFactorial X) {S : Prime X} {K B : Divisor X} (h : Plt K S.divisor)
    (he : 0 ≤ B) (hr : RationalDiv B) {N : PrimeNormalization S} {L A H : Divisor N.T}
    (hH : 0 ≤ H) (hc : RCartier H)
    (hdiff : ∀ r : ℝ, IsDifferent N K (r • B) L (A+r • H))
    (hk : KltPair L (A+H)) :
    Along K (S.divisor+B) S.locus true := by
  obtain ⟨ε,hε,hsmall⟩ := kltSmallAddition hp L _ H hk hc hH
  obtain ⟨r,hr0,hrε⟩ := exists_rat_btwn hε
  let t := 1 + r
  have ht : (1:ℝ) < (t:ℝ) := by unfold t; push_cast; linarith
  have hk' : KltPair L (A+(t:ℝ) • H) := by
    simpa [t,add_smul,add_assoc] using hsmall r hr0.le hrε.le
  have hrat := rational_scale hr t
  have he' := smul_nonneg (zero_lt_one.trans ht).le he
  obtain ⟨-,V,hV,hall⟩ := nearby rfl hd hX S K _ h he' hrat (hdiff t).1 N L _
    (hdiff t) hk'
  have hx := h.1.2.1.1
  have hK := h.1.2.1.2.1
  have rc := realCartierOfFactorial hX
  refine ⟨⟨hx,hK,rc _⟩,V,hV,fun T hT a E hE => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h.1.2.2 T hT a E
  obtain ⟨d,⟨J,hJ,hj,hD⟩,hd',-⟩ := hall T hT a E hE
  obtain ⟨G,hG,-⟩ := pullbackExists hx hT a B (rc _)
  obtain ⟨M,hM,hm,hU⟩ := hu
  have hMJ := (canonicalLift a hx hT K hK).unique ⟨hM,hm⟩ ⟨hJ,hj⟩
  subst J
  rw [← add_assoc] at hD
  have hsum := hD.unique (hU.add_smul (hG E) t) hx
  refine ⟨u-G E,⟨M,hM,hm,?_⟩,?_,?_⟩
  · rw [← add_assoc,show 1 + M E - (u - G E) = 1 + M E - u + G E by ring]
    simpa using hU.add_smul (hG E) 1
  · apply nonneg_of_mul_nonneg_left _ (zero_lt_one.trans ht)
    linarith only [hsum,hd',mul_nonneg (sub_nonneg.mpr ht.le) hu']
  · intro _ hex
    have hpos := h.2 T hT a E hex u ⟨M,hM,hm,hU⟩
    apply pos_of_mul_pos_left _ (zero_lt_one.trans ht).le
    linarith only [hsum,hd',mul_pos (sub_pos.mpr ht) hpos]

include alg ch in
private theorem along_closed (hp : p.Prime) (hX : QFactorial X) {S : Prime X}
    {K B : Divisor X} (h : Plt K S.divisor)
    (halong : ∀ r : ℚ, 0 < r → (r:ℝ) < 1 →
      Along K (S.divisor+(r:ℝ) • B) S.locus false) :
    Along K (S.divisor+B) S.locus false := by
  have hx := h.1.2.1.1
  have hK := h.1.2.1.2.1
  have rc := realCartierOfFactorial hX
  have hs : SubPair K (S.divisor+B) := ⟨hx,hK,rc _⟩
  obtain ⟨W,a,L,G,H,hw,hL,hk,hG,hH,hsnc⟩ := Session3.resolvePencil hp hs B (rc _)
  have hsm (y : W.S) : SNCAt G y := by simpa using hsnc 0 y
  have hr : Regular W := fun y => (hsm y).1
  have hbound (P : Prime W) (x : W.S) (hxP : x ∈ P.locus) (hxS : a.f x ∈ S.locus) :
      G P ≤ 1 := by
    let f : ℝ → ℝ := fun r => G P + (r-1)*H P
    have hf : Continuous f :=
      continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
    have hle : f 1 ≤ 1 := by
      refine rational_limit one_pos hf fun r hr0 hr1 => ?_
      obtain ⟨-,V,hV,hlog⟩ := halong r hr0 hr1
      have hPV := (specializes_iff_mem_closure.mpr hxP).mem_open
        (a.f ⁻¹ᵁ V).isOpen (show x ∈ a.f ⁻¹ᵁ V from hV hxS)
      obtain ⟨d,⟨M,hM,hm,hd⟩,hd',-⟩ := hlog W hw a P hPV
      have hML := (canonicalLift a hx hw K hK).unique ⟨hM,hm⟩ ⟨hL,hk⟩
      rw [hML] at hd
      have hlin := (hG P).add_smul (hH P) ((r:ℝ)-1)
      rw [add_assoc,add_assoc,sub_smul,one_smul,add_sub_cancel] at hlin
      have he := hd.unique hlin hx
      rw [Finsupp.add_apply] at he
      unfold f
      linarith
    simpa [f] using hle
  let F := G.support.filter fun P => 1 < G P
  let Z := ⋃ P ∈ F, P.locus
  have hz : IsClosed Z := F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let V : X.S.Opens := ⟨(a.f '' Z)ᶜ,(a.f.isClosedMap _ hz).isOpen_compl⟩
  have hV : S.locus ⊆ V := by
    intro x hx'
    rintro ⟨y,hy,rfl⟩
    obtain ⟨P,hP,hyP⟩ := Set.mem_iUnion₂.mp hy
    exact (Finset.mem_filter.mp hP).2.not_ge (hbound P y hyP hx')
  refine ⟨hs,V,hV,fun T ht b E hE => ?_⟩
  obtain ⟨J,⟨hJ,hj⟩,-⟩ := canonicalLift b hx ht K hK
  obtain ⟨D,hD,-⟩ := pullbackExists hx ht b _ hs.2.2
  let d := 1+J E-D E
  have hd : LogDiscrepancy b K (S.divisor+B) E d :=
    ⟨J,hJ,hj,by unfold d; rw [sub_sub_cancel]; exact hD E⟩
  refine ⟨d,hd,?_,by simp⟩
  let v := divisorial_order b E
  have hvd := discrepancy_of_log hp hs ht hd
  have hc : Center X v (b.f E.val) := by
    apply Center.downstairs b
    rw [show v ∘ b.pull.symm = fun f => (ord E f:ℝ) by ext f; simp [v,divisorial_order]]
    exact center_of_prime_order ht E one_pos (fun f => (one_mul _).symm)
  obtain ⟨hv,y,hy⟩ := hvd.2.1.pull a
  have he := hvd.2.1.1.center_unique (hy.downstairs a) hc
  have hb (P : Prime W) (hP : y ∈ P.locus) : G P ≤ 1 := by
    by_contra! hn
    have hp' : P ∈ F := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (zero_lt_one.trans hn).ne',hn⟩
    exact hE ⟨y,Set.mem_iUnion₂.mpr ⟨P,hp',hP⟩,he⟩
  obtain ⟨C⟩ := CrossingChart.of_snc (hsm y)
  have hu := C.upper_at hb hv hy
  let z := C.evaluation G (C.parameters (v ∘ a.pull.symm))
  have hval : Value (v ∘ a.pull.symm) (L-(L+G)) (-z) := by
    simpa [z] using (C.value G (fun _ h => h) hy).boundary_smul (-1)
  have ht' : Test K (S.divisor+B) v (-z + ∑ i, C.parameters (v ∘ a.pull.symm) i) :=
    ⟨W,hr,a,L,L+G,hL,hk,hG,y,C.n,C.t,-z,hy,C.dim,C.span,hval,rfl⟩
  exact (show 0 ≤ -z + ∑ i, C.parameters (v ∘ a.pull.symm) i by
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hu).trans (hvd.2.2.1 ht')

include alg in
private theorem klt_inside {K A H : Divisor X} (h : KltPair K A)
    (hl : LC K (A+H)) (hc : RCartier H) (hp : 0 ≤ H) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) : KltPair K (A+t • H) := by
  have hx := h.1.1
  refine ⟨⟨hx,h.1.2.1,by rw [← add_assoc]; exact Session1.realAdd h.1.2.2 (Session1.realSmul hc t)⟩,add_nonneg h.2.1 (smul_nonneg ht hp),?_⟩
  intro T hT a
  obtain ⟨L,hL,hl',he⟩ := h.2.2 T hT a
  obtain ⟨D,hD,-⟩ := pullbackExists hx hT a H hc
  refine ⟨L,hL,hl',fun P => ?_⟩
  obtain ⟨d,hd,hd'⟩ := he P
  obtain ⟨e,⟨J,hJ,hj,he⟩,he'⟩ := hl.2.2 T hT a P
  have hJL := (canonicalLift a hx hT K h.1.2.1).unique ⟨hJ,hj⟩ ⟨hL,hl'⟩
  rw [hJL,← add_assoc] at he
  have hh : 1 + L P - e = d + D P := he.unique (by simpa using hd.add_smul (hD P) 1) hx
  refine ⟨d + t * D P,by rw [← add_assoc]; exact hd.add_smul (hD P) _,?_⟩
  linarith only [hh,mul_nonneg ht he',mul_pos (sub_pos.mpr ht') (sub_pos.mpr hd'),
    congrArg (fun z => t*z) hh]

include alg ch in
theorem inversion_from_near (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim X.S)) (hd : InRange p X) (hX : QFactorial X)
    (S : Prime X) (K B : Divisor X) (h : Plt K S.divisor) (he : 0 ≤ B)
    (hr : RationalDiv B) (hs : B S = 0) (N : PrimeNormalization S)
    (L Θ : Divisor N.T) (ha : IsDifferent N K B L Θ) :
    (KltPair L Θ → Along K (S.divisor+B) S.locus true) ∧
    (LC L Θ → Along K (S.divisor+B) S.locus false) := by
  have h0 : RationalDiv (0 : Divisor X) := fun _ => ⟨0,by simp⟩
  have h' : IsDifferent N K (0+(1:ℝ) • B) L Θ := by simpa using ha
  obtain ⟨A,H,hA,hH,hc,heq,hvar⟩ :=
    marking_pencil hp hd hX h le_rfl he h0 hr rfl hs h'
  have hdiff (r : ℝ) : IsDifferent N K (r • B) L (A+r • H) := by simpa using hvar r
  rw [one_smul] at heq
  rw [heq]
  refine ⟨strict_by_interpolation hp nearby hd hX h he hr hH hc hdiff,?_⟩
  intro hl
  have ha0 : IsDifferent N K 0 L A := by simpa using hdiff 0
  have hk := (dltAdjunction hp hd K 0 (by simpa using dlt_bare hp h)
    (by simp) hX N L A ha0).2.1 (by simpa using h)
  apply along_closed hp hX h
  intro r hr0 hr1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  exact nearby rfl hd hX S K _ h (smul_nonneg hr'.le he) (rational_scale hr r)
    (hdiff r).1 N L _ (hdiff r) (klt_inside hk hl hc hH hr'.le hr1)

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

private theorem system_of_members (hx : IsNormal X.S) {G : Divisor X} (hq : QCartier G)
    (I : Finset X.F) (hi : I.Nonempty) (hm : ∀ f ∈ I, ∃ D, Member G f D) :
    LinearSystem G (Submodule.span k (I : Set X.F)) := by
  obtain ⟨s,hs⟩ := hi
  obtain ⟨D,hD⟩ := hm s hs
  refine ⟨hq,⟨⟨s,Submodule.subset_span hs,hD.1.1⟩,?_⟩,fun f hf hf0 => ?_⟩
  · obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (Submodule.fg_span (R := k) I.finite_toSet)
    refine ⟨n,g,fun z => ?_⟩
    change z ∈ Submodule.span k (I : Set X.F) ↔ _
    rw [← hg, Submodule.mem_span_range_iff_exists_fun k]
    simp_rw [Algebra.smul_def,eq_comm (a := z)]
  obtain ⟨H,hH,-⟩ := principalExists f hf0
  refine ⟨H+G,by simpa using hH,fun P => ?_⟩
  rw [Finsupp.zero_apply,Finsupp.add_apply,hH.2,← neg_le_iff_add_nonneg]
  refine lower_on_span (divisorial_weight hx (.identity X) P) (m := -G P) ?_ hf hf0
  intro t ht
  obtain ⟨L,hL⟩ := hm t ht
  change -G P ≤ (ord P t:ℝ)
  rw [← hL.1.2,Finsupp.sub_apply]
  linarith [show 0 ≤ L P from hL.2 P]

private theorem cartier_no_base {G : Divisor X} {V : Set X.F}
    (h : ¬ (BaseSet G V).Nonempty) : Cartier G := by
  intro x
  have hx : x ∉ BaseSet G V := fun hx => h ⟨x,hx⟩
  simp only [BaseSet,Set.mem_ofPred_eq,not_forall,Classical.not_imp] at hx
  obtain ⟨t,-,D,hd,hx⟩ := hx
  refine ⟨⟨(support D)ᶜ,(Session3.supportClosed _).isOpen_compl⟩,t⁻¹,hx,
    inv_ne_zero hd.1.1,fun P hp => ?_⟩
  have hz : D P = 0 := by
    by_contra hn
    exact hp (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
      subset_closure (Set.mem_singleton P.val)⟩)
  have hd' := hd.1.2 P
  rw [Finsupp.sub_apply,hz] at hd'
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  change G P = -(ord P t:ℝ)
  linarith

private theorem budget_component {l : ℕ} (hd : topologicalKrullDim X.S = l)
    {Z : Set X.S} (hz : Z.Nonempty) :
    ∃ (x : X.S) (c : ℕ), Component Z x ∧ Order.coheight x = c ∧ c ≤ l := by
  have hle (x : X.S) : Order.coheight x ≤ (l : ℕ∞) := by
    have h : (Order.coheight x : WithBot ℕ∞) ≤ l := by
      rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim x
    exact_mod_cast h
  let x := Function.argminOn Order.coheight Z hz
  obtain ⟨c, hc, hc'⟩ := ENat.le_natCast_iff.mp (hle x)
  refine ⟨x, c, ⟨Function.argminOn_mem _ Z hz, ?_⟩, hc, hc'⟩
  intro y hy hxy
  have hle' : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  by_contra hne
  have hlt : x < y := lt_of_le_not_ge hle' (fun hyx => hne
    (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hle').antisymm
      (Scheme.le_iff_specializes.mp hyx))))
  exact Function.not_lt_argminOn Order.coheight Z hy
    (Order.coheight_strictAnti hlt ((hle y).trans_lt (WithTop.coe_lt_top _)))

end

include alg ch in
private theorem budget_length (hp : p.Prime) (len : LengthOn X) (hd : InRange p X) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) (a : Modification X W)
    (K B : Divisor X) (S : Prime X) (h : NegativeFloor a K S B) :
    ∃ C : Curve X, C.Vertical a.f ∧ 0 < -degree C (K+(S.divisor+B)) ∧
      -degree C (K+(S.divisor+B)) ≤ 2*((n:ℝ)-1) := by
  obtain ⟨hf,hp',_,h0,hlt,_,_,hr,hS,hA⟩ := h
  rw [add_assoc] at hA
  have hx := hp'.1.2.1.1
  have rc := realCartierOfFactorial hf
  obtain ⟨C,_,he,-⟩ := rank_one_ray a.f a.projective hx hf hr _ hA
  have hneg (D : Divisor X) (hd : Ample a.f (-D)) : C.cls D < 0 := by
    have hp' := (ampleConeCriterion a.f a.projective hx (-D) (rc _)).mp hd _ he.1 he.2.1
    have hneg := Session1.degree_smul hx C (rc D) (-1)
    simpa [Curve.cls,rc,show degree C (-D) = -degree C D from by simpa using hneg] using hp'
  have hdlt : Dlt K (S.divisor+B) := by
    refine dlt_one_floor hp S hp' (fun P hP => ?_)
    by_contra hn
    exact (hlt P).ne (by simpa [Prime.divisor,hn] using hP)
  obtain ⟨E,hv,_,_,hpos,hbound⟩ := len n hn hf a.f a.projective K (S.divisor+B)
    hdlt C.cls he ⟨S,by simp [Prime.divisor,h0],hneg _ hS⟩ (hneg _ hA)
  exact ⟨E,hv,hpos,hbound⟩

include alg in
private theorem free_budget {a : Modification X W} {K B : Divisor X} {S : Prime X}
    (h : NegativeFloor a K S B) {q : ℚ} (hq : Slope K S B q) {e : ℕ} (he : 0 < e)
    {u : ℝ} (hu : 0 ≤ u) (hc : (e:ℝ)*u ≤ q) (hf : Cartier (-(e • S.divisor)))
    (C : Curve X) (hv : C.Vertical a.f) (hpos : 0 < -degree C (K+(S.divisor+B))) :
    u ≤ -degree C (K+(S.divisor+B)) := by
  have hx := h.2.1.1.2.1.1
  have rc := realCartierOfFactorial h.1
  obtain ⟨hq,m,hm,t,ht⟩ := hq
  have hz := Session1.TrivialOnCurves.degree_eq_zero hx (.of_principal ht) C hv
  rw [← Nat.cast_smul_eq_nsmul ℝ m, Session1.degree_smul hx C (rc _)] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hm.ne')
  rw [add_assoc K,sub_eq_add_neg,← neg_smul,linearDegree hx C _ _ _ (rc _) (rc _)] at hz'
  have heq : -degree C (K+(S.divisor+B)) = (q:ℝ) * (-degree C S.divisor) := by linarith
  rw [heq] at hpos ⊢
  have hs := pos_of_mul_pos_right hpos (by exact_mod_cast hq.le)
  obtain ⟨G,hG⟩ := Session1.restrictCartier_exists hx C.f hf
  obtain ⟨z,hz⟩ := Session1.total_integer hG.2.1
  rw [← Session1.degree_cartier hx C hG,← Nat.cast_smul_eq_nsmul ℝ e,← neg_smul,
    Session1.degree_smul hx C (rc _),neg_mul,← mul_neg] at hz
  have hzpos : (0:ℝ) < z := hz ▸ mul_pos (by exact_mod_cast he : (0:ℝ)<e) hs
  have hz' : 0 < z := by exact_mod_cast hzpos
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  calc
    u ≤ u * z := le_mul_of_one_le_right hu h1
    _ = (e* u) * (-degree C S.divisor) := by rw [← hz]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hs.le

omit alg in
private theorem residual_member {a : Modification X W} {K B : Divisor X} {S : Prime X}
    (h : NegativeFloor a K S B) {e : ℕ} {f : W.F} {M : Divisor X}
    (hf : IsSection (0 : Divisor W) ⊤ 1 f) (ho : ord S (a.pull f) = e)
    (hm : Principal (M + e • S.divisor) (a.pull f)) :
    Member (-(e • S.divisor)) (a.pull f) M := by
  have hx := h.2.1.1.2.1.1
  have hw := h.2.2.2.2.2.2.1.2.1
  have hs := h.2.2.2.2.2.1
  refine ⟨by simpa using hm,fun P => ?_⟩
  have hP := hm.2 P
  by_cases he : S = P
  · subst P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Prime.divisor,Finsupp.single_eq_same,
      nsmul_eq_mul,mul_one,ho,Int.cast_natCast] at hP
    rw [Finsupp.zero_apply]
    linarith
  let Q : Prime W := ⟨a.f P.val,hs P⟩
  have hf0 : f ≠ 0 := fun e => hm.1 (by rw [e,map_zero])
  have hn : (0:ℝ) ≤ ord Q f := by
    simpa using (unroundedSectionTest _ _ _ _ hf0).mp hf Q trivial
  rw [a.ord_pull hw hx P Q rfl] at hP
  simpa [Prime.divisor,he] using (hP.symm ▸ hn : 0 ≤ (M + e • S.divisor) P)

include alg ch in
private theorem budget_fixed (hp : p.Prime) {n : ℕ} (hn : topologicalKrullDim X.S = n)
    (hn' : 1 < n) {a : Modification X W} {K B : Divisor X} {S : Prime X}
    (h : NegativeFloor a K S B) {G : Divisor X} (hi : IntegralDiv G)
    {V : Set X.F} (hs : LinearSystem G V) (hc : (BaseSet G V).Nonempty)
    {r : ℕ} (M : Fin r → Divisor X) (b : Fin r → ℝ)
    (hm : ∀ i, 0 ≤ b i ∧ ∃ t ∈ V, Member G t (M i))
    (hl : Plt K (S.divisor + B + ∑ i, b i • M i)) :
    (∑ i, b i) ≤ 2*((n:ℝ)-1) := by
  obtain ⟨x,c,hx,hcod,hc⟩ := budget_component hn hc
  obtain ⟨hf,hplt,hbr,hS,hlt,-⟩ := h
  have hX := hplt.1.2.1.1
  have hk := hplt.1.2.1.2.1
  have h0 := hplt.1.1
  have h1 : ∀ P, (S.divisor+B) P ≤ 1 := by
    intro P
    by_cases hp : S = P
    · subst P
      simp [Prime.divisor,hS]
    simpa [Prime.divisor,hp] using (hlt P).le
  have hr : RationalDiv (S.divisor+B) := by
    refine Session5.ratAdd ?_ hbr
    intro P
    by_cases hp : S = P
    · exact ⟨1,by simp [Prime.divisor,hp]⟩
    exact ⟨0,by simp [Prime.divisor,hp]⟩
  have hq := Session5.qcOfRat hf (Session5.ratAdd (Session5.ratOfCanonical hk) hr)
  have hfr : FractionBound (S.divisor+B) G := by
    intro j P
    obtain ⟨z,hz⟩ := hi P
    rw [hz,← Int.cast_mul,Int.fract_intCast]
    exact h0 P
  have hnear : NearPoint K (S.divisor + B + ∑ i, b i • M i) x false := by
    refine ⟨hl.1.2.1,fun Y hy a E _ => ?_⟩
    obtain ⟨d,hd,hpos⟩ := hl.1.2.2 Y hy a E
    exact ⟨d,hd,hpos,by simp⟩
  have hd : 0 < topologicalKrullDim X.S := by
    rw [hn]
    exact_mod_cast (by omega : 0 < n)
  have hh := (graphWeights hp hX hd K _ G hk h0 h1 hr hq hfr V hs x hx c hcod M b hm false hnear).1
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  linarith [show (c:ℝ) ≤ n by exact_mod_cast hc]

section
attribute [local instance] Variety.scalars

include alg ch in
theorem common_order_from_length (hp : p.Prime) (len : LengthOn X) (hd : InRange p X) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) (a : Modification X W)
    (K B : Divisor X) (S : Prime X) (h : NegativeFloor a K S B)
    (q : ℚ) (hq : Slope K S B q) (e : ℕ) (he : 0 < e)
    {r : ℕ} (f : Fin r → W.F) (M : Fin r → Divisor X) (b : Fin r → ℝ)
    (hf : ∀ i, IsSection (0 : Divisor W) ⊤ 1 (f i) ∧ ord S (a.pull (f i)) = e ∧
      Principal (M i + e • S.divisor) (a.pull (f i)) ∧ 0 < b i)
    (hplt : Plt K (S.divisor + B + ∑ i, b i • M i))
    (hcost : (e:ℝ) * (∑ i, b i) ≤ q) : (∑ i, b i) ≤ 2*((n:ℝ)-1) := by
  obtain ⟨C,hv,hpos,hb⟩ := budget_length hp len hd n hn a K B S h
  have hn' : 1 < n := by
    exact_mod_cast (show (1:ℝ) < n by linarith)
  by_cases hr : r = 0
  · subst r
    simpa using (hpos.le.trans hb)
  let G := -(e • S.divisor)
  have hi : IntegralDiv G := by
    intro P
    by_cases hp : S = P
    · exact ⟨-e,by simp [G,Prime.divisor,hp]⟩
    exact ⟨0,by simp [G,Prime.divisor,hp]⟩
  let g := fun i => a.pull (f i)
  let I := Finset.univ.image g
  let V : Set X.F := Submodule.span k (I : Set X.F)
  have hg (i : Fin r) : g i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hm (i : Fin r) : Member G (g i) (M i) :=
    residual_member h (hf i).1 (hf i).2.1 (hf i).2.2.1
  have hV : LinearSystem G V := by
    refine system_of_members h.2.1.1.2.1.1 (h.1 _ hi) I ⟨_,hg ⟨0,Nat.pos_of_ne_zero hr⟩⟩ ?_
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨M i,hm i⟩
  by_cases hbase : (BaseSet G V).Nonempty
  · exact budget_fixed hp hn hn' h hi hV hbase M b
      (fun i => ⟨(hf i).2.2.2.le,_,Submodule.subset_span (hg i),hm i⟩) hplt
  exact (free_budget h hq he (Finset.sum_nonneg fun i _ => (hf i).2.2.2.le) hcost
    (cartier_no_base hbase) C hv hpos).trans hb

end

include alg ch in
theorem budget_from_length (hp : p.Prime) (hd : InRange p T) (n : ℕ)
    (len : ∀ Y : Chart T, LengthOn Y.Y)
    (hn : topologicalKrullDim T.S = n) (Z Y : Chart T) (ha : Z.A ⊆ Y.A)
    (B : Marks Z) (I : Finset T.F) (hi : (I : Set T.F) ⊆ Z.A)
    (t : ℚ) (ht : 0 < t) (hm : MarkedPair Y B I t)
    (ho : 0 < idealOrder I Y.v) (hc : B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q) :
    (t:ℝ) ≤ 2*((n:ℝ)-1) := by
  obtain ⟨M, m, g, G, hM, hm0, hg, hplt⟩ := hm
  let b := fun _ : Fin m => (t : ℝ) / m
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hb (i : Fin m) : 0 < b i := div_pos (by exact_mod_cast ht) hmpos
  have hsum : ∑ i, b i = (t : ℝ) := by
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let i₀ : Fin m := ⟨0, hm0⟩
  let e := (ord Y.S (Y.ι (g i₀))).toNat
  have he : (e : ℝ) = idealOrder I Y.v := by
    rw [← (hg i₀).2.1, Chart.v]
    have hp' : 0 < ord Y.S (Y.ι (g i₀)) := by
      rw [← (hg i₀).2.1, Chart.v] at ho
      exact_mod_cast ho
    unfold e
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  have he' : 0 < e := Nat.cast_pos (α := ℝ) |>.mp (he.trans_gt ho)
  obtain ⟨R, hR, hs⟩ := affineRing Y
  let f (i : Fin m) := Y.a.pull.symm (Y.ι (g i))
  have hsec (i : Fin m) : g i ∈ Y.A := by
    rw [hR]
    obtain ⟨a, he⟩ := (hg i).1
    rw [he]
    exact R.sum_mem fun x hx => R.mul_mem (hs _) (by
      rw [← SetLike.mem_coe, ← hR]
      exact ha (hi hx))
  have hG : 0 ≤ ∑ i, b i • G i :=
    Finset.sum_nonneg fun i _ => smul_nonneg (hb i).le (hg i).2.2.1
  have hM' : 0 ≤ ∑ i, (B.e i : ℝ) • M i :=
    Finset.sum_nonneg fun i _ => smul_nonneg (by exact_mod_cast B.effective i) (hM i).1
  have hS : 0 ≤ Y.S.divisor := by simpa using Y.data.2.1.1.1
  have hplt' : Plt Y.K (Y.S.divisor + 0 + ∑ i, b i • G i) := by
    rw [add_zero]
    apply plt_subtract Y.data.1 (add_nonneg hS hG) hM'
    rw [add_right_comm]
    simpa only [Finset.smul_sum, b] using hplt
  have hmark : 0 ≤ B.val Y.v := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast B.effective i) ?_
    have h := ha (B.regular i).1
    rw [(restoreDVR Y).1] at h
    exact h.2
  have hdim := chart_dim hp hd Y
  rw [← hsum]
  refine common_order_from_length hp (len Y) ⟨hd.1, hdim.trans_lt hd.2⟩ n (hdim.trans hn)
    Y.a Y.K 0 Y.S Y.data Y.q Y.slope e he' f G b (fun i => ?_) hplt' ?_
  · refine ⟨hsec i, ?_, ?_, hb i⟩
    · rw [show Y.a.pull (f i) = Y.ι (g i) by simp [f]]
      have hi' : (ord Y.S (Y.ι (g i)) : ℝ) = ((e : ℤ) : ℝ) := by
        rw [Int.cast_natCast, he]
        exact (hg i).2.1
      exact_mod_cast hi'
    · rw [show Y.a.pull (f i) = Y.ι (g i) by simp [f],
        ← Nat.cast_smul_eq_nsmul ℝ e, he, ← (hg i).2.1]
      exact (hg i).2.2.2
  · rw [hsum, he, mul_comm]
    exact (le_add_of_nonneg_left hmark).trans hc.le

omit alg in
private lemma residual_coefficients (Y : Chart T) {n : ℕ} (g : Fin n → T.F)
    (G : Fin n → Divisor Y.Y) (b : Fin n → ℚ) (hb : ∀ i, 0 ≤ b i)
    (hG : ∀ i, Residual Y (g i) (G i)) :
    0 ≤ ∑ i, (b i:ℝ) • G i ∧ RationalDiv (∑ i, (b i:ℝ) • G i) ∧
      (∑ i, (b i:ℝ) • G i) Y.S = 0 := by
  have hz (i) : G i Y.S = 0 := by
    have he := (hG i).2.2 Y.S
    simp [Prime.divisor,Chart.v] at he
    exact he
  refine ⟨Finset.sum_nonneg fun i _ => smul_nonneg (by exact_mod_cast hb i) (hG i).1,?_,?_⟩
  · intro P
    by_cases h : Y.S = P
    · subst P
      exact ⟨0,by simp [hz]⟩
    have ho (i) : G i P = (ord P (Y.ι (g i)):ℝ) := by
      simpa [Prime.divisor,Finsupp.single_apply,h] using (hG i).2.2 P
    exact ⟨∑ i, b i * (ord P (Y.ι (g i)) : ℚ),by simp [ho]⟩
  · simp [hz]

include alg ch in
private theorem system_row {Y Z : Chart T} (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim Y.Y.S)) (hd : InRange p Y.Y)
    (B : Marks Z) (I : Finset T.F)
    {c : ℝ} (hc : 0 < c) (h : FloorTest Y B I c)
    {w : T.F → ℝ} {d s : ℝ} (hq : Y.Q w d)
    (hw : ∀ x, Center Y.Y (w ∘ Y.ι.symm) x → ∃ y ∈ Y.S.locus, x ⤳ y)
    (hs : Value (w ∘ Y.ι.symm) Y.S.divisor s) {t : ℚ} (ht : 0 < t) (ht' : t < 1) :
    (Y.q:ℝ)*s + (t:ℝ)*(B.val w - B.val Y.v*s +
      c*(idealOrder I w - idealOrder I Y.v*s)) ≤ d := by
  obtain ⟨M,n,g,G,N,L,Θ,hM,hn,hG,ha,hk⟩ := h t ht ht'
  have hQ := (Y.q_iff w d).mp hq
  obtain ⟨hwt,x,hx⟩ := hQ.2.1
  have hxS := hw x hx
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hplt : Plt Y.K Y.S.divisor := by simpa using Y.data.2.1
  let F := ∑ i, (B.e i:ℝ) • M i
  obtain ⟨hf,hrf,hfs⟩ := residual_coefficients Y B.f M B.e B.effective hM
  have hcoeff : 0 ≤ ∑ i, G i ∧ RationalDiv (∑ i, G i) ∧ (∑ i, G i) Y.S = 0 := by
    simpa using residual_coefficients Y g G (fun _ => 1) (fun _ => zero_le_one)
      (fun i => (hG i).2.2)
  have h₁ : Value (w ∘ Y.ι.symm) (F + B.val Y.v • Y.S.divisor) (B.val w) :=
    Y.residual_value hx B.f M (fun i => (B.e i:ℝ)) hM
  have h₂ : Value (w ∘ Y.ι.symm)
      ((∑ i, G i) + ((n:ℝ)*idealOrder I Y.v) • Y.S.divisor) (∑ i, w (g i)) := by
    simpa only [one_smul,one_mul,(hG _).2.1,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using
      Y.residual_value hx g G (fun _ => 1) (fun i => (hG i).2.2)
  have hval₁ := h₁.sub hwt (hs.boundary_smul (B.val Y.v))
  have hval₂ := h₂.sub hwt (hs.boundary_smul ((n:ℝ)*idealOrder I Y.v))
  rw [add_sub_cancel_right] at hval₁ hval₂
  have hv : Value (w ∘ Y.ι.symm) (Y.S.divisor + (t:ℝ) • F - Y.bareBoundary)
      ((Y.q:ℝ)*s+(t:ℝ)*(B.val w-B.val Y.v*s)) := by
    convert (hs.boundary_smul (Y.q:ℝ)).plus hwt (hval₁.boundary_smul (t:ℝ)) using 1
    ext P
    simp only [Chart.bareBoundary,Finsupp.sub_apply,Finsupp.smul_apply,
      Finsupp.add_apply,smul_eq_mul]
    ring
  rw [smul_add,smul_smul] at ha
  have htest := marked_value hp nearby hd Y.data.1 hplt (smul_nonneg htR.le hf) hcoeff.1
    (rational_scale hrf t) hcoeff.2.1 (by rw [Finsupp.smul_apply,hfs,smul_zero]) hcoeff.2.2
    (mul_pos htR (div_pos hc hnR)) ha hk hQ hx hxS hv hval₂
  have hm : (∑ _ : Fin n, idealOrder I w) ≤ ∑ i, w (g i) := by
    refine Finset.sum_le_sum fun i _ => Y.span_order hq (hG i).1 ?_
    exact (map_ne_zero Y.ι).mp (hG i).2.2.2.1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have ht' := (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hm ((n:ℝ)*idealOrder I Y.v*s))
    (mul_pos htR (div_pos hc hnR)).le)
  apply le_trans _ htest
  refine le_trans ?_ (add_le_add le_rfl ht')
  rw [mul_assoc (n:ℝ), ← mul_sub, mul_assoc (t:ℝ), ← mul_assoc (c/(n:ℝ)),
    div_mul_cancel₀ _ hnR.ne']
  exact le_of_eq (by ring)

include alg in
private theorem centered_floor (Y : Chart T) {w : T.F → ℝ} (hw : Y.AtPoint w)
    (x : Y.Y.S) (hx : Center Y.Y (w ∘ Y.ι.symm) x) : x ∈ Y.S.locus := by
  obtain ⟨hS,hnef,him,hsup⟩ := Y.floor_data
  rw [← hsup]
  exact saturatedSupport Y.a Y.data.2.2.2.2.2.2.1 Y.barePair.1 Y.S.divisor hS hnef Y.w
    Y.closed him (show x ∈ Y.a.f ⁻¹' {Y.w} from Y.center_at_point hx hw)

include alg ch in
theorem system_bound_near (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    {Z Y : Chart T} (B : Marks Z)
    (I : Finset T.F) {c : ℝ} (hc : 0 < c) (h : FloorTest Y B I c)
    {w : T.F → ℝ} {d s : ℝ} (hq : Y.Q w d)
    (hw : ∀ x, Center Y.Y (w ∘ Y.ι.symm) x → ∃ y ∈ Y.S.locus, x ⤳ y)
    (hs : Value (w ∘ Y.ι.symm) Y.S.divisor s) :
    ((Y.q:ℝ) - B.val Y.v - c*idealOrder I Y.v) * s ≤ d - B.val w - c*idealOrder I w := by
  have hdim := chart_dim hp hd Y
  let f : ℝ → ℝ := fun t => Y.q*s + t*(B.val w - B.val Y.v*s +
    c*(idealOrder I w - idealOrder I Y.v*s))
  have hf : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have hle : f 1 ≤ d := rational_limit one_pos hf fun t ht ht' =>
    system_row hp (nearby.atDim hdim) ⟨hd.1,hdim.trans_lt hd.2⟩ B I hc h hq hw hs ht (by exact_mod_cast ht')
  unfold f at hle
  linarith only [hle]

include alg ch in
theorem system_from_near (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c) :
    Inverted Y B.val I c := by
  intro w d s hq hw hs
  exact system_bound_near hp nearby hd B I hc h hq
    (fun x hx => ⟨x,centered_floor Y hw x hx,specializes_iff_mem_closure.mpr (subset_closure rfl)⟩) hs


include alg ch in
theorem equality_discrete (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    {Z Y : Chart T} (B : Marks Z)
    (hpos : ∀ v d, Y.PrimeOrder v → Y.Q v d → B.val v < d)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (ha : (I : Set T.F) ⊆ Y.A)
    (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c)
    (he : (Y.q:ℝ) = B.val Y.v + c*idealOrder I Y.v)
    (v : T.F → ℝ) (hr : ∀ f, ∃ q : ℚ, v f = q) {d : ℝ} (hq : Y.Q v d)
    (hv : ∀ x, Center Y.Y (v ∘ Y.ι.symm) x → x ∈ Y.S.locus) (heq : d = B.val v + c*idealOrder I v) : Discrete v := by
  obtain ⟨H,hH,-,-,hfor,hback⟩ :=
    Chart.marked_subpair hp (fun {_} hX E N hn hk => discrepancy_prime hp hX E N hn hk) Y B hpos
  let J := I.image Y.ι
  have hj : 0 ∉ J := by
    intro h
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
    exact hz ((map_eq_zero Y.ι).mp he ▸ hg)
  have hsec (t) (ht : t ∈ J) : IsSection (0 : Divisor Y.Y) ⊤ 1 t := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR Y.data.2.1.1.2.1.1 P
    have hn : 0 ≤ Scheme.ord (Y.ι g) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (regular_on_chart Y (ha hg) _)
    simpa [ord] using hn
  have horder (u : T.F → ℝ) : idealOrder I u = idealOrder J (u ∘ Y.ι.symm) := by
    rw [idealOrder,idealOrder]
    congr 1
    ext s
    constructor
    · rintro ⟨f,hf,hf0,rfl⟩
      exact ⟨_,Finset.mem_image_of_mem Y.ι hf,(map_ne_zero _).mpr hf0,by simp⟩
    · rintro ⟨g,hg,hg0,rfl⟩
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨f,hf,(map_ne_zero _).mp hg0,by simp⟩
  have hp' := hfor _ _ hq
  rw [heq,add_sub_cancel_left,horder] at hp'
  obtain ⟨x,hx⟩ := hp'.2.1.2
  have hxS := hv x hx
  have hbound (M : Variety k) (hm : IsNormal M.S) (a : Modification M Y.Y) (P : Prime M)
      (hPx : a.f P.val ⤳ x) (d' : ℝ)
      (hP : PairDiscrepancy Y.K H (divisorial_order a P) d') :
      c * idealOrder J (divisorial_order a P) ≤ d' := by
    let w := divisorial_order a P ∘ Y.ι
    have hw : w ∘ Y.ι.symm = divisorial_order a P := by ext; simp [w]
    have hs : ∀ z, Center Y.Y (w ∘ Y.ι.symm) z → ∃ y ∈ Y.S.locus, z ⤳ y := by
      rw [hw]
      intro z hz
      have hcP : Center Y.Y (divisorial_order a P) (a.f P.val) :=
        center_modified_prime a hm P one_pos (fun f => (one_mul _).symm)
      exact ⟨x,hxS,(hP.2.1.1.center_unique hcP hz) ▸ hPx⟩
    obtain ⟨s,hS⟩ := RCartier.value_exists Y.S.divisor (realCartierOfFactorial Y.data.1 _)
      hP.2.1
    have h' := system_bound_near hp nearby hd B I hc h (hback _ _ hP) hs (s := s) (by rwa [hw])
    change ((Y.q:ℝ) - B.val Y.v - c*idealOrder I Y.v) * s ≤
      d' + B.val w - B.val w - c*idealOrder I w at h'
    rw [he,add_sub_cancel_left,sub_self,zero_mul,add_sub_cancel_right,horder,hw] at h'
    exact sub_nonneg.mp h'
  obtain ⟨r,hrr,hdisc⟩ := discrete_at_threshold hp Y.K H hH J (hi.image _) hj hsec
    (v ∘ Y.ι.symm) (fun _ => hr _) c hp' x hx hbound
  exact ⟨r,hrr,fun f => by simpa using hdisc (Y.ι f)⟩

omit alg in
private theorem value_at_point (Y : Chart T) {v : T.F → ℝ} {x : Y.Y.S}
    (hv : Center Y.Y (v ∘ Y.ι.symm) x) (h0 : v 0 = 0)
    (hp : 0 < idealOrder Y.m v) : Y.AtPoint v ∧ Y.a.f x = Y.w := by
  have hw : IsNormal Y.W.S := Y.data.2.2.2.2.2.2.1.2.1
  have hl : BddBelow {t | ∃ f ∈ Y.m, f ≠ 0 ∧ t = v f} := by
    by_contra h
    rw [idealOrder, Real.sInf_of_not_bddBelow h] at hp
    exact lt_irrefl _ hp
  have pos (f : T.F) (hf : f ∈ Y.m) (hn : f ≠ 0) : 0 < v f :=
    hp.trans_le (csInf_le hl ⟨f,hf,hn,rfl⟩)
  have center (f : T.F) (hn : f ≠ 0) (r : Y.W.S.presheaf.stalk (Y.a.f x))
      (hr : germ Y.W (Y.a.f x) r = Y.a.pull.symm (Y.ι f)) :
      0 ≤ v f ∧ (0 < v f → ¬ IsUnit r) := by
    have ht : Y.ι.symm (germ Y.Y x (Y.a.f.stalkMap x r)) = f := by
      rw [germ, Y.a.pull_stalk, show algebraMap _ _ r = _ from hr,
        RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
    have hne : Y.a.f.stalkMap x r ≠ 0 := by
      intro e
      rw [e, map_zero, map_zero] at ht
      exact hn ht.symm
    have hv' := hv _ hne
    rw [Function.comp_apply, ht] at hv'
    exact ⟨hv'.1, fun hh hunit => (hv'.2.mp hh) (hunit.map (Y.a.f.stalkMap x).hom)⟩
  have he : Y.a.f x = Y.w := by
    by_contra h
    have := Y.affine
    let V : Y.W.S.Opens := ⟨{Y.w}ᶜ,Y.closed.isOpen_compl⟩
    obtain ⟨r,hr,hrx⟩ := (isAffineOpen_top Y.W.S).exists_basicOpen_le (V := V)
      ⟨Y.a.f x,h⟩ trivial
    let f := Y.ι.symm (Y.a.pull (Y.W.S.germToFunctionField ⊤ r))
    have eq (y : Y.W.S) : germ Y.W y (Y.W.S.presheaf.germ ⊤ y trivial r) =
        Y.a.pull.symm (Y.ι f) := by
      simp only [f, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
      exact Y.W.S.algebraMap_germ_eq_germToFunctionField trivial _
    have hA : f ∈ Y.A := by
      refine Or.inr fun P _ => ?_
      have := primeStalkDVR hw P
      have hn : 0 ≤ Scheme.ord (Y.a.pull.symm (Y.ι f)) P.val :=
        (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,eq P.val⟩
      simpa [ord] using hn
    have hm : f ∈ Y.m := by
      refine ⟨hA,_,fun hu => ?_,eq Y.w⟩
      exact (hr ((Y.W.S.mem_basicOpen r Y.w trivial).mpr hu)) rfl
    have hx := (Y.W.S.mem_basicOpen r (Y.a.f x) trivial).mp hrx
    have hne : f ≠ 0 := by
      intro e
      have h' := eq (Y.a.f x)
      rw [e,map_zero,map_zero] at h'
      exact Scheme.algebraMap_functionField_ne_zero hx.ne_zero h'
    exact (center f hne _ (eq _)).2 (pos f hm hne) hx
  have data (f : T.F) (hf : f ∈ Y.A) (hn : f ≠ 0) :
      0 ≤ v f ∧ (0 < v f → f ∈ Y.m) := by
    obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Y.a.pull.symm (Y.ι f)) (by
      intro P hP
      rcases hf with e|h
      · simp [e,ord]
      · simpa using h P hP)
    let t := Y.W.S.presheaf.germ ⊤ (Y.a.f x) trivial r
    have ht : germ Y.W (Y.a.f x) t = Y.a.pull.symm (Y.ι f) :=
      (Y.W.S.algebraMap_germ_eq_germToFunctionField (x := Y.a.f x) (U := ⊤) trivial r).trans hr
    refine ⟨(center f hn t ht).1, fun hv' => ⟨hf,?_⟩⟩
    rw [← he]
    exact ⟨t,(center f hn t ht).2 hv',ht⟩
  refine ⟨⟨fun f hf => ?_, fun f hf hn => ⟨(data f hf hn).2,fun hm => pos f hm hn⟩⟩,he⟩
  by_cases hn : f = 0
  · simp [hn,h0]
  exact (data f hf hn).1

include alg ch in
-- @supports pt:4 pt:buildSequence
-- @proof pt:towerLimit | 7720 | research
/-- A cofinal tower yields a limit with normalized discrepancy at
most one, nonnegative on the starting complement, with inverse-supremum
lower bound on every nonzero element of the initial point ideal. -/
theorem towerLimit (hp : p.Prime) (hd : InRange p T) (Z X : Chart T)
    (ha : Descendant Z X) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    (a : ℝ) (hp' : 0 < a) (R : Tower B X a) :
    ∃ (u : T.F → ℝ) (d : ℝ), X.Q u d ∧ d - B.val u ≤ 1 ∧
      NonnegativeOn X.C u ∧ X.AtPoint u ∧
      ∀ f ∈ X.m, f ≠ 0 → 1/a ≤ u f := by
  refine R.limit_of_fixed hp ha hb hp' ?_ (fixedDiscrepancy hp) ?_ ?_
  · intro V hV P L hL hc
    exact discrepancy_prime hp hV P L hL hc
  · intro Y f hf
    rw [(restoreDVR Y).1] at hf
    exact hf.2
  · intro Y u d h hpos
    have hw := chart_weight h
    obtain ⟨_,_,⟨_,_,⟨_,x,hx⟩,_⟩,_⟩ := h
    exact (value_at_point Y hx hw.1 hpos).1

include alg ch in
private theorem clusterRowsAt (hp : p.Prime) (hd : InRange p T)
    (Z : Chart T) (R : WideTower Z) :
    ∃ u : T.F → ℝ, ClusterPt u (map (fun i => fun f => (R.P i).v f / (R.P i).q) atTop) ∧
      (R.Y 0).Q u 1 ∧ NonnegativeOn (R.Y 0).C u ∧
      (∀ i, idealOrder (R.I i) u = 1/(R.c 0:ℝ)) ∧
      (∀ i, u (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) ∧
      ∀ i, (R.P i).AtPoint u := by
  refine R.cluster_of_fixed hp (fun Y => (fixedDiscrepancy hp Y).2.1) ?_ ?_ ?_
  · intro Y f hf
    rw [(restoreDVR Y).1] at hf
    exact hf.2
  · intro Y u d h
    exact chart_weight h
  · intro Y u d h hpos
    have hw := chart_weight h
    obtain ⟨_,_,⟨_,_,⟨_,x,hx⟩,_⟩,_⟩ := h
    exact (value_at_point Y hx hw.1 hpos).1

include alg ch in
-- @supports pt:buildSequence
-- @proof pt:clusterRows | 7783 | research
/-- Every stage of the marked tower is saturated at a cluster valuation.
Its discrepancy is one and all point ideals have the same positive value. -/
theorem clusterRows (hp : p.Prime) (hd : InRange p T)
    (Z : Chart T) (R : MarkingTower Z) :
    ∃ u : T.F → ℝ, ClusterPt u (map (fun i => fun f => (R.P i).v f / (R.P i).q) atTop) ∧
      (R.Y 0).Q u 1 ∧ NonnegativeOn (R.Y 0).C u ∧
      (∀ i, idealOrder (R.I i) u = 1/(R.c 0:ℝ)) ∧
      ∀ i, u (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0) := by
  obtain ⟨u,hu,hq,hC,hi,hf,-⟩ := clusterRowsAt hp hd Z R.wide
  exact ⟨u,hu,hq,hC,hi,hf⟩

include alg in
private theorem positive_floor_value (Y : Chart T) {v : T.F → ℝ} {x : Y.Y.S}
    (hv : Center Y.Y (v ∘ Y.ι.symm) x) (he : Y.a.f x = Y.w) :
    ∃ s : ℝ, 0 < s ∧ Value (v ∘ Y.ι.symm) Y.S.divisor s := by
  obtain ⟨hF,hplt,_,_,_,_,hcon,_,ha,_⟩ := Y.data
  have hx : IsNormal Y.Y.S := hplt.1.2.1.1
  have rc := realCartierOfFactorial hF
  have hS : 0 ≤ Y.S.divisor := by
    intro P
    by_cases e : Y.S = P <;> simp [Prime.divisor,e]
  have hnef : Nef Y.a.f (-Y.S.divisor) := by
    apply (nefCurveCriterion Y.a.f Y.a.projective hx _ (rc _)).mpr
    intro C hh
    by_cases hz : C.cls = 0
    · simpa [Curve.cls,rc] using (congrFun hz (-Y.S.divisor)).ge
    exact le_of_lt (by simpa [Curve.cls,rc] using
      (ampleConeCriterion Y.a.f Y.a.projective hx _ (rc _)).mp ha C.cls (Session1.curve_mem hh) hz)
  have hsup : support Y.S.divisor = Y.S.locus := by
    ext y
    simp [support, Prime.divisor]
  have him : Y.w ∈ Y.a.f '' support Y.S.divisor := by
    rw [hsup]
    have := isProper_of_isProjectiveMorphism _ Y.a.projective.1
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
      (Y.a.f.isClosedMap _ (show IsClosed Y.S.locus from isClosed_closure)) Y.onFloor
    exact ⟨Y.S.val, subset_closure rfl, Y.image⟩
  have hs := saturatedSupport Y.a hcon hx Y.S.divisor hS hnef Y.w Y.closed him
    (show x ∈ Y.a.f ⁻¹' {Y.w} from he)
  rw [hsup] at hs
  have hsp : Y.S.val ⤳ x := specializes_iff_mem_closure.mpr hs
  obtain ⟨m,hm,hc⟩ := hF Y.S.divisor (by
    intro P
    by_cases e : Y.S = P
    · exact ⟨1,by simp [Prime.divisor,e]⟩
    · exact ⟨0,by simp [Prime.divisor,e]⟩)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨V,t,hxV,ht,ht'⟩ := hc x
  have : Nonempty V := ⟨x,hxV⟩
  obtain ⟨g,hg,-⟩ := regularInCodimensionOne hx V t (by
    intro P hp
    have h' := ht' P hp
    rw [Finsupp.nsmul_apply, nsmul_eq_mul] at h'
    exact_mod_cast (mul_nonneg hm'.le (show 0 ≤ Y.S.divisor P from hS P)).trans_eq h')
  let a := Y.Y.S.presheaf.germ V x hxV g
  have hag : germ Y.Y x a = t := (Y.Y.S.algebraMap_germ_eq_germToFunctionField hxV g).trans hg
  have ha0 : a ≠ 0 := by intro e; rw [e,map_zero] at hag; exact ht hag.symm
  have hnu : ¬IsUnit a := by
    intro hu
    have hB := (Y.Y.S.mem_basicOpen g x hxV).mpr hu
    have hSg := hsp.mem_open (Y.Y.S.basicOpen g).isOpen hB
    have hz := Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((Y.Y.S.mem_basicOpen g Y.S.val (hsp.mem_open V.isOpen hxV)).mp hSg)
    rw [Y.Y.S.algebraMap_germ_eq_germToFunctionField _ _, hg] at hz
    have e := ht' Y.S (hsp.mem_open V.isOpen hxV)
    simp [Prime.divisor,ord,hz] at e
    exact hm.ne' e
  have hpos := (hv a ha0).2.mpr hnu
  rw [hag] at hpos
  refine ⟨_,mul_pos (inv_pos.mpr hm') hpos, x,V,1,fun _ => (m:ℝ)⁻¹,fun _ => t,hv,hxV,
    fun _ => ht,?_,by simp⟩
  intro P hp
  simp only [Finset.univ_unique,Finset.sum_singleton,← ht' P hp,Finsupp.nsmul_apply,
    nsmul_eq_mul,inv_mul_cancel_left₀ hm'.ne']

include alg ch in
-- @proof pt:3 | 7598 | hard
/-- Once inversion holds at the rounded coefficient and the successor's
point threshold is at most that coefficient, the new floor satisfies the
reverse inequality for the old point ideal. -/
theorem roundOrder (hp : p.Prime) (hd : InRange p T)
    (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) (c : ℝ) (hc : 0 < c)
    (h : Inverted Y B.val Z.m c) (ht : threshold Y B.val ≤ c) :
    (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder Z.m Y.v := by
  obtain ⟨hA,hm,_,_,hpri,hQ⟩ := ha
  let BY : Marks Y :=
    ⟨B.count, B.f, fun i => ⟨hA (B.regular i).1, (B.regular i).2⟩, B.e, B.effective⟩
  have hby : Positive Y BY.val Y.m 0 := by
    intro v hv d hd'
    change B.val v + 0 * idealOrder Y.m v < d
    simpa only [zero_mul, add_zero] using hb v (hpri v hv) d (hQ v d hd')
  obtain ⟨r,_,hr⟩ := computesThreshold hp Y BY hby
  change sInf (Ratios Y BY.val) ≤ c at ht
  rw [hr.csInf_eq] at ht
  obtain ⟨v,d,_,hq,hpos,heq⟩ := hr.1
  have hzero := (chart_weight hq).1
  have hvalue := hq
  obtain ⟨_,_,_,⟨x,_,_,_,_,hv,_⟩,_⟩ := hvalue
  obtain ⟨hv',he⟩ := value_at_point Y hv hzero hpos
  obtain ⟨s,hs,hsv⟩ := positive_floor_value Y hv he
  have hne : ∃ f ∈ Z.m, f ≠ 0 := by
    obtain ⟨_,_,⟨w,_,_,_,hw,_⟩,-⟩ := computesThreshold hp Z B hb
    by_contra hn
    have hempty : {t | ∃ f ∈ Z.m, f ≠ 0 ∧ t = w f} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f,hf,hf',_⟩ => hn ⟨f,hf,hf'⟩
    rw [idealOrder, hempty, Real.sInf_empty] at hw
    exact lt_irrefl _ hw
  have hle : idealOrder Y.m v ≤ idealOrder Z.m v := by
    obtain ⟨f,hf,hf'⟩ := hne
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} :=
      ⟨0, fun t ⟨g,hg,_,e⟩ => e.symm ▸ hv'.1 g hg.1⟩
    exact csInf_le_csInf hbd ⟨v f,f,hf,hf',rfl⟩
      fun _ ⟨g,hg,hg',e⟩ => ⟨g,(show Z.m ⊆ Y.m from hm ▸ Set.inter_subset_right) hg,hg',e⟩
  rw [heq] at ht
  have hdiff : d - B.val v ≤ c * idealOrder Z.m v :=
    ((div_le_iff₀ hpos).mp ht).trans (mul_le_mul_of_nonneg_left hle hc.le)
  have hbound := h v d s hq hv' hsv
  exact le_of_sub_nonpos (by
    rw [← sub_sub]
    exact nonpos_of_mul_nonpos_left (hbound.trans (sub_nonpos.mpr hdiff)) hs)

-- @proof pt:persistenceBound | 7732 | routine
/-- The cluster inequality forces the subtree supremum to agree with
the old supremum and forces equality at every intermediate bound. -/
theorem persistenceBound (a c q m : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (hq : q ≤ 1) (hs : c*m ≤ q) (hm : 1/a ≤ m) :
    a = c ∧ q = 1 ∧ m = 1/c := by
  have h₁ : 1 ≤ a * m := by simpa [mul_comm] using (div_le_iff₀ ha).mp hm
  have h₂ : 0 < m := lt_of_lt_of_le (one_div_pos.mpr ha) hm
  have h₃ : a * m ≤ c * m := mul_le_mul_of_nonneg_right hac h₂.le
  have he : a = c := (mul_left_inj' h₂.ne').mp (by linarith)
  exact ⟨he, by linarith, (eq_div_iff (ha.trans_le hac).ne').mpr (by linarith)⟩

include alg in
theorem chart_residue (Z : Chart T) (f : T.F) (hf : f ∈ Z.A) :
    ∃ t : k, f - scalar T t ∈ Z.m := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Z.a.pull.symm (Z.ι f)) (by
    intro P hP
    rcases hf with e|h
    · simp [e,ord]
    · simpa using h P hP)
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Z.W.toSpec.appTop
  let R := Z.W.S.presheaf.stalk Z.w
  let t := Z.W.S.presheaf.germ ⊤ Z.w trivial
  let : Algebra k R := (g ≫ t).hom.toAlgebra
  have : LocallyOfFiniteType Z.W.toSpec := by
    obtain ⟨n,i,_,hi,e⟩ := Z.W.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← e]
    infer_instance
  have : Module.Finite k (IsLocalRing.ResidueField R) := Session1.residueFinite Z.W Z.w Z.closed
  obtain ⟨b,hb⟩ := (show Function.Surjective (algebraMap k (IsLocalRing.ResidueField R))
    from IsAlgClosed.algebraMap_bijective_of_isIntegral.2) (IsLocalRing.residue R (t r))
  change IsLocalRing.residue R (t (g b)) = _ at hb
  obtain ⟨A,hA,hs⟩ := affineRing Z
  refine ⟨b,⟨by rw [hA] at hf ⊢; exact A.sub_mem hf (hs b), t r - t (g b),?_,?_⟩⟩
  · exact (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub,hb,sub_self])
  rw [map_sub,map_sub,map_sub,Z.const,← pull_scalar Z.a,RingEquiv.symm_apply_apply]
  have eq (u : Γ(Z.W.S,⊤)) : germ Z.W Z.w (t u) = Z.W.S.germToFunctionField ⊤ u :=
    Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.w) (U := ⊤) trivial u
  exact congrArg₂ (· - ·) ((eq r).trans hr) (eq (g b))

omit alg in
theorem chart_unit (Z : Chart T) {f : T.F} (hf : f ∈ Z.A) (hm : f ∉ Z.m) :
    Z.v f = 0 := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  have hy : IsNormal Z.Y.S := Z.data.2.1.1.2.1.1
  obtain ⟨r,hr,-⟩ := regularInCodimensionOne hw ⊤ (Z.a.pull.symm (Z.ι f)) (by
    intro P hP
    rcases hf with e|h
    · simp [e,ord]
    · simpa using h P hP)
  have h : Z.w ∈ Z.W.S.basicOpen r := by
    apply (Z.W.S.mem_basicOpen r Z.w trivial).mpr
    by_contra hn
    exact hm ⟨hf,_,hn,(Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.w)
      (U := ⊤) trivial r).trans hr⟩
  have h' := (specializes_iff_mem_closure.mpr Z.onFloor).mem_open (Z.W.S.basicOpen r).isOpen h
  have := primeStalkDVR hw Z.D
  have hzero := Scheme.ord_algebraMap_eq_zero_of_isUnit ((Z.W.S.mem_basicOpen r Z.D.val trivial).mp h')
  erw [Z.W.S.algebraMap_germ_eq_germToFunctionField (x := Z.D.val) (U := ⊤) trivial r,hr] at hzero
  have heq := Z.a.ord_pull hw hy Z.S Z.D Z.image (Z.a.pull.symm (Z.ι f))
  rw [RingEquiv.apply_symm_apply] at heq
  rw [Chart.v,heq,ord,hzero,Int.cast_zero]

omit alg in
private theorem transport_nonnegative {X Y : Chart T} (ha : Descendant X Y)
    {v : T.F → ℝ} (h : Weight T v) (hy : NonnegativeOn Y.A v)
    (hx : NonnegativeOn X.C v) : NonnegativeOn Y.C v := by
  induction ha with
  | refl => exact hx
  | @tail B D _ e ih =>
    have hb := ih (fun _ hf => hy _ (e.1.1 hf))
    obtain ⟨s,_,hs0,hs,hi,hC⟩ := e.1.2.2.1
    have hzero : v s = 0 := by
      have := hy _ hi
      rw [h.inverse] at this
      exact le_antisymm (neg_nonneg.mp this) (hy _ hs)
    rw [hC]
    rintro f ⟨m,hm⟩
    by_cases h0 : f = 0
    · rw [h0,h.1]
    have hn := hb _ hm
    rwa [h.2.2.1 _ _ (pow_ne_zero _ hs0) h0,h.pow _ hs0,hzero,mul_zero,zero_add] at hn

include alg ch in
theorem tower_bad_character (hp : p.Prime) {Z X : Chart T} {B : Marks Z} {a : ℝ}
    (R : Tower B X a) : ∃ χ, BadCharacter X χ := by
  obtain ⟨χ,hχ,hker⟩ := tower_character R.Y R.step (fun i => chart_residue (R.Y i))
  have hC : X.C ⊆ ⋃ i, (R.Y i).A := by
    intro f hf
    obtain ⟨i,hi⟩ := exists_nat_gt (-X.v f)
    exact Set.mem_iUnion.mpr ⟨i+1,R.pole i f hf (by linarith)⟩
  refine ⟨χ,⟨hχ.1,fun f hf g hg => hχ.2 f (hC hf) g (hC hg)⟩,?_,?_⟩
  · simpa only [R.start] using hker 0
  intro s hs hne hfin
  obtain ⟨E,hE,hloc⟩ := localNumerators X.C ⟨s,hs⟩ hfin
  obtain ⟨g,hg,hmin⟩ := (insert s E).exists_min_image X.v ⟨s,Finset.mem_insert_self ..⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (-X.v g)
  let Y := R.Y (i+1)
  have hs' : s ∈ Y.A := R.pole i s hs (by linarith [hmin s (Finset.mem_insert_self ..)])
  have hval := chart_unit Y hs' (fun h => hne ((hker _ _ hs').mpr h))
  have hw := chart_weight (fixedDiscrepancy hp Y).2.1
  obtain ⟨A,hA,hsc⟩ := affineRing Y
  have hloc' := hloc A (by rintro _ ⟨c,rfl⟩; exact hsc c) (by change s ∈ (A : Set T.F); rwa [← hA]) (by
    change (E : Set T.F) ⊆ (A : Set T.F)
    rw [← hA]
    intro f hf
    exact R.pole i _ (hE hf) (by linarith [hmin f (Finset.mem_insert_of_mem hf)]))
  have hy : NonnegativeOn Y.A Y.v := by
    rw [(restoreDVR Y).1]
    exact fun _ hf => hf.2
  have hx : NonnegativeOn X.C Y.v := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [hf0,hw.1]
    have hs0 : s ≠ 0 := by
      intro e
      exact hne (by simpa [scalar,e] using hχ.1 0)
    obtain ⟨m,hm⟩ := hloc' f hf
    have h := hy (s^m*f) (by rw [hA]; exact hm)
    rwa [hw.2.2.1 _ _ (pow_ne_zero _ hs0) hf0,hw.pow _ hs0,hval,mul_zero,zero_add] at h
  have hd (n : ℕ) : Descendant X (R.Y n) := by
    induction n with
    | zero => rw [R.start]; exact Relation.ReflTransGen.refl
    | succ n ih => exact ih.tail ⟨R.step n,R.failed _⟩
  obtain ⟨f,hf,hv⟩ := (restoreDVR Y).2
  have h := transport_nonnegative (hd (i+1)) hw hy hx f hf
  linarith

omit alg in
theorem rebase_marks {Z X : Chart T} (ha : Descendant Z X) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) :
    ∃ M : Marks X, M.val = B.val ∧ Positive X M.val X.m 0 := by
  obtain ⟨hA,-,hpri,hQ⟩ := descendant_data ha
  let M : Marks X := ⟨B.count,B.f,fun i => ⟨hA (B.regular i).1,(B.regular i).2⟩,B.e,B.effective⟩
  refine ⟨M,rfl,fun v hv d hd => ?_⟩
  change B.val v + 0 * idealOrder X.m v < d
  simpa only [zero_mul,add_zero] using hb v (hpri v hv) d (hQ v d hd)

include alg ch in
theorem below_threshold (hp : p.Prime) (X : Chart T) (B : Marks X)
    (hb : Positive X B.val X.m 0) (I : Finset T.F) (hi : I.Nonempty)
    (hI : GeneratesIdeal X I) (t : ℚ) (ht : 0 < t) (hle : (t:ℝ) < threshold X B.val) :
    Positive X B.val I t := by
  intro v hv d hd
  rw [← order_generated hI hi (chart_weight hd) (chart_nonnegative hd)]
  rcases lt_or_ge 0 (idealOrder X.m v) with hpos|hn
  · obtain ⟨r,-,hr⟩ := computesThreshold hp X B hb
    rw [threshold,hr.csInf_eq] at hle
    have h := (lt_div_iff₀ hpos).mp (hle.trans_le (hr.2 ⟨v,d,hv,hd,hpos,rfl⟩))
    linarith
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have h := hb v hv d hd
  rw [zero_mul,add_zero] at h
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.le hn)).trans_lt h

omit alg in
private theorem transport_center {Z X : Chart T} (ha : Descendant Z X)
    {v : T.F → ℝ} (h : X.AtPoint v) (hu : NonnegativeOn X.C v) :
    Z.AtPoint v ∧ NonnegativeOn Z.C v := by
  induction ha with
  | refl => exact ⟨h,hu⟩
  | @tail A Y _ e ih =>
    obtain ⟨hle,he,⟨s,-,-,-,-,hc⟩,-⟩ := e.1
    apply ih
    · refine ⟨fun f hf => h.1 f (hle hf),fun f hf hf0 => ?_⟩
      rw [h.2 f (hle hf) hf0,he]
      exact (and_iff_right hf).symm
    · rw [hc] at hu
      exact fun f hf => hu _ ⟨0,by simpa using hf⟩

include alg ch in
theorem saturated_branch (hp : p.Prime) (hd : InRange p T)
    {Z X Y : Chart T} {B : Marks Z} (hb : Positive Z B.val Z.m 0)
    {I : Finset T.F} {t : ℚ} {c ρ : ℝ} (hs : Selected B X Y I t c ρ)
    (hi : I.Nonempty) (h : Supports Y B.val I c)
    (hmax : ∀ W, Descendant Z W → threshold W B.val ≤ c)
    (hR : ∀ W, Descendant Y W → Nonempty (Tower B W (ceiling W B.val))) :
    ∀ W, Descendant Y W → ceiling W B.val = c ∧
      ∀ d, Supports Y B.val I d → d ≤ c := by
  intro W hW
  obtain ⟨hX,hXY,hY,hI,-⟩ := hs
  have hdesc : Descendant Z Y := hX.tail ⟨hXY,hY⟩
  have hzw : Descendant Z W := hdesc.trans hW
  let L : Set ℝ := {s | ∃ V, Descendant W V ∧ s = threshold V B.val}
  have hle : ∀ u ∈ L, u ≤ c := by
    rintro _ ⟨V,hV,rfl⟩
    exact hmax _ (hzw.trans hV)
  have hmem : threshold W B.val ∈ L := ⟨W,Relation.ReflTransGen.refl,rfl⟩
  have hac : ceiling W B.val ≤ c := csSup_le ⟨_,hmem⟩ hle
  have ha : 0 < ceiling W B.val := by
    apply lt_of_lt_of_le _ (le_csSup ⟨c,hle⟩ hmem)
    obtain ⟨M,he,hm⟩ := rebase_marks hzw B hb
    obtain ⟨s,hs,hs'⟩ := computesThreshold hp W M hm
    rw [← he,threshold,hs'.csInf_eq]
    exact_mod_cast hs
  obtain ⟨R⟩ := hR W hW
  obtain ⟨u,q,hq,hle',hu,hp',hval⟩ := towerLimit hp hd Z W hzw B hb _ ha R
  obtain ⟨hcen,hn⟩ := transport_center hW hp' hu
  have hQ := (descendant_data hW).2.2.2 u q hq
  have hm : 1 / ceiling W B.val ≤ idealOrder I u := by
    obtain ⟨f,hf,hf0,he⟩ := (prime_minimum I hi hI.2.1 u).1
    have hsub : X.m ⊆ Y.m := hXY.2.1 ▸ Set.inter_subset_right
    exact (hval f ((descendant_data hW).2.1 (hsub (hI.1 hf))) hf0).trans_eq he.symm
  have hsupport := h u q hQ hcen hn
  obtain ⟨he,hq',hm'⟩ := persistenceBound _ c _ _ ha hac hle'
    (show c * idealOrder I u ≤ q - B.val u by linarith) hm
  refine ⟨he,fun d hd => ?_⟩
  have hm0 : 0 < idealOrder I u := (one_div_pos.mpr ha).trans_le hm
  apply noIncrease q (B.val u) c d _ hm0 _ (hd u q hQ hcen hn)
  have hc := ha.trans_le hac
  rw [hm', mul_one_div,div_self hc.ne']
  linarith

omit alg in
theorem rational_floor {Z Y : Chart T} (B : Marks Z) (I : Finset T.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) (hpos : 0 < idealOrder I Y.v)
    {c : ℝ} (he : (Y.q:ℝ) = B.val Y.v + c * idealOrder I Y.v) :
    ∃ b : ℚ, c = b := by
  obtain ⟨g,-,-,hg⟩ := (prime_minimum I hi hz Y.v).1
  let b := ∑ i, B.e i * (ord Y.S (Y.ι (B.f i)) : ℚ)
  let m := (ord Y.S (Y.ι g)).toNat
  have hb : (b:ℝ) = B.val Y.v := by simp [b,Marks.val,Chart.v]
  have hz' : 0 < ord Y.S (Y.ι g) := by
    rw [hg,Chart.v] at hpos
    exact_mod_cast hpos
  have hm : (m:ℝ) = idealOrder I Y.v := by
    rw [hg,Chart.v]
    unfold m
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hz'.le]
  have hm' : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [hm])
  exact rationalByOrder Y.q b m hm' c (by rwa [hb,hm])

-- @proof pt:5 | 7744 | standard
/-- In the triangular marking system the limiting order is normalized
by every row. All point ideals have the same order and consecutive rows
recover the individual function values by subtraction. -/
theorem triangularValues (B c m e f : ℕ → ℝ) (q : ℝ) (hq : q ≤ 1)
    (hb : B 0 = 0) (hc : ∀ j, 0 < c j) (he : ∀ j, 0 < e j)
    (hstep : ∀ j, B (j+1) = B j + e j * f j)
    (hrow : ∀ j, B j + c j * m j ≤ q)
    (hdesc : ∀ j l, j ≤ l → m l ≤ m j ∧ 1 ≤ B j + c j * m l) :
    q = 1 ∧ (∀ j, m j = 1 / c 0) ∧
      ∀ j, f j = (c j - c (j+1)) / (e j * c 0) := by
  have row (i) : B i + c i * m i = 1 :=
    le_antisymm ((hrow i).trans hq) (hdesc i i le_rfl).2
  have hm (j) : m j = 1 / c 0 := by
    have lo := (hdesc 0 j (Nat.zero_le j)).2
    have hi := mul_le_mul_of_nonneg_left (hdesc 0 j (Nat.zero_le j)).1 (hc 0).le
    apply (eq_div_iff (hc 0).ne').mpr
    linarith [row 0]
  refine ⟨by linarith [row 0, hrow 0], hm, fun j => ?_⟩
  have hj := row j
  have hj' := row (j+1)
  rw [hm] at hj
  rw [hm, hstep] at hj'
  apply (eq_div_iff (mul_pos (he j) (hc 0)).ne').mpr
  have h₀ := hc 0
  field_simp at hj hj'
  linarith

include alg ch in
-- @proof pt:denominators | 7810 | hard
/-- A nontrivial finite-discrepancy cluster with uniformly bounded
denominators on the complement ring is divisorial up to scale. -/
theorem boundedDenominators (hp : p.Prime) (hx : Regular X)
    (hw : IsNormal W.S) (ha : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (v : X.F → ℝ) (d : ℝ) (h : Discrepancy X v d) (hnt : ∃ f, v f ≠ 0)
    (N : ℕ) (hn : 0 < N)
    (hb : ∀ f ∈ Complement a D, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m ≤ N ∧ (m:ℝ) * v f = z) :
    Divisorial X v := by
  apply discreteIsDivisorial hp hx v d h hnt
  obtain ⟨_, -, ⟨hv, -⟩, -⟩ := h
  have hN : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  refine ⟨(N.factorial : ℝ)⁻¹, inv_pos.mpr hN, fun f => ?_⟩
  have hclear (r : Γ(W.S, ⊤)) : ∃ z : ℤ,
      (N.factorial : ℝ) * v (a.pull (algebraMap Γ(W.S, ⊤) W.F r)) = z := by
    have hr : a.pull (algebraMap Γ(W.S, ⊤) W.F r) ∈ Complement a D := by
      by_cases hr : r = 0
      · exact .inl (by simp [hr])
      refine .inr fun P _ => ?_
      rw [RingEquiv.symm_apply_apply]
      exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val, trivial⟩ hr
    obtain ⟨m, z, hm, hm', hz⟩ := hb _ hr
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hm hm'
    refine ⟨(t : ℤ) * z, ?_⟩
    rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hz]
    ring
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf, hv.1]⟩
  have := functionField_isFractionRing_of_isAffineOpen W.S ⊤ (isAffineOpen_top W.S)
  obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective Γ(W.S, ⊤) (a.pull.symm f)
  have hy' : algebraMap Γ(W.S, ⊤) W.F y ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have e := congrArg a.pull ((div_eq_iff hy').mp he)
  rw [map_mul, RingEquiv.apply_symm_apply] at e
  obtain ⟨j, hj⟩ := hclear x
  obtain ⟨l, hl⟩ := hclear y
  rw [e, hv.2.2.1 _ _ hf ((map_ne_zero_iff a.pull a.pull.injective).mpr hy')] at hj
  refine ⟨j-l, ?_⟩
  rw [Int.cast_sub, ← div_eq_inv_mul, eq_div_iff hN.ne']
  linarith

section
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}
  {x : X.S} {S : Finset (Prime X)} {a : ℝ}

private theorem value_scalar {D : Divisor X} (h : Value v D a) (c : ℝ) :
    Value v (c • D) (c*a) := by
  obtain ⟨x,U,n,d,f,hx,hu,hf,he,hv⟩ := h
  refine ⟨x,U,n,fun i => c*d i,f,hx,hu,hf,fun P hP => ?_,?_⟩
  · rw [Finsupp.smul_apply,smul_eq_mul,he P hP,Finset.mul_sum]
    simp only [mul_assoc]
  · rw [hv,Finset.mul_sum]
    simp only [mul_assoc]

private theorem value_decompose (hx : Regular X) (hw : Weight X v) (hc : Center X v x)
    (u : Prime X → ℝ) (hu : ∀ P : Prime X, Value v P.divisor (u P))
    {G : Divisor X} (hg : G.support ⊆ S) (h : Value v G a) :
    a = ∑ P ∈ S, G P * u P := by
  have hsum (s : Finset (Prime X)) :
      Value v (∑ P ∈ s, G P • P.divisor) (∑ P ∈ s, G P * u P) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty]
      exact ⟨x,⊤,0,Fin.elim0,Fin.elim0,hc,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
    | @insert P s hm ih =>
      rw [Finset.sum_insert hm,Finset.sum_insert hm]
      simpa using (value_scalar (hu P) (G P)).sub hw (value_scalar ih (-1))
  have he : (∑ P ∈ S, G P • P.divisor) = G := by
    ext Q
    rw [Finsupp.finsetSum_apply]
    by_cases hQ : Q ∈ S
    · rw [Finset.sum_eq_single_of_mem Q hQ]
      · simp [Prime.divisor]
      · intro P _ hP
        simp [Prime.divisor,hP]
    · have h0 : G Q = 0 := Finsupp.notMem_support_iff.mp fun h => hQ (hg h)
      rw [h0]
      exact Finset.sum_eq_zero fun P hP => by
        have hn : P ≠ Q := by rintro rfl; contradiction
        simp [Prime.divisor,hn]
  have H := hsum S
  rw [he] at H
  exact h.unique hw hx.normal H

private theorem prime_values (hx : Regular X) (hw : Weight X v) (hc : Center X v x) :
    ∃ u : Prime X → ℝ, (∀ P : Prime X, Value v P.divisor (u P)) ∧
      ∀ P : Prime X, x ∉ P.locus → u P = 0 := by
  choose u hu using fun P : Prime X =>
    RCartier.value_exists P.divisor (hx.realCartier _) (v := v) ⟨hw,x,hc⟩
  refine ⟨u,hu,fun P hP => ?_⟩
  apply Value.unique hw hx.normal (hu P)
  let V : X.S.Opens := ⟨P.locusᶜ,isClosed_closure.isOpen_compl⟩
  refine ⟨x,V,0,Fin.elim0,Fin.elim0,hc,hP,fun i => Fin.elim0 i,?_,by simp⟩
  intro Q hQ
  have hn : P ≠ Q := by rintro rfl; exact hQ (subset_closure (Set.mem_singleton _))
  simp [Prime.divisor,hn]

private theorem evaluate_profile_on_regular (hx : Regular X) (hw : Weight X v) (hc : Center X v x)
    (u : Prime X → ℝ) (hu : ∀ P : Prime X, Value v P.divisor (u P))
    (H : Profile X)
    (hf : ∀ f ∈ H.support, ∀ E : Prime X, ord E f ≠ 0 → E ∈ S) :
    evaluate H v = ∑ P ∈ S, evaluate H (fun f => (ord P f : ℝ)) * u P := by
  have he (f : X.F) (h : f ∈ H.support) :
      v f = ∑ P ∈ S, (ord P f : ℝ) * u P := by
    by_cases h0 : f = 0
    · simp [h0,hw.1,ord]
    obtain ⟨G,hg,-⟩ := principalExists f h0
    have hv : Value v G (v f) :=
      ⟨x,⊤,1,fun _ => 1,fun _ => f,hc,trivial,fun _ => h0,fun P _ => by simp [hg.2 P],by simp⟩
    have hs : G.support ⊆ S := by
      intro P hP
      exact hf f h P (fun h0' => Finsupp.mem_support_iff.mp hP (by rw [hg.2,h0',Int.cast_zero]))
    simpa only [hg.2] using value_decompose hx hw hc u hu hs hv
  simp only [evaluate,Finsupp.sum,Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun f h => ?_
  rw [he f h,Finset.mul_sum]
  simp only [mul_assoc]

private theorem crossed_bound (hx : Regular X) {D : Divisor X} (hs : SNCAt D x)
    {J : Prime X} (hj : J ∈ D.support) (hc : Center X v x) (ha : Discrepancy X v a)
    (u : Prime X → ℝ) (hu : ∀ P : Prime X, Value v P.divisor (u P))
    (hz : ∀ P : Prime X, x ∉ P.locus → u P = 0) :
    0 ≤ a - u J ∧
      ∀ P ∈ D.support.erase J, 0 ≤ u P ∧ u P ≤ a - u J := by
  obtain ⟨K, ⟨hn,hK,hcart⟩, ⟨hw,-⟩, hlu⟩ := ha
  obtain ⟨_,n,t,hd,hspan,m,hm,he⟩ := hs
  let w := fun i => v (germ X x (t i))
  have hnn (i) : 0 ≤ w i := hc.nonneg hw _
  have push : PushesTo (Modification.identity X) K K := by
    intro Q E h
    rw [show E = Q from Subtype.ext h]
  have pull : PullsTo (Modification.identity X) (K+0) (K+0) := by
    intro Q
    obtain ⟨U,r,c,g,hQ,hg,h⟩ := hcart.localData Q.val
    exact ⟨U,r,c,g,hQ,hg,h,h Q hQ⟩
  have hzero : Value v (K - (K+0)) 0 := by
    rw [add_zero, sub_self]
    exact ⟨x, ⊤, 0, Fin.elim0, Fin.elim0, hc, trivial, fun i => Fin.elim0 i, by simp, by simp⟩
  have hsum : ∑ i, w i ≤ a := by
    apply hlu.1
    exact ⟨X,hx,.identity X,K,K+0,hK,push,pull,x,n,t,0,hc,hd,hspan,hzero,(zero_add _).symm⟩
  have hval (P : Prime X) (hP : P ∈ D.support) (h : x ∈ P.locus) :
      u P = w (m ⟨P,Finsupp.mem_support_iff.mp hP,h⟩) := by
    let I : {Q : Prime X // D Q ≠ 0 ∧ x ∈ Q.locus} := ⟨P,Finsupp.mem_support_iff.mp hP,h⟩
    obtain ⟨U,hU,hg⟩ := he I
    have eq : EquationOn P.divisor U (germ X x (t (m I))) := hg
    exact Value.unique hw hn (hu P) ⟨x,U,1,fun _ => 1,fun _ => germ X x (t (m I)),
      hc,hU,fun _ => eq.1,fun Q hQ => by simp [eq.2 Q hQ],by simp [w,I]⟩
  have hbase (P : Prime X) (hP : P ∈ D.support) : 0 ≤ u P ∧ u P ≤ a := by
    by_cases h : x ∈ P.locus
    · rw [hval P hP h]
      exact ⟨hnn _, (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _)).trans hsum⟩
    rw [hz P h]
    exact ⟨le_rfl,(Finset.sum_nonneg (fun i _ => hnn i)).trans hsum⟩
  have hpos := sub_nonneg.mpr (hbase J hj).2
  refine ⟨hpos,fun P hP => ?_⟩
  obtain ⟨hne,hP⟩ := Finset.mem_erase.mp hP
  refine ⟨(hbase P hP).1,?_⟩
  by_cases h : x ∈ P.locus
  · by_cases hj' : x ∈ J.locus
    · rw [hval P hP h, hval J hj hj',le_sub_iff_add_le]
      refine le_trans ?_ hsum
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (m ⟨J,Finsupp.mem_support_iff.mp hj,hj'⟩))]
      refine add_le_add_left (Finset.single_le_sum (fun i _ => hnn i)
        (Finset.mem_erase.mpr ⟨fun eq => hne (congrArg Subtype.val (hm eq)),Finset.mem_univ _⟩)) _
    rw [hz J hj',sub_zero]
    exact (hbase P hP).2
  rwa [hz P h]

end

include alg ch in
-- @proof pt:6 | 7840 | hard
/-- On a smooth chart where the crepant boundary is supported only on
the smooth prime, equality of normalized discrepancy and the prescribed
prime value rules out a proper subcentre. The valuation is proportional
to the normalized prime order. -/
theorem isolatePrime (hp : p.Prime) (hx : Regular X) (J : Prime X) (hj : SmoothPrime J)
    (Θ : Divisor X) (ht : Θ J < 1) (v : X.F → ℝ) (x : X.S)
    (hc : Center X v x) (hΘ : ∀ P : Prime X, Θ P ≠ 0 → x ∈ P.locus → P = J)
    (hl : ℝ) (hq : Scores J Θ v 1 hl) (hv : Value v J.divisor (1 / (1-Θ J))) :
    Proportional v (primeWeight J Θ) := by
  by_contra hprop
  obtain ⟨a,t,j,ha,hΘ',_,he,_⟩ := hq
  have hw := ha.choose_spec.2.1.1
  obtain ⟨u,hu,hz⟩ := prime_values hx hw hc
  have hj' := Value.unique hw hx.normal (hu J) hv
  have hval : t = Θ J * (1/(1-Θ J)) := by
    have hs : Θ.support ⊆ insert J Θ.support := Finset.subset_insert _ _
    rw [value_decompose hx hw hc u hu hs hΘ', Finset.sum_eq_single_of_mem J
      (Finset.mem_insert_self _ _),hj']
    intro Q _ hne
    by_cases h0 : Θ Q = 0
    · rw [h0,zero_mul]
    rw [hz Q (fun h => hne (hΘ Q h0 h)),mul_zero]
  have hpos := sub_pos.mpr ht
  have hlt := strict_smooth_score hx hj ht ha hv (one_div_pos.mpr hpos) hprop
  have eq : (1 - Θ J) * (1/(1-Θ J)) = 1 := mul_div_cancel₀ _ hpos.ne'
  linarith

include alg ch in
-- @proof pt:profiles | 7874 | research
/-- For finitely many profiles normalized at a prime, a fixed constant
bounds their discrepancy errors by the transverse discrepancy on a smooth
model where the prime, boundary and principal supports have strict crossings. -/
theorem profileBound (hp : p.Prime) (hx : Regular X) (J : Prime X) (Θ : Divisor X)
    (hj : SmoothPrime J) (ht : Θ J < 1) (P : Finset (Profile X))
    (hn : ∀ H ∈ P, evaluate H (primeWeight J Θ) = 1)
    (D : Divisor X) (hs : ∀ x, SNCAt D x) (hd : J ∈ D.support)
    (hb : Θ.support ⊆ D.support)
    (hf : ∀ H ∈ P, ∀ f ∈ H.support, ∀ E : Prime X, ord E f ≠ 0 → E ∈ D.support) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ H ∈ P, ∀ v q l, Scores J Θ v q l →
      |q - evaluate H v| ≤ c*l := by
  let e (H : Profile X) (E : Prime X) := evaluate H (fun f => (ord E f : ℝ))
  let C (H : Profile X) := 1 + ∑ E ∈ D.support.erase J, |Θ E + e H E|
  have hC (H) : 0 ≤ C H := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨∑ H ∈ P, C H,Finset.sum_nonneg fun H _ => hC H,fun H hH v q l hsc => ?_⟩
  obtain ⟨a,t,j,ha,hΘ,hj',hqa,hl⟩ := hsc
  have hw := ha.choose_spec.2.1.1
  obtain ⟨x,hx'⟩ := ha.choose_spec.2.1.2
  obtain ⟨u,hu,hz⟩ := prime_values hx hw hx'
  have hju := Value.unique hw hx.normal hj' (hu J)
  obtain ⟨hln,hbound⟩ := crossed_bound hx (hs x) hd hx' ha u hu hz
  rw [hju] at hl
  have hle := Finset.single_le_sum (f := C) (fun H _ => hC H) hH
  have hl' : 0 ≤ l := hl.symm ▸ hln
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hl')
  have he : Θ J + e H J = 1 := by
    have heq := hn H hH
    unfold primeWeight evaluate Finsupp.sum at heq
    simp only [← mul_div_assoc, ← Finset.sum_div] at heq
    have eq : e H J = 1 - Θ J := by
      simpa only [e,evaluate,Finsupp.sum,one_mul] using (div_eq_iff (sub_pos.mpr ht).ne').mp heq
    rw [eq]
    ring
  let S := D.support.erase J
  let b := fun E => Θ E + e H E
  have heq : q - evaluate H v = l - ∑ E ∈ S, b E * u E := by
    rw [hqa, value_decompose hx hw hx' u hu hb hΘ,
      evaluate_profile_on_regular hx hw hx' u hu H (hf H hH),sub_sub,← Finset.sum_add_distrib]
    simp only [← add_mul]
    rw [← Finset.add_sum_erase _ _ hd]
    change a - (b J * u J + ∑ E ∈ S, b E * u E) = _
    rw [show b J = 1 from he,one_mul,hl]
    ring
  rw [heq]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg hl']
  unfold C
  rw [add_mul,one_mul,Finset.sum_mul]
  refine add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _
  exact Finset.sum_le_sum fun E hE => by
    rw [abs_mul,abs_of_nonneg (hbound E hE).1]
    exact mul_le_mul_of_nonneg_left ((hbound E hE).2.trans_eq hl.symm) (abs_nonneg _)

-- @proof pt:perturbBound | 7959 | standard
/-- Subtracting the perturbed threshold and using the fixed transverse
error bound yields the uniform lower estimate for each kernel function. -/
theorem perturbationBound (c η C L b g u m n d : ℝ) (hc : 0 < c) (hη : 0 < η)
    (hu : 0 < u) (hm : 0 < m) (hn : 0 < n) (he : n*u = m/c) (hd : d ≤ n*g)
    (hb : η*b ≤ (C+η)*L + (η/m)*d) :
    -c*(1+C/η)*u*L ≤ g-c*u*b := by
  have hm' : m = n * u * c := ((eq_div_iff hc.ne').mp he).symm
  have hb' := hb.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hd (div_pos hη hm).le) _)
  rw [hm'] at hb'
  field_simp at hb' ⊢
  linarith

include alg ch in
-- @proof pt:7 | 7921 | research
/-- Residual perturbation contradicts isolation by a finite list of
profiles. Hence no sequence with the stated residue, transverse bounds
and profile inequalities can exist. -/
theorem excludeResidualSequence (hp : p.Prime) (hx : Regular X) (hw : IsNormal W.S)
    (ha : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (J : Prime X) (hj : SmoothPrime J) (Θ : Divisor X)
    (H : ResidualData J Θ (Complement a D))
    (hres : ∀ f ∈ Complement a D, ∃ t : k,
      f = scalar X t ∨ 0 < primeWeight J Θ (f - scalar X t))
    (hiso : ∀ w q l, SameResidue (Complement a D) (primeWeight J Θ) w →
      Scores J Θ w q l → 0 < q → (∀ i, q ≤ evaluate (H.rows i) w) →
      Proportional w (primeWeight J Θ)) : False := by
  obtain ⟨ε, hε, hpert⟩ := residualPerturbation hp hx hw ha a D J hj Θ H hres
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn hε
  obtain ⟨w, hres', hne, _, q, l, hsc, _, hq, he⟩ :=
    hpert s (by exact_mod_cast hs) hs'
  exact hne (hiso w q l hres' hsc hq he)

section
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {p : ℕ} [CharP k p]

/-- Evaluate the added divisor on a further SNC model and use that model
as a discrepancy test on the base. This works for arbitrary centered
weights without first approximating by divisorial valuations. -/
private theorem trace_above (hp : p.Prime) {a : Modification Y X} (hy : Regular Y)
    {K B : Divisor X} {L G E : Divisor Y}
    (hl : PushesTo a L K) (hG : PullsTo a (K+B) (L+G)) (hlc : SubLC L (G+E))
    {v : X.F → ℝ} {d e : ℝ} (hd : PairDiscrepancy K B v d)
    (he : Value (v ∘ a.pull.symm) E e) : e ≤ d := by
  have hpair : SubPair L G := ⟨hy.normal,hlc.1.2.1,hy.realCartier _⟩
  obtain ⟨W,b,N,A,H,hw,hN,hn,hA,hH,hs⟩ :=
    Session3.resolvePencil hp hpair E (hy.realCartier E)
  let c := Resolution.compose a b
  have hsnc : ∀ x, SNCAt (A+H) x := by simpa using hs 1
  have hr : Regular W := fun x => (hsnc x).1
  have hle (P : Prime W) : (A+H) P ≤ 1 := by
    obtain ⟨r,hD,h0⟩ := hlc.2 W hw b P
    have hg : LogDiscrepancy b L (G+E) P (1-(A+H) P) := by
      refine ⟨N,hN,hn,?_⟩
      rw [show 1+N P-(1-(A+H) P) = (N+A) P+H P by simp only [Finsupp.add_apply]; ring,
        ← add_assoc]
      exact Bounded.coeffAdd (hA P) (hH P)
    exact sub_nonneg.mp (h0.trans_eq (Bounded.discUnique hlc.1 hw hD hg))
  obtain ⟨hu,x,hx⟩ := (hd.2.1.pull a).pull b
  obtain ⟨n,t,z,hdim,hspan,hval,hbound⟩ := snc_value_le (hsnc x) hle hu hx
  have hvalE : Value ((v ∘ a.pull.symm) ∘ b.pull.symm) H e := by
    obtain ⟨y,U,m,r,f,hy',hU,hf,hEq,he'⟩ := he
    rw [(hd.2.1.pull a).1.center_unique hy' (hx.downstairs b)] at hU
    refine ⟨x,b.f ⁻¹ᵁ U,m,r,fun i => b.pull (f i),hx,hU,
      fun i => (map_ne_zero b.pull).mpr (hf i),fun P hP => ?_,by simpa using he'⟩
    exact (hH P).unique ⟨U,m,r,f,hP,hf,hEq,rfl⟩ hy.normal
  have hval' : Value (v ∘ c.pull.symm) (N-(N+A)) (e-z) := by
    rw [show N-(N+A) = H-(A+H) by abel]
    exact hvalE.sub hu hval
  have hpush : PushesTo c N K := PushesTo.compose rfl hd.1.1 hy.normal hl hn
  have hpull : PullsTo c (K+B) (N+A) := PullsTo.compose rfl hd.1.1 hy.normal hG hA hd.1.2.2
  refine le_trans ?_ (hd.2.2.1 (show Test K B v
    (e-z + ∑ i, ((v ∘ a.pull.symm) ∘ b.pull.symm) (germ W x (t i))) from
    ⟨W,hr,c,N,N+A,hN,hpush,hpull,x,n,t,e-z,hx,hdim,hspan,hval',rfl⟩))
  linarith

/-- Use the trace estimate for the reduced SNC support. Decreasing its
coefficients to the crepant ones preserves all discrepancy inequalities. -/
private theorem sublc_of_trace {L G R D : Divisor X} (hx : Regular X)
    (hL : IsCanonical L) (hr : Dilution.ReducedSNC R) (hle : G ≤ R)
    {b : ℝ} (hb : 0 < b)
    (hbound : ∀ (T : Variety k), IsNormal T.S → ∀ (f : Modification T X) (E : Prime T)
      (δ z : ℝ), LogDiscrepancy f L R E δ → PullbackCoeff f D E z → z ≤ b * δ) :
    SubLC L (G + b⁻¹ • D) := by
  have hlc := (sncSubLC L R ⟨hx.normal,hL,hx.realCartier _⟩ hr.2).mpr
    (fun P => (hr.1 P).elim (fun h => h.trans_le zero_le_one) (fun h => h.le))
  refine ⟨⟨hx.normal,hL,hx.realCartier _⟩, fun T ht f E => ?_⟩
  obtain ⟨δ,hδ,_⟩ := hlc.2 T ht f E
  obtain ⟨u,hu,_⟩ := pullbackCoeffUnique hx.normal ht f E (R-G) (hx.realCartier _)
  obtain ⟨z,hz,_⟩ := pullbackCoeffUnique hx.normal ht f E D (hx.realCartier _)
  have hu' := Bounded.coeffNonneg hx.normal ht (hx.realCartier _) (sub_nonneg.mpr hle) hu
  have hz' := (inv_mul_le_iff₀ hb).mpr (hbound T ht f E δ z hδ hz)
  have hg : LogDiscrepancy f L G E (δ+u) := by
    simpa using Bounded.discSub hδ (Bounded.coeffSmul hu (-1))
  exact ⟨_,Bounded.discSub hg (Bounded.coeffSmul hz b⁻¹),
    sub_nonneg.mpr (hz'.trans (le_add_of_nonneg_right hu'))⟩

private theorem smooth_prime_lc {K : Divisor X} (hK : IsCanonical K) (hx : Regular X)
    {J : Prime X} (hj : SmoothPrime J) : SubLC K J.divisor := by
  have hsnc (x : X.S) : SNCAt J.divisor x := by
    by_cases h : x ∈ J.locus
    · exact hj x h
    obtain ⟨hr,n,t,hd,hs,-⟩ := hx.snc_zero x
    have he (P : {P : Prime X // J.divisor P ≠ 0 ∧ x ∈ P.locus}) : False := by
      have he : J = P.val := by
        by_contra hn
        exact P.property.1 (by simp [Prime.divisor,Finsupp.single_apply,hn])
      exact h (he.symm ▸ P.property.2)
    exact ⟨hr,n,t,hd,hs,fun P => (he P).elim,fun {P} => (he P).elim,fun P => (he P).elim⟩
  exact (sncSubLC K J.divisor ⟨hx.normal,hK,hx.realCartier _⟩ hsnc).mpr
    fun P => by simp [Prime.divisor,Finsupp.single_apply]; split <;> simp

private theorem reduced_crepant {G : Divisor X} (hs : ∀ x, SNCAt G x) (hle : ∀ P, G P ≤ 1) :
    ∃ R, Dilution.ReducedSNC R ∧ G ≤ R := by
  let R : Divisor X := ∑ P ∈ G.support, P.divisor
  have hr (P : Prime X) : R P = if P ∈ G.support then 1 else 0 := by
    simp [R, Prime.divisor, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨R,⟨fun P => by rw [hr]; split <;> simp,fun x => snc_truncate (hs x) ?_⟩,?_⟩
  · intro P h
    by_contra hn
    exact h (by simp [hr,hn])
  · intro P
    rw [hr]
    split
    · exact hle _
    · rename_i h
      exact (Finsupp.notMem_support_iff.mp h).le

/-- After principalizing the system, the divisor M removes the common
orders of the generating functions. -/
private def FreeSpan (a : Modification Y X) (I : Finset X.F) (M : Divisor Y) : Prop :=
  (∀ f ∈ Submodule.span k (I : Set X.F), f ≠ 0 → ∀ P : Prime Y,
    0 ≤ (ord P (a.pull f) : ℝ) + M P) ∧
  ∀ x : Y.S, ∃ f ∈ Submodule.span k (I : Set X.F), GeneratesAt M 1 (a.pull f) x

private theorem free_span_system (hy : Regular Y)
    {a : Modification Y X} {I : Finset X.F} {M : Divisor Y} (hs : FreeSpan a I M) :
    ∃ U : Dilution.FreeSystem Y, U.D = M ∧
      ∀ s ∈ U.V, ∃ f ∈ Submodule.span k (I : Set X.F), a.pull f = s := by
  let e : X.F →ₗ[k] Y.F := (AlgEquiv.ofCommutes a.pull a.pull_constants).toLinearMap
  let V := Submodule.span k (I : Set X.F)
  have hfin : Module.Finite k V := Module.Finite.span_of_finite k I.finite_toSet
  have hcart : Cartier M := by
    apply hy.integralCartier
    intro P
    obtain ⟨f,_,_,V,hV,h⟩ := hs.2 P.val
    have he := h P hV
    simp only [Nat.cast_one,one_mul] at he
    exact ⟨-ord P (a.pull f),by rw [Int.cast_neg]; linarith⟩
  refine ⟨⟨M,hcart,V.map e,Module.Finite.map _ _,?_,?_⟩,rfl,fun _ h => h⟩
  · rintro _ ⟨f,hf,rfl⟩
    by_cases h : f = 0
    · exact Or.inl (by rw [h,map_zero])
    exact (unroundedSectionTest M ⊤ 1 (a.pull f) ((map_ne_zero a.pull).mpr h)).mpr
      fun P _ => by simpa using hs.1 _ hf h P
  · intro x
    obtain ⟨f,hf,he⟩ := hs.2 x
    exact ⟨e f,Submodule.mem_map_of_mem hf,he⟩

private theorem free_span_measure (hy : Regular Y)
    {a : Modification Y X} {I : Finset X.F} (hi : I.Nonempty) (hz : 0 ∉ I)
    {M : Divisor Y} (hs : FreeSpan a I M)
    {m : ℕ} (g : Fin m → X.F) (hg : ∀ i, g i ≠ 0) (D : Fin m → Divisor Y)
    (hd : ∀ i, Principal (D i-M) (a.pull (g i)))
    (v : X.F → ℝ) (hv : Centered X v) (r : ℝ) :
    Value (v ∘ a.pull.symm) (r • ∑ i, D i)
      (r * (v (∏ i, g i) - (m:ℝ) * idealOrder I v)) := by
  obtain ⟨hw,x,hx⟩ := hv.pull a
  obtain ⟨t,ht,ht0,U,hU,ht'⟩ := hs.2 x
  have ht0' := (map_ne_zero a.pull).mp ht0
  have hM (P : Prime Y) (h : P.val ∈ U) : (ord P (a.pull t) : ℝ) + M P = 0 := by
    simpa using ht' P h
  have eq (f : X.F) (hf : f ≠ 0) : (v ∘ a.pull.symm) (a.pull (f / t)) = v f - v t := by
    simp only [Function.comp_apply,RingEquiv.symm_apply_apply,div_eq_mul_inv,
      hv.1.2.2.1 f _ hf (inv_ne_zero ht0'),hv.1.inverse,sub_eq_add_neg]
  have he : idealOrder I v = v t := by
    have hmin := prime_minimum I hi hz v
    refine le_antisymm
      (lower_on_span hv.1 (fun f hf => hmin.2 ⟨f,hf,fun e => hz (e ▸ hf),rfl⟩) ht ht0') ?_
    obtain ⟨f,hf,hf0,hval⟩ := hmin.1
    rw [hval,← sub_nonneg,← eq _ hf0]
    obtain ⟨u,hu⟩ := Session1.germ_of_order_nonneg hy.normal hU (a.pull (f/t)) (by
      intro P hP
      rw [map_div₀,ord,Scheme.ord_div _ ((map_ne_zero a.pull).mpr hf0) ht0]
      have hbound : (ord P (a.pull t) : ℝ) ≤ ord P (a.pull f) := by
        linarith only [hs.1 _ (Submodule.subset_span hf) hf0 P,hM P hP]
      exact sub_nonneg.mpr (Int.cast_le.mp hbound))
    rw [← hu]
    exact hx.nonneg hw _
  have hm : Value (v ∘ a.pull.symm) (r • ∑ i, D i)
      (∑ i, r * (v ∘ a.pull.symm) (a.pull (g i / t))) := by
    apply Value.of_finite hx U hU (fun _ => r) (fun i => a.pull (g i / t))
      (fun i => (map_ne_zero a.pull).mpr (div_ne_zero (hg i) ht0'))
    intro P hP
    rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg (r*·) ?_
    rw [map_div₀,ord,Scheme.ord_div _ (hd i).1 ht0,Int.cast_sub]
    have hh := (hd i).2 P
    rw [Finsupp.sub_apply] at hh
    change D i P = (ord P (a.pull (g i)):ℝ) - (ord P (a.pull t):ℝ)
    linarith only [hh,hM P hP]
  rw [hv.1.prod _ _ (fun i _ => hg i),he]
  simp_rw [fun i => eq (g i) (hg i)] at hm
  simpa only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hm

private theorem free_span_order (hx : Regular X) (hy : Regular Y)
    {J : Prime X} {a : Modification Y X}
    {I : Finset X.F} (hi : I.Nonempty) (hz : 0 ∉ I)
    {d : ℤ} (ho : ∀ f ∈ I, ord J f = d) {M : Divisor Y} (hs : FreeSpan a I M)
    {P : Prime Y} (hP : a.f P.val = J.val)
    {f : X.F} (hf : f ∈ Submodule.span k (I : Set X.F))
    {D : Divisor Y} (hd : Principal (D-M) (a.pull f)) (hzero : D P = 0) :
    ord J f = d := by
  have hf0 := (map_ne_zero a.pull).mp hd.1
  have hle : (d:ℝ) ≤ ord J f := by
    refine lower_on_span (divisorial_weight hx.normal (.identity X) J) (m := d) ?_ hf hf0
    intro g hg
    exact le_of_eq (congrArg Int.cast (ho g hg).symm)
  obtain ⟨g,hg⟩ := hi
  have hh := hs.1 g (Submodule.subset_span hg) (fun e => hz (e ▸ hg)) P
  have h := hd.2 P
  rw [Finsupp.sub_apply,hzero,a.ord_pull hx.normal hy.normal P J hP] at h
  rw [a.ord_pull hx.normal hy.normal P J hP,ho g hg] at hh
  exact Int.cast_injective (α := ℝ) (le_antisymm (by linarith) hle)

private theorem dilute_free (hp : p.Prime) (hx : Regular X) (J : Prime X)
    (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (d : ℤ) (ho : ∀ f ∈ I, ord J f = d) (ε : ℝ) (he : 0 < ε)
    (a : Modification Y X) (hy : Regular Y)
    {K : Divisor X} {L G M : Divisor Y} (hlc : SubLC K J.divisor)
    (hL : IsCanonical L) (hl : PushesTo a L K)
    (hG : PullsTo a (K+J.divisor) (L+G)) (hs : ∀ x, SNCAt G x) (hM : FreeSpan a I M) :
    ∃ (m : ℕ) (g : Fin m → X.F), 0 < m ∧
      (∀ i, g i ∈ spanOf X I ∧ g i ≠ 0 ∧ ord J (g i) = d) ∧
      ∀ v t j, Discrepancy X v t → Value v J.divisor j →
        v (∏ i, g i) / (m:ℝ) ≤ idealOrder I v + ε*(t-j) := by
  have hle (P : Prime Y) : G P ≤ 1 := by
    obtain ⟨r,hD,h0⟩ := hlc.2 Y hy.normal a P
    have hg : LogDiscrepancy a K J.divisor P (1-G P) := by
      refine ⟨L,hL,hl,?_⟩
      rw [show 1+L P-(1-G P) = (L+G) P by rw [Finsupp.add_apply]; ring]
      exact hG P
    exact sub_nonneg.mp (h0.trans_eq (Bounded.discUnique hlc.1 hy.normal hD hg))
  obtain ⟨R,hR,hr⟩ := reduced_crepant hs hle
  obtain ⟨U,hU,hspan⟩ := free_span_system hy hM
  have hsmooth : Smooth Y.toSpec := by
    have := Y.locallyFiniteType
    exact smooth_of_isRegular_over_perfectField Y.toSpec
      ((isRegular_iff_regular_stalks Y.S).mpr ⟨inferInstance,hy⟩)
  obtain ⟨n,hn⟩ : ∃ n : ℕ, topologicalKrullDim Y.S = n := ⟨_,Y.genericDimension.2⟩
  obtain ⟨b,hb,havg⟩ := Dilution.simultaneousAverage hp hsmooth hn L R hL hR (fun _ : Fin 1 => U)
  obtain ⟨m,hm⟩ := exists_nat_gt ((b:ℝ)/ε)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hm' := lt_trans (div_pos hb' he) hm
  obtain ⟨F,hF,_,_,hbound⟩ := havg (fun _ => m)
  let D := F 0
  have hchoose (i : Fin m) : ∃ f ∈ Submodule.span k (I : Set X.F),
      Principal (D i-M) (a.pull f) := by
    obtain ⟨s,hs,hpr⟩ := (hF 0 i).2
    obtain ⟨f,hf,h⟩ := hspan s hs
    refine ⟨f,hf,?_⟩
    rw [h,← hU]
    exact hpr
  choose g hg hg' using hchoose
  have hg0 (i) : g i ≠ 0 := (map_ne_zero a.pull).mp (hg' i).1
  have htest : SubLC L (G+(b:ℝ)⁻¹ • ∑ i, D i) := by
    apply sublc_of_trace hy hL hR hr hb'
    simpa only [Fin.sum_univ_one] using hbound
  refine ⟨m,g,by exact_mod_cast hm',fun i => ⟨?_,hg0 i,?_⟩,fun v t j ht hj => ?_⟩
  · obtain ⟨u,_,hu⟩ := Submodule.mem_span_finset.mp (hg i)
    exact ⟨u,by simpa only [scalar,← Algebra.smul_def] using hu.symm⟩
  · obtain ⟨P,hP,-⟩ := a.primeOver hx.normal J
    have hGP : G P = 1 := by
      have h := Bounded.coeffSource hx.normal hy.normal hlc.1.2.2 (hG P) J hP
      rw [Finsupp.add_apply,hl J P hP,Finsupp.add_apply] at h
      simpa [Prime.divisor] using h
    have h := htest.bound P
    rw [Finsupp.add_apply,hGP,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply] at h
    have hsum : ∑ i, D i P ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith only [h] : (b:ℝ)⁻¹ * (∑ i, D i P) ≤ 0)
        (inv_pos.mpr hb')
    have hzero : D i P = 0 := le_antisymm
      ((Finset.single_le_sum (f := fun j => D j P) (fun j _ => (hF 0 j).1 P)
        (Finset.mem_univ i)).trans hsum) ((hF 0 i).1 P)
    exact free_span_order hx hy hi hz ho hM hP (hg i) (hg' i) hzero
  have ht' := ht.pair_zero (K := K) ⟨hx.normal,hlc.1.2.1,hx.realCartier _⟩
  have hj' : PairDiscrepancy K J.divisor v (t-j) :=
    ht'.subtract hx (by simpa using hj)
  have hest := trace_above hp hy hl hG htest hj'
    (free_span_measure hy hi hz hM g hg0 D hg' v ht'.2.1 (b:ℝ)⁻¹)
  have hbound' := (inv_mul_le_iff₀ hb').mp hest
  have hdiff : 0 ≤ t-j := by
    have hsub : SubLC L (G+(0:Divisor Y)) := by
      rw [add_zero]
      exact (sncSubLC L G ⟨hy.normal,hL,hy.realCartier _⟩ hs).mpr hle
    obtain ⟨x,hx'⟩ := (ht'.2.1.pull a).2
    exact trace_above hp hy hl hG hsub hj'
      ⟨x,⊤,0,Fin.elim0,Fin.elim0,hx',trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  have hle' := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hm).le hdiff
  rw [div_le_iff₀ hm']
  linarith only [hbound',hle']

/-- Cancel the poles of a finite spanning family by a common integral
divisor. Regularity makes this shift Cartier. -/
private theorem shifted_span (hx : Regular X) (I : Finset X.F)
    (hi : I.Nonempty) (hz : 0 ∉ I) :
    ∃ E : Divisor X, LinearSystem E (Submodule.span k (I : Set X.F)) := by
  let q : Prime X → ℝ := fun P => -idealOrder I (fun f => (ord P f:ℝ))
  have hq : (Function.support q).Finite := by
    refine (I.finite_toSet.biUnion (fun f _ => finiteOrderSupport f)).subset ?_
    intro P hP
    obtain ⟨f,hf,_,he⟩ := (prime_minimum I hi hz (fun f => (ord P f:ℝ))).1
    exact Set.mem_iUnion₂.mpr ⟨f,hf,fun h => hP (by simp [q,he,h])⟩
  let E : Divisor X := Finsupp.ofSupportFinite q hq
  have he (P) : E P = -idealOrder I (fun f => (ord P f:ℝ)) := rfl
  have hc : Cartier E := by
    apply hx.integralCartier
    intro P
    obtain ⟨f,_,_,hh⟩ := (prime_minimum I hi hz (fun f => (ord P f:ℝ))).1
    exact ⟨-ord P f,by rw [he,hh,Int.cast_neg]⟩
  obtain ⟨s,hs⟩ := id hi
  refine ⟨E,⟨1,one_pos,by simpa using hc⟩,
    ⟨⟨s,Submodule.subset_span hs,fun e => hz (e ▸ hs)⟩,?_⟩,fun f hf hf0 => ?_⟩
  · obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (Submodule.fg_span (R := k) I.finite_toSet)
    refine ⟨n,g,fun z => ?_⟩
    change z ∈ Submodule.span k (I : Set X.F) ↔ _
    rw [← hg, Submodule.mem_span_range_iff_exists_fun k]
    simp_rw [Algebra.smul_def,eq_comm (a := z)]
  obtain ⟨H,hH,-⟩ := principalExists f hf0
  refine ⟨H+E,by simpa using hH,fun P => ?_⟩
  rw [Finsupp.add_apply,hH.2,he,← sub_eq_add_neg]
  have hmin := prime_minimum I hi hz (fun f => (ord P f:ℝ))
  exact sub_nonneg.mpr (lower_on_span (divisorial_weight hx.normal (.identity X) P)
    (fun u hu => hmin.2 ⟨u,hu,fun e => hz (e ▸ hu),rfl⟩) hf hf0)

private theorem free_span_of_graph_model {W : Variety k} (hx : Regular X)
    {I : Finset X.F} {E : Divisor X} {g : Modification W X} {D : Divisor W}
    (hs : LinearSystem E (Submodule.span k (I : Set X.F)))
    (hg : GraphModel E (Submodule.span k (I : Set X.F)) g D)
    (b : Modification Y W) (a : Modification Y X) (he : b.f ≫ g.f = a.f)
    (hy : Regular Y) (F : Divisor Y) (hF : PullsTo b D F) :
    ∃ M, FreeSpan a I M := by
  obtain ⟨hw,_,_,N,hN,hfree⟩ := hg
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx.normal hy.normal a E (hx.realCartier _)
  have hm (f : X.F) (hf : f ∈ Submodule.span k (I : Set X.F)) (h0 : f ≠ 0) :
      ∀ P : Prime Y, 0 ≤ (ord P (a.pull f) : ℝ) + (A-F) P ∧
        ((ord P (a.pull f) : ℝ) + (A-F) P ≠ 0 → b.f P.val ∈ support (N f)) := by
    obtain ⟨H,hH⟩ := hs.2.2 f hf h0
    obtain ⟨hn,hc,hpull⟩ := hN f hf H hH
    have hcar := Session1.realCartier hc.1
    obtain ⟨R,hR,_,_⟩ := pullbackExists hw hy.normal b _ hcar
    have hr := effectivePullback b hw hy.normal _ _ hcar hn hR
    intro P
    have htop : PullbackCoeff a H P (A P + ord P (a.pull f)) := by
      simpa using Bounded.coeffAdd (hA P) (Bounded.coeffPrincipal (a := a) (E := P) hH.1)
    have hbot := (pullCoeffComposite he hx.normal hw (hx.realCartier H) hpull P _).mp
      (Bounded.coeffAdd (hF P) (hR P))
    have hh := htop.unique hbot hx.normal
    rw [show (ord P (a.pull f) : ℝ) + (A-F) P = R P by rw [Finsupp.sub_apply]; linarith]
    exact ⟨hr P,fun h => pull_support_subset hw hR (support_of_coeff h)⟩
  refine ⟨A-F,fun f hf h0 P => (hm _ hf h0 P).1,fun x => ?_⟩
  obtain ⟨f,hf,hf0,hn⟩ := hfree (b.f x)
  let V : W.S.Opens := ⟨(support (N f))ᶜ,(support_closed _).isOpen_compl⟩
  refine ⟨f,hf,(map_ne_zero a.pull).mpr hf0,b.f ⁻¹ᵁ V,hn,fun P hP => ?_⟩
  rw [Nat.cast_one,one_mul]
  exact by_contra (fun h => hP ((hm _ hf hf0 P).2 h))

end

include alg ch in
-- @proof pt:average | 7883 | research
/-- Given a finite system of functions of equal order along a smooth
prime, products of sufficiently many general combinations keep that order
additive. The excess over the minimum, divided by the number of factors,
is at most the prescribed positive multiple of transverse discrepancy. -/
theorem diluteKernel (hp : p.Prime) (hx : Regular X) (J : Prime X) (hj : SmoothPrime J)
    (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (d : ℤ) (ho : ∀ f ∈ I, ord J f = d) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → X.F), 0 < m ∧
      (∀ i, g i ∈ spanOf X I ∧ g i ≠ 0 ∧ ord J (g i) = d) ∧
      ∀ v a j, Discrepancy X v a → Value v J.divisor j →
        v (∏ i, g i) / (m:ℝ) ≤ idealOrder I v + ε*(a-j) := by
  letI := X.scalars
  obtain ⟨K,hK⟩ := canonicalExists X hx.normal
  have hlc := smooth_prime_lc hK hx hj
  obtain ⟨E,hE⟩ := shifted_span hx I hi hz
  obtain ⟨W,g,D,hg,_,_⟩ := buildGraph hp hx.normal E _ hE
  have hw := hg.1
  obtain ⟨N,⟨hN,hn⟩,-⟩ := canonicalLift g hx.normal hw K hK
  obtain ⟨A,hA,hA',-⟩ := pullbackExists hx.normal hw g _ hlc.1.2.2
  have hpair : SubPair N (A-N) := ⟨hw,hN,by simpa using hA'⟩
  obtain ⟨Y,b,L,G,F,hy,hL,hl,hG,hF,hs⟩ :=
    Session3.resolvePencil hp hpair D (Bounded.qCartierReal hg.2.1)
  let a := Resolution.compose g b
  have hreg : Regular Y := fun x => (hs 0 x).1
  obtain ⟨M,hM⟩ := free_span_of_graph_model hx hE hg b a rfl hreg F hF
  have hpush : PushesTo a L K := PushesTo.compose rfl hx.normal hw hn hl
  have hpull : PullsTo a (K+J.divisor) (L+G) := PullsTo.compose rfl hx.normal hw hA
    (by simpa using hG) hlc.1.2.2
  exact dilute_free hp hx J I hi hz d ho ε he a hreg hlc hL hpush hpull
    (by simpa using hs 0) hM

include alg ch in
theorem comparisons_of_fan (hp : p.Prime) {n : ℕ}
    (ih : 3 ≤ n → Through.{u} p (n-1))
    (fan : ∀ ρ : ℚ, 0 ≤ ρ → Session3.Zero.SingleFan k p n ρ)
    (pencil : ∀ {X W : Variety k} {D : Comparison.TwoFloors X W},
      topologicalKrullDim X.S = n → InRange p X → 3 ≤ topologicalKrullDim X.S →
      RankOne D.f.f → D.ρ < 0 → ∀ C : Comparison.Crossing D, ¬ Comparison.HasFlip D →
      ∀ J : Comparison.PencilWeights C, ∃ g : Comparison.Pencil J,
        g.Properties ∧ ¬ Comparison.LocalFG g.f.f g.P g.torus) : Comparisons k p n := by
  refine ⟨?_,?_,pencil⟩
  · intro d e hd
    obtain rfl : n = d := by exact_mod_cast e
    exact ih hd
  intro Y V e hd h3 d hr pos off
  have hn : 3 ≤ n := by rw [e] at h3; exact_mod_cast h3
  exact Session3.Zero.Fan.opposite_of_fan hp hd h3 e (ih hn) d hr pos off (fan d.ρ pos)

theorem comparisons_small {δ : WithBot ℕ∞} (hdim : δ < 3) : Comparisons k p δ := by
  refine ⟨?_,?_,?_⟩
  · intro n e h
    rw [e] at hdim
    exact (hdim.not_ge (by exact_mod_cast h)).elim
  · intro Y W he _ h
    exact (hdim.not_ge (by rwa [← he])).elim
  · intro Y W D he _ h
    exact (hdim.not_ge (by rwa [← he])).elim

include alg in
theorem NegativeFloor.dim_three {a : Modification X W} {K B : Divisor X} {S : Prime X}
    (h : NegativeFloor a K S B) : 3 ≤ topologicalKrullDim X.S := by
  obtain ⟨hf,hplt,_,_,_,hs,hc,hr,_⟩ := h
  have hx := hplt.1.2.1.1
  obtain ⟨C,hv,_⟩ := Session3.Zero.negative_test a hx hf hr
  exact Session3.Zero.dim_three a hx hc.2.1 hs C hv

include alg ch in
/-- All uses of termination and floor generation in the two graph
programs are in the fixed total dimension of the given failure. -/
theorem comparison_inputs (hp : p.Prime) {δ : WithBot ℕ∞} (couple : Comparisons k p δ)
    (h3 : 3 ≤ δ) :
    GraphWallInput k p δ ∧ Reduction.Input k p δ := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,couple.reduction ?_⟩
  · intro U r e hr
    obtain ⟨n,hn⟩ := Session4.dimensionNatural (r.s 0).X
    have hδ := e.symm.trans hn
    exact no_fractional_of_through hp (couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3)) r hr hn
  · intro U r e hr
    obtain ⟨n,hn⟩ := Session4.dimensionNatural (r.s 0).X
    have hδ := e.symm.trans hn
    exact no_restart_of_through hp (couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3)) r hr hn
  · intro X e hd U j
    obtain ⟨n,hn⟩ := Session4.dimensionNatural X
    have hδ := e.symm.trans hn
    exact lengthOn_of_through hp hd hn (couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3)) j
  · intro X U e hd hf π hπ K B h α ha hfl hn
    obtain ⟨n,hx⟩ := Session4.dimensionNatural X
    have hδ := e.symm.trans hx
    exact contractFloorOfThrough hp hd hf hx (couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3))
      π hπ K B h α ha hfl hn
  · intro X W e hd a hf ha hc hr K B h hn hq S P hs hS hb hP
    obtain ⟨n,hx⟩ := Session4.dimensionNatural X
    have hδ := e.symm.trans hx
    have ih := couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3)
    exact Session3.Zero.opposite_dimension hp hd a hf ha hc hr K B h hn hq S P hs hS hb hP
      (rankOneDescentOf (lengthOn_of_through hp hd hx ih) (generationOn_of_through hp hd hx ih)
        hf a hc hr K B h hn S hs hS) (couple.atDim e).positive
  · intro X W a K B e d S hs hS
    obtain ⟨n,hx⟩ := Session4.dimensionNatural X
    have hδ := e.symm.trans hx
    have ih := couple.lower hδ (by rw [hδ] at h3; exact_mod_cast h3)
    exact rankOneDescentOf (lengthOn_of_through hp d.range hx ih)
      (generationOn_of_through hp d.range hx ih) d.fac a d.contraction d.rank K B d.dlt d.neg S hs hS


include alg ch in
theorem bare_transition_of_comparison (hp : p.Prime) (couple : Comparisons k p (topologicalKrullDim X.S)) (hd : InRange p X)
    (a : Modification X W) (hW : IsAffine W.S) (K B : Divisor X) (S : Prime X)
    (h : NegativeFloor a K S B) (D : Prime W) (hD : a.f S.val = D.val)
    (hf : ¬ FlipExists a K (S.divisor+B)) (F : Finset X.F)
    (hF : (F : Set X.F) ⊆ Complement a D) :
    ∃ Z : Chart X, Z.Failed ∧ (F : Set X.F) ⊆ Z.A ∧
      ∃ s ∈ Complement a D, s ≠ 0 ∧ s ∈ Z.A ∧ s⁻¹ ∈ Z.A ∧
        Z.C = Invert (Complement a D) s := by
  have e := Session4.dimensionOfModification a
  have c := couple.atDim e.symm
  obtain ⟨wall,red⟩ := comparison_inputs hp c (h.dim_three.trans_eq e)
  exact Reduction.transition hp red wall c.zero hd a hW K B S h D hD hf F hF

include alg ch in
theorem marked_transition_of_comparison (hp : p.Prime) (couple : Comparisons k p (topologicalKrullDim T.S))
    (hd : InRange p T) {n : ℕ} (hn : topologicalKrullDim T.S = n)
    (ih : Through.{u} p (n-1)) (large : LargerBases k n 0) (Z : Chart T)
    (_hf : Z.Failed) (χ : T.F → k) (hc : BadCharacter Z χ)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t) :
    ∃ Y : Chart T, Y.Failed ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
      (∀ f ∈ F, f ∈ Y.A ∧ f - scalar T (χ f) ∈ Y.m) ∧
      0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q := by
  have c := couple.atDim hn.symm
  obtain ⟨wall,red⟩ := comparison_inputs hp c (Z.data.dim_three.trans_eq ((chart_dim hp hd Z).trans hn))
  have hr : PointRules T := ⟨chart_dim hp hd,fixedDiscrepancy hp,chart_ideal,chart_residue,
    fun Y {_} h hm => chart_unit Y h hm⟩
  exact marked_of_programs hp hd hr hn red wall c.zero large
    (fun _ _ => Cuts.terminates_of_through (n := n) hp ih) Z χ hc F hF B I hi hz hm t ht h

include alg ch in
private theorem inputs_of_steps (hp : p.Prime)
    (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    {n : ℕ} (hn : topologicalKrullDim T.S = n)
    (len : ∀ Y : Chart T, LengthOn Y.Y)
    (nc : ∀ Z : Chart T, Z.Failed → ¬FiniteType T Z.C)
    (step : ∀ (Z : Chart T)
    (hf : Z.Failed) (χ : T.F → k) (hc : BadCharacter Z χ)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
    (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t),
    ∃ Y : Chart T, Y.Failed ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
      (∀ f ∈ F, f ∈ Y.A ∧ f - scalar T (χ f) ∈ Y.m) ∧
      0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q) :
    MarkedTree.Inputs T n := by
  exact ⟨⟨nc,restoreDVR,chart_residue,chart_unit⟩,
    computesThreshold hp,thresholdMonotone hp,point_generators,below_threshold hp,
    step,fun Z Y h B I hi => budget_from_length hp hd n len hn Z Y h.1 B I (fun _ hf => (hi hf).1),
    system_from_near hp nearby hd,roundOrder hp hd,
    fun {_ _} hI hi {_} hw hv => order_generated hI hi hw hv,
    fun Y => (fixedDiscrepancy hp Y).2.1,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h⟩

include alg ch in
private theorem marked_facts (hp : p.Prime) (hd : InRange p T) : MarkedTree.Facts T := by
  exact ⟨fun {_ _ _ _} h₁ h₂ h₃ h₄ => plt_subtract h₁ h₂ h₃ h₄,
    fixedDiscrepancy hp,fun W => W.compact_Q hp,towerLimit hp hd,
    strictSupport hp hd,fun {_ _} ha {_} h hu => transport_center ha h hu,prime_minimum,
    persistenceBound,fun {_ _} B I hi hz ho {_} he => rational_floor B I hi hz ho he⟩

include alg ch in
theorem residual_facts (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T) :
    WideTower.ResidualFacts T := by
  exact ⟨fun Y => (fixedDiscrepancy hp Y).2.1,fun Y => (restoreDVR Y).2,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h,
    fun {Z} R => clusterRowsAt hp hd Z R,
    fun {_ Y} B hpos I hi hz ha c hc h he v hr {_} hq hv hh =>
      equality_discrete hp nearby hd B hpos I hi hz ha c hc h he v hr hq (centered_floor Y hv) hh,
    fun {_ _} hK hx {_} hj => smooth_prime_lc hK hx hj,
    fun {_} hx J hj => diluteKernel hp hx J hj,perturbationBound⟩

include alg ch in
/-- Restrict the supremum to marked points throughout the recursion.
Only the initial chart needs to be repointed separately. The remaining
inputs are the floor comparison, gap and denominator estimates from
the induction in one smaller dimension. -/
theorem point_of_floor_estimates (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    (hk : LargeConstants k) {l : ℕ}
    (hn : topologicalKrullDim T.S = ↑(l+1))
    (I : MarkedTree.Inputs T (l+1))
    (G : MarkedTree.Gap T) (hg : Marking.HasGap (WideTower.SystemSet.{u} p l))
    (hden : WideTower.DenominatorInput.{u} p l)
    (hs : WideTower.StrictInput T p l) (Z : Chart T) :
    FlipExists Z.a Z.K Z.S.divisor := by
  by_contra hf
  change Z.Failed at hf
  obtain ⟨w,h,hw,hZ⟩ := MarkedTree.repoint hk I.toCentres hf
  obtain ⟨Y,M,a,J,Θ,H,_,hx,hj,hres,hiso⟩ :=
    marked_residual hp hk (MarkedTree.atPoint Z w h hw) hZ I (marked_facts hp hd) G
      (residual_facts hp nearby hd) hg hden hs
  exact excludeResidualSequence hp hx Y.data.2.2.2.2.2.2.1.2.1 Y.affine a Y.D J hj Θ H hres hiso


include alg ch in
theorem lower_of_systems (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S))
    (hd : InRange p T) {l : ℕ} (hn : topologicalKrullDim T.S = ↑(l+1))
    (ih : Through.{u} p l) (sys : LowerSystems k p l) {Y : Chart T} (B : Marks Y) :
    MarkedTree.Lower p (l+1) B := by
  obtain ⟨acc,bound,avg,_⟩ := sys
  refine ⟨chart_dim hp hd,fun _ hx D P => snc_at_prime hp hx P D,
    fun d h => acc d (by omega) B.count,
    fun d h => bound d (by omega) B.count,?_,
    fun {_} A => SystemGap.comparison_of_through (n := l+1) hp ih A,?_⟩
  · intro X hd' L Θ h M
    have hd'' : topologicalKrullDim X.S = l := by
      obtain ⟨d,he⟩ := Session4.dimensionNatural X
      rw [hn,he] at hd'
      have he' : l+1 = d+1 := by exact_mod_cast hd'
      rw [he,show d = l by omega]
    exact avg X hd'' L Θ h _ M
  · intro W hr D hD hrD hz N L Θ h
    exact (inversion_from_near hp (nearby.atDim (chart_dim hp hd W)) hr W.data.1 W.S W.K D (by simpa using W.data.2.1)
      hD hrD hz N L Θ h).1

include alg ch in
theorem point_of_inputs (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S)) (hd : InRange p T)
    (hk : LargeConstants k) {l : ℕ} (hl : 0 < l)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (ih : Through.{u} p l)
    (I : MarkedTree.Inputs T (l+1))
    (acc : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : ℕ → Fin r → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, Bounded.SystemThreshold.{u} p d (v j) (s j)) → ¬ StrictMono s)
    (bound : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : Fin r → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, Bounded.SystemThreshold.{u} p d v s →
      s ≤ d ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    (avg : ∀ (X : Variety k), topologicalKrullDim X.S = l →
      ∀ L Θ : Divisor X, Bounded.RationalPair L Θ →
      ∀ r (M : Fin r → Bounded.Mark X), SystemGap.AdmitsAverages L Θ M)
    (den : 0 < l → max 5 l < p → WideTower.DenominatorInput.{u} p l)
    (Z : Chart T) : FlipExists Z.a Z.K Z.S.divisor := by
  have hsmall : l+1 < p := by have h := hd.2; rw [hn] at h; exact_mod_cast h
  obtain ⟨G,hg,hs⟩ := MarkedTree.lower_inputs hp hd hn I Z
    (fun {_} B => lower_of_systems hp nearby hd hn ih ⟨acc,bound,avg,den⟩ B)
  exact point_of_floor_estimates hp nearby hd hk hn I G hg
    (den hl (max_lt hd.1 (by omega))) hs Z

include alg ch in
theorem point_of_comparison (hp : p.Prime) (hd : InRange p T)
    (hk : LargeConstants k) {l : ℕ} (hl : 0 < l)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (ih : Through.{u} p l)
    (couple : Comparisons k p (topologicalKrullDim T.S)) (large : LargerBases k (l+1) 0)
    (acc : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : ℕ → Fin r → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, Bounded.SystemThreshold.{u} p d (v j) (s j)) → ¬ StrictMono s)
    (bound : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : Fin r → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, Bounded.SystemThreshold.{u} p d v s →
      s ≤ d ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    (avg : ∀ (X : Variety k), topologicalKrullDim X.S = l →
      ∀ L Θ : Divisor X, Bounded.RationalPair L Θ →
      ∀ r (M : Fin r → Bounded.Mark X), SystemGap.AdmitsAverages L Θ M)
    (den : 0 < l → max 5 l < p → WideTower.DenominatorInput.{u} p l)
    (Z : Chart T) : FlipExists Z.a Z.K Z.S.divisor := by
  have nearby : LcNearInput k p (topologicalKrullDim T.S) :=
    lc_of_comparison hp couple (Z.data.dim_three.trans_eq (chart_dim hp hd Z))
  have I := inputs_of_steps hp nearby hd hn
    (fun Y {_} j => lengthOn_of_through hp ⟨hd.1,(chart_dim hp hd Y).trans_lt hd.2⟩
      ((chart_dim hp hd Y).trans hn) ih j)
    (complement_of_transition hp hd (fun {_ _} e h a =>
      bare_transition_of_comparison hp (couple.atDim e) h a))
    (marked_transition_of_comparison hp couple hd hn ih large)
  exact point_of_inputs hp nearby hd hk hl hn ih I acc bound avg den Z

include alg ch in
/-- At a fixed total dimension the chart step for a failure is taken on
an affine neighbourhood of that failure. This keeps every input of the
induction in exactly the same dimension as for the original source. -/
theorem prime_floor_of_comparison
    (hp : p.Prime) (hd : InRange p X)
    (hk : LargeConstants k) {l : ℕ} (hl : 0 < l)
    (hn : topologicalKrullDim X.S = ↑(l+1)) (ih : Through.{u} p l)
    (couple : Comparisons k p (topologicalKrullDim X.S)) (large : LargerBases k (l+1) 0)
    (acc : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : ℕ → Fin r → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, Bounded.SystemThreshold.{u} p d (v j) (s j)) → ¬ StrictMono s)
    (bound : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : Fin r → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, Bounded.SystemThreshold.{u} p d v s →
      s ≤ d ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    (avg : ∀ (X : Variety k), topologicalKrullDim X.S = l →
      ∀ L Θ : Divisor X, Bounded.RationalPair L Θ →
      ∀ r (M : Fin r → Bounded.Mark X), SystemGap.AdmitsAverages L Θ M)
    (den : 0 < l → max 5 l < p → WideTower.DenominatorInput.{u} p l)
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have he : GenericFailures a K (S.divisor+B) f = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨_,hx⟩
    obtain ⟨V,hv,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    let t : V.toScheme := ⟨x,hxV⟩
    obtain ⟨hpre,c,L,G,P,hc,hfail⟩ := Session3.Open.restrict_failure a K S B h V t hx
    let X' := Session3.Open.openPart X _ hpre
    have hi : topologicalKrullDim X'.S = topologicalKrullDim X.S :=
      Session3.ExtraBase.dimension X _ hpre
    have hd' : InRange p X' := ⟨hd.1,hi.trans_lt hd.2⟩
    have hbad : ¬ FlipExists c L (P.divisor+G) :=
      fun ok => hfail ⊤ trivial (flip_on_top c hc.1 L (P.divisor+G) ok)
    let D : Prime (Session3.Open.openPart W V ⟨x,hxV⟩) :=
      ⟨c.f P.val,hc.2.2.2.2.2.1 P⟩
    obtain ⟨Z,hz,_⟩ := bare_transition_of_comparison hp (couple.atDim hi) hd' c hv L G P hc D rfl hbad ∅
      (by simp)
    exact hz (point_of_comparison hp hd' hk hl (hi.trans hn) ih (couple.atDim hi) large acc bound avg den Z)
  have hflip := glueOverOpen a S K B h f hf hdom he
  exact ⟨hflip,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f hflip⟩

include alg in
theorem larger_bases_of_low {n b : ℕ} (h : n ≤ b+3) : LargerBases k n b := by
  intro X W U a S K B hn hdim _ hneg f hf hdom
  obtain ⟨d,hd⟩ := Session4.dimensionNatural U
  rw [hd] at hdim
  have hbd : b < d := by exact_mod_cast hdim
  refine (small_prime_floor_flip a S K B hneg f hf hdom ?_).1
  rw [hn,hd]
  exact_mod_cast (show n ≤ d+2 by omega)

include alg in
/-- Descending induction on the dimension of the base. The generic
reduction and the exclusion of generic charts are needed only when
the relative dimension is at least three. -/
theorem larger_bases_induction (_hp : p.Prime) {n : ℕ} (hr : max 5 n < p)
    (reduce : ∀ {X W U : Variety k} {b : ℕ}, InRange p X → ∀ (a : Modification X W)
      (S : Prime X) (K B : Divisor X), NegativeFloor a K S B → ∀ (f : W.S ⟶ U.S),
      f ≫ U.toSpec = W.toSpec → Regular U → topologicalKrullDim X.S = n →
      topologicalKrullDim U.S = b → LargerBases k n b →
      (GenericFailures a K (S.divisor+B) f).Nonempty →
      ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b)
    (exclude : ∀ b : ℕ, 0 < b → b+3 ≤ n → LargerBases k n b → ∀ Z : GenericChart k,
      InRange p Z.X → topologicalKrullDim Z.X.S = n →
      topologicalKrullDim Z.U.S = b → False) : LargerBases k n 0 := by
  have range (Y : Variety k) (hy : topologicalKrullDim Y.S = n) : InRange p Y := by
    refine ⟨(max_lt_iff.mp hr).1,?_⟩
    rw [hy]
    exact_mod_cast (max_lt_iff.mp hr).2
  suffices step : ∀ r b : ℕ, n ≤ b+r → LargerBases k n b from step n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro b hb
    exact larger_bases_of_low (by omega)
  | succ r ih =>
    intro b hb X W U a S K B hn hdim hu hneg f hf hdom
    obtain ⟨d,hd⟩ := Session4.dimensionNatural U
    rw [hd] at hdim
    have hbd : b < d := by exact_mod_cast hdim
    by_cases small : n ≤ d+2
    · refine (small_prime_floor_flip a S K B hneg f hf hdom ?_).1
      rw [hn,hd]
      exact_mod_cast small
    have hi := ih d (by omega)
    apply glueOverOpen a S K B hneg f hf hdom
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    obtain ⟨Z,hX,hU⟩ := reduce (range X hn) a S K B hneg f hf hu hn hd hi ⟨w,hw⟩
    exact exclude d (by omega) (by omega) hi Z (range Z.X hX) hX hU

include alg ch in
theorem floors_of_exclusion (hp : p.Prime) (hd : InRange p X) {n : ℕ}
    (hn : topologicalKrullDim X.S = n)
    (reduce : ∀ {X W U : Variety k} {b : ℕ}, InRange p X → ∀ (a : Modification X W)
      (S : Prime X) (K B : Divisor X), NegativeFloor a K S B → ∀ (f : W.S ⟶ U.S),
      f ≫ U.toSpec = W.toSpec → Regular U → topologicalKrullDim X.S = n →
      topologicalKrullDim U.S = b → LargerBases k n b →
      (GenericFailures a K (S.divisor+B) f).Nonempty →
      ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b)
    (exclude : ∀ b : ℕ, b+3 ≤ n → LargerBases k n b → ∀ Z : GenericChart k,
      InRange p Z.X → topologicalKrullDim Z.X.S = n →
      topologicalKrullDim Z.U.S = b → False)
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hreg : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  obtain ⟨d,hdim⟩ := Session4.dimensionNatural U
  by_cases small : n ≤ d+2
  · refine small_prime_floor_flip a S K B h f hf hdom ?_
    rw [hn,hdim]
    exact_mod_cast small
  have hr : max 5 n < p := max_lt hd.1 (by
    have hx := hd.2
    rw [hn] at hx
    exact_mod_cast hx)
  have larger := larger_bases_induction hp hr reduce (fun b _ => exclude b)
  have hi : LargerBases k n d := by
    intro Y T V b P L G hy he
    exact larger Y T V b P L G hy (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le d)) he)
  have he : GenericFailures a K (S.divisor+B) f = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    obtain ⟨Z,hX,hU⟩ := reduce hd a S K B h f hf hreg hn hdim hi ⟨w,hw⟩
    have hz : InRange p Z.X := ⟨hd.1,(hX.trans hn.symm).trans_lt hd.2⟩
    exact exclude d (by omega) hi Z hz hX hU
  have ok := glueOverOpen a S K B h f hf hdom he
  exact ⟨ok,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f ok⟩

include alg ch in
theorem chart_flip_of_comparison
    (hp : p.Prime) (hd : InRange p T)
    (hk : LargeConstants k) {n : ℕ} (hn : topologicalKrullDim T.S = n)
    (ih : 3 ≤ n → Through.{u} p (n-1)) (couple : Comparisons k p n)
    (large : LargerBases k n 0) (sys : 3 ≤ n → LowerSystems k p (n-1))
    (Z : Chart T) : FlipExists Z.a Z.K Z.S.divisor := by
  have hdim : 3 ≤ n := by
    have h := Z.data.dim_three
    rw [chart_dim hp hd Z,hn] at h
    exact_mod_cast h
  cases n with
  | zero => omega
  | succ l =>
    have H : LowerSystems k p l := sys hdim
    exact point_of_comparison hp hd hk (l := l) (by omega) hn (ih hdim)
      (couple.atDim hn) large H.acc H.bound H.avg H.den Z

include alg ch in
theorem affine_floor_of_comparison
    (hp : p.Prime) {δ : WithBot ℕ∞} (couple : Comparisons k p δ)
    (charts : ∀ {Y : Variety k}, topologicalKrullDim Y.S = δ → InRange p Y → ∀ Z : Chart Y, FlipExists Z.a Z.K Z.S.divisor)
    {Y V : Variety k} (e : topologicalKrullDim Y.S = δ) (hd : InRange p Y) (b : Modification Y V) (hv : IsAffine V.S)
    (L G : Divisor Y) (P : Prime Y) (h : NegativeFloor b L P G) :
    FlipExists b L (P.divisor+G) := by
  by_contra hf
  let D : Prime V := ⟨b.f P.val,h.2.2.2.2.2.1 P⟩
  obtain ⟨Z,hz,_⟩ := bare_transition_of_comparison hp (couple.atDim e) hd b hv L G P h D rfl hf ∅ (by simp)
  exact hz (charts e hd Z)

/-! ### Spreading, constant extensions and the prime-floor flip (§17) -/

omit alg in
private theorem algebraic_maximal {R : Type u} [CommRing R] (ι : k →+* R) {I : Ideal R}
    [I.IsPrime] (h : ∀ f : R, ∃ P : Polynomial k, P ≠ 0 ∧ P.eval₂ ι f ∈ I) :
    I.IsMaximal := by
  let : Algebra k (R ⧸ I) := ((Ideal.Quotient.mk I).comp ι).toAlgebra
  have : Algebra.IsIntegral k (R ⧸ I) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨P, hp, hP⟩ := h f
    apply IsAlgebraic.isIntegral
    refine ⟨P, hp, ?_⟩
    rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, ← Polynomial.hom_eval₂]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP
  exact Ideal.Quotient.maximal_of_isField I
    (isField_of_isIntegral_of_isField' (S := R ⧸ I) (Field.toIsField k))

-- @proof spread:1 | 7998 | hard
/-- A closed subset of the generic scheme whose integral components
have only algebraic functions on every affine open is a finite set
of closed points. This is the dimension test in the second induction. -/
theorem zeroDimensionalFailure (Z : Set X.S) (hz : IsClosed Z)
    (h : ∀ x ∈ Z, ∀ V : X.S.affineOpens, ∀ hx : x ∈ V.1, ∀ f : Γ(X.S, V.1),
      ∃ P : Polynomial k, P ≠ 0 ∧
        P.eval₂ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
          X.S.presheaf.germ ⊤ x trivial).hom
          (X.S.presheaf.germ V.1 x hx f) ∈ IsLocalRing.maximalIdeal _) :
    Z.Finite ∧ ∀ x ∈ Z, IsClosed ({x} : Set X.S) := by
  have closed : ∀ x ∈ Z, IsClosed ({x} : Set X.S) := by
    intro x hx
    apply isClosed_of_closure_subset
    intro y hy
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    obtain ⟨V, hv, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : X.S.Opens) from trivial)
    have hxV := hxy.mem_open V.isOpen hyV
    let ι := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
      X.S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
    have hm : (hv.primeIdealOf ⟨x,hxV⟩).asIdeal.IsMaximal := by
      apply algebraic_maximal ι.hom
      intro f
      obtain ⟨P, hp, hP⟩ := h x hx ⟨V,hv⟩ hxV f
      refine ⟨P, hp, ?_⟩
      rw [hv.primeIdealOf_eq_map_closedPoint]
      change (X.S.presheaf.germ V x hxV).hom (P.eval₂ ι.hom f) ∈ IsLocalRing.maximalIdeal _
      rw [Polynomial.hom_eval₂, ← CommRingCat.hom_comp]
      unfold ι
      rw [Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]
      exact hP
    have he : hv.primeIdealOf ⟨x,hxV⟩ = hv.primeIdealOf ⟨y,hyV⟩ := by
      apply PrimeSpectrum.ext
      apply hm.eq_of_le (hv.primeIdealOf ⟨y,hyV⟩).isPrime.ne_top
      intro f hf
      by_contra hf'
      have hyf := (hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨y,hyV⟩ f).mpr hf'
      exact (hv.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hxV⟩ f).mp
        (hxy.mem_open (X.S.basicOpen f).isOpen hyf) hf
    exact (hv.fromSpec_primeIdealOf ⟨y,hyV⟩).symm.trans
      ((congrArg hv.fromSpec he.symm).trans (hv.fromSpec_primeIdealOf ⟨x,hxV⟩))
  refine ⟨?_, closed⟩
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨S, hs, hc, hi, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
  rw [he]
  apply hs.sUnion
  intro D hD
  have hη := (hi D hD).isGenericPoint_genericPoint (hc D hD)
  have hη' := closed _ (he.symm ▸ Set.mem_sUnion_of_mem hη.mem hD)
  rw [← hη.def, hη'.closure_eq]
  exact Set.finite_singleton _

omit alg in
private theorem open_restrict (hx : IsNormal X.S)
    (i : Y.S ⟶ X.S) (hi : IsOpenImmersion i) (A : Divisor X) (hA : Cartier A) :
    ∃ G : Divisor Y, RestrictsCartier i A G ∧
      ∀ (Q : Prime Y) (m : X.F) (n : Y.F), LocalEquation A (i Q.val) m →
        RestrictsFunction i m n → n ≠ 0 → G Q = ord Q n := by
  obtain ⟨L, _, hL, t, s, ht, hs, hl⟩ := Session1.restrictCartier_exists hx i hA
  have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
  let η := genericPoint Y.S
  have hgen : i η = genericPoint X.S := genericPoint_eq_of_isOpenImmersion i
  have hpre : ∃ a : X.S.presheaf.stalk (i η),
      algebraMap (X.S.presheaf.stalk (i η)) X.S.functionField a = t := by
    rw [hgen]
    refine ⟨t, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, ha⟩ := hpre
  let u : Y.F := i.stalkMap η a
  have hu : RestrictsFunction i t u := ⟨a, ha, rfl⟩
  have hu0 : u ≠ 0 := by
    intro h
    have ha0 := (asIso (i.stalkMap η)).commRingCatIsoToRingEquiv.injective
      (show i.stalkMap η a = i.stalkMap η 0 from h.trans (map_zero (i.stalkMap η).hom).symm)
    exact ht0 (ha.symm.trans (by rw [ha0, map_zero]))
  obtain ⟨D, hd, -⟩ := principalExists (X := Y) _ (div_ne_zero hu0 hs)
  have hD : Cartier D := fun _ => ⟨⊤, _, trivial, hd.1, fun P _ => hd.2 P⟩
  have hcoef (Q : Prime Y) : ∃ (x : X.F) (b : Y.F), LocalEquation A (i Q.val) x ∧
      RestrictsFunction i (x/t) b ∧ b ≠ 0 ∧ (L+D) Q = ord Q (u*b) := by
    obtain ⟨x,b,hx',hb,hb0,he⟩ := hl Q
    refine ⟨x,b,hx',hb,hb0,?_⟩
    have hprod : s*b * (u/s) = u*b := by field_simp
    rw [Finsupp.add_apply, he, hd.2, ← Int.cast_add, ord, ord,
      ← Scheme.ord_mul (mul_ne_zero hs hb0) hd.1, hprod]
    rfl
  refine ⟨L+D, ⟨hA, Session1.cartier_add hL hD, t, u, ht, hu0, hcoef⟩, ?_⟩
  intro Q m n he hn hn0
  obtain ⟨x,b,hx',hb,hb0,hb'⟩ := hcoef Q
  obtain ⟨V,hV,hVM⟩ := he
  have hη : i η ∈ V := (genericPoint_specializes Q.val).mem_open (i ⁻¹ᵁ V).isOpen hV
  obtain ⟨r, hr, hr0⟩ := Session1.restrict_ratio hx (f := i) ⟨V,hη,hVM⟩ ht
  have hm := Session1.restrict_mul hr hu
  rw [div_mul_cancel₀ _ ht0, mul_comm r u] at hm
  have hnr := Session1.restrict_unique hn hm
  have hbr := Session1.order_agreement hx Q hx' ⟨V,hV,hVM⟩ hVM.1 hb hr hr0
  rw [hb', hnr, ord, ord, Scheme.ord_mul hu0 hb0, Scheme.ord_mul hu0 hr0]
  exact congrArg Int.cast (congrArg (fun z : ℤ => ord Q u + z) hbr)

omit alg in
private theorem open_restricts (hx : IsNormal X.S)
    (i : Y.S ⟶ X.S) (hi : IsOpenImmersion i) {D : Divisor X} {H : Divisor Y}
    (h : ProperRestriction i D H) : Restricts i D H := by
  obtain ⟨n,c,A,hA,hD,he⟩ := h
  choose G hG hcoef using fun j => open_restrict hx i hi _ (hA j)
  refine ⟨n,c,A,G,hG,hD,?_⟩
  ext Q
  obtain ⟨a,b,ha,hq⟩ := he Q
  rw [hq, Finset.sum_apply']
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finsupp.smul_apply, smul_eq_mul, hcoef j Q (a j) (b j) (ha j).1 (ha j).2.1 (ha j).2.2]


omit alg in
private def push_open (i : Y.S ⟶ X.S) (hi : IsOpenImmersion i)
    (hk : i ≫ X.toSpec = Y.toSpec) (C : Curve Y) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ i
  overK := by rw [Category.assoc, hk, C.overK]
  nonconstant := by
    obtain ⟨x,y,h⟩ := C.nonconstant
    exact ⟨x,y,fun he => h (i.isOpenEmbedding.injective he)⟩

include alg in
private theorem open_degree (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (i : Y.S ⟶ X.S) (hi : IsOpenImmersion i)
    (hk : i ≫ X.toSpec = Y.toSpec) (C : Curve Y) {D : Divisor X} {H : Divisor Y}
    (h : Restricts i D H) : degree C H = degree (push_open i hi hk C) D := by
  obtain ⟨n,c,A,B,hA,rfl,rfl⟩ := h
  choose G hG using fun j =>
    Session1.restrictCartier_exists hx (C.f ≫ i) (hA j).1
  have h1 : Restricts C.f (∑ j, c j • B j) (∑ j, c j • G j) :=
    ⟨n,c,B,G,fun j => Session1.restrictCartierThrough hx (hA j) (hG j), rfl,rfl⟩
  have h2 : Restricts (push_open i hi hk C).f (∑ j, c j • A j) (∑ j, c j • G j) :=
    ⟨n,c,A,G,hG,rfl,rfl⟩
  have hA' : RCartier (∑ j, c j • A j) := ⟨n,c,A,fun j => (hA j).1,rfl⟩
  have hB' : RCartier (∑ j, c j • B j) := ⟨n,c,B,fun j => (hA j).2.1,rfl⟩
  exact ((degreeRestriction _ _ hB' hy).2 _ h1).trans
    ((degreeRestriction _ _ hA' hx).2 _ h2).symm

include alg in
-- @proof spread:2 | 8049 | hard
/-- Over an open of the base a nontrivial restriction of a rank-one
projective contraction from a rationally factorial variety stays rank one. -/
theorem rankOneRestriction (π : X.S ⟶ W.S) (hp : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (hr : RankOne π)
    (U' : Variety k) (i : Y.S ⟶ X.S) (j : U'.S ⟶ W.S) (ρ : Y.S ⟶ U'.S)
    (hi : IsOpenImmersion i) (hj : IsOpenImmersion j)
    (hk : i ≫ X.toSpec = Y.toSpec) (hj' : j ≫ W.toSpec = U'.toSpec)
    (hcomm : i ≫ π = ρ ≫ j) (him : Set.range i = π ⁻¹' Set.range j)
    (hc : ∃ C : Curve Y, C.Vertical ρ) : RankOne ρ := by
  have hy : IsNormal Y.S := by
    refine ⟨fun y => inferInstance, fun y => ?_⟩
    have := hx.stalk_normal (i y)
    exact .of_equiv (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv
  have rc := realCartierOfFactorial hf
  have push (C : Curve Y) (hv : C.Vertical ρ) : (push_open i hi hk C).Vertical π := by
    intro x y
    change (i ≫ π) (C.f x) = (i ≫ π) (C.f y)
    rw [hcomm, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg j (hv x y)
  obtain ⟨H, hH, _, hspan⟩ := hr
  have hres : ∃ G, RCartier G ∧ Restricts i H G := by
    obtain ⟨n,c,A,hA,rfl⟩ := hH
    choose B hB using fun j => Session1.restrictCartier_exists hx i (hA j)
    exact ⟨_, ⟨n,c,B,fun j => (hB j).2.1,rfl⟩, n,c,A,B,hB,rfl,rfl⟩
  obtain ⟨G,hG,hR⟩ := hres
  have coord (D : Divisor X) : ∃ t : ℝ, ∀ C : Curve Y, C.Vertical ρ →
      degree (push_open i hi hk C) D = t * degree C G := by
    obtain ⟨t, ht⟩ := hspan D (rc _)
    refine ⟨t, fun C hv => ?_⟩
    rw [Session1.degree_eq hx (rc _) (rc _) ht (push C hv), Session1.degree_smul hx _ (rc _),
      open_degree hx hy i hi hk C hR]
  refine ⟨G, hG, ?_, ?_⟩
  · intro hzero
    obtain ⟨C,hC⟩ := hc
    have h0 : degree C G = 0 := by simpa using hzero.2 C hC
    obtain ⟨_, _, _, F, hF, -⟩ := ample_exists π hp hx hf
    obtain ⟨t,ht⟩ := coord (F 0)
    have hpos := Session1.ample_degree hx (hF 0).2 (push C hC)
    rw [ht C hC, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · intro D hD
    have hdeg : ∃ t : ℝ, ∀ C : Curve Y, C.Vertical ρ → degree C D = t * degree C G := by
      obtain ⟨n,c,A,hA,rfl⟩ := hD
      choose B hB hres using fun l => extendClass hx hf i hi hk (A l)
        ⟨1,one_pos,by simpa using hA l⟩
      choose t ht using fun l => coord (B l)
      refine ⟨∑ l, c l * t l, fun C hv => ?_⟩
      rw [Session1.degree_sum hy C _ _ (fun l => Session1.realSmul (Session1.realCartier (hA l)) _),
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Session1.degree_smul hy _ (Session1.realCartier (hA l)),
          open_degree hx hy i hi hk C (open_restricts hx i hi (hres l)), ht l C hv, mul_assoc]
    obtain ⟨t,ht⟩ := hdeg
    refine ⟨t, Session1.realSub hD (Session1.realSmul hG t), fun C hv => ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, linearDegree hy C D G (-t) hD hG, ht C hv, neg_mul, add_neg_cancel]

include alg in
private theorem degree_misses_prime (hx : IsNormal X.S) (hX : QFactorial X)
    (P : Prime X) (C : Curve X) (h : ∀ x, C.f x ∉ P.locus) : degree C P.divisor = 0 := by
  have hi (Q : Prime X) : ∃ n : ℤ, P.divisor Q = (n:ℝ) := by
    by_cases e : P = Q
    · exact ⟨1,by simp [Prime.divisor,e]⟩
    · exact ⟨0,by simp [Prime.divisor,e]⟩
  obtain ⟨m,hm,hc⟩ := hX _ hi
  let U : X.S.Opens := ⟨P.locusᶜ,isClosed_closure.isOpen_compl⟩
  have eq (x) : LocalEquation (m • P.divisor) (C.f x) 1 := by
    refine ⟨U,h x,one_ne_zero,fun Q hQ => ?_⟩
    have hne : P ≠ Q := by rintro rfl; exact hQ (subset_closure (Set.mem_singleton _))
    simp [Prime.divisor,hne,ord]
  have hr : RestrictsCartier C.f (m • P.divisor) 0 := by
    refine ⟨hc,(Session1.restrict_zero C.f).2.1,1,1,eq _,one_ne_zero,fun Q =>
      ⟨1,1,eq _,⟨1,?_,?_⟩,one_ne_zero,?_⟩⟩
    · simp
    · exact map_one (C.f.stalkMap _).hom
    · simp [ord]
  have he := Session1.degree_cartier hx C hr
  rw [map_zero,← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hx C (realCartierOfFactorial hX _)] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hm.ne')

include alg in
-- @proof spread:vertical | 8208 | research
/-- After one base shrinking all vertical primes have degree zero over
the fixed intermediate base. This single open works for primes arising
in every later shrinking. -/
theorem verticalPrimes (π : X.S ⟶ W.S) (hπ : ProjectiveOver π)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hx : IsNormal X.S) (hX : QFactorial X)
    (hd : DenseRange (π ≫ f)) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧
      ∀ P : Prime X, (π ≫ f) P.val ≠ genericPoint U.S →
        ∀ C : Curve X, C.Vertical π → Set.range C.f ⊆ (π ≫ f) ⁻¹' (V : Set U.S) →
          degree C P.divisor = 0 := by
  obtain ⟨b⟩ := numericalLattice π hπ hx
  let v := fun P : Prime X => b.coord P.divisor
  let S := {P : Prime X | (π ≫ f) P.val ≠ genericPoint U.S}
  obtain ⟨F,hF,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (v '' S)).mp
    (IsNoetherian.noetherian _)
  choose G hG he using fun z : F => hF z.property
  obtain ⟨V,hV,hav⟩ := removeVertical (π ≫ f) (Finset.univ.image G) (by
    intro P hP
    obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hP
    exact hG z)
  refine ⟨V,hV,fun P hP C hC hCV => ?_⟩
  have rc := realCartierOfFactorial hX
  have eval (Q : Prime X) : degree C Q.divisor = ∑ i, v Q i * C.cls (b.basis i) := by
    have ht := Session1.cone_coordinates π hπ hx b (rc Q.divisor) (Session1.curve_mem hC)
    simpa only [Curve.cls,ite_eq_left (rc _),v] using ht
  rw [eval]
  have hm : v P ∈ Submodule.span ℝ (F : Set (Fin b.rank → ℝ)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨P,hP,rfl⟩
  generalize heq : v P = z at hm ⊢
  clear heq
  induction hm using Submodule.span_induction with
  | mem z hz =>
    let z' : F := ⟨z,hz⟩
    have hz' : v (G z') = z := he z'
    rw [← hz',← eval]
    apply degree_misses_prime hx hX
    intro x h
    exact Set.disjoint_left.mp (hav _ (Finset.mem_image.mpr ⟨z',Finset.mem_univ _,rfl⟩)) h
      (hCV (Set.mem_range_self x))
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hx,hy,zero_add]
  | smul t x _ hx =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hx,mul_zero]

-- @proof spread:finiteTail | 8274 | standard
/-- In a tail represented by finitely many marked models, discrepancies
cannot be nondecreasing with a strict improvement on every retained step.
Only horizontal divisorial places need be used as tests. -/
theorem finiteTail {M P : Type u} (model : ℕ → M) (A : M → P → ℝ)
    (hf : (Set.range model).Finite)
    (hmono : ∀ i p, A (model i) p ≤ A (model (i+1)) p)
    (hstrict : ∀ i, ∃ p, A (model i) p < A (model (i+1)) p) : False := by
  have hi : Function.Injective model := by
    have hne : ∀ i j, i < j → model i ≠ model j := by
      intro i j hij e
      obtain ⟨p, hp⟩ := hstrict i
      have hm : Monotone (fun i => A (model i) p) := monotone_nat_of_le_succ fun l => hmono l p
      exact (hp.trans_le (hm hij)).ne (congrArg (fun x => A x p) e)
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => hne j i h e.symm)
      (le_of_not_gt fun h => hne i j h e)
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)) ((Set.finite_range_iff hi).mp hf)

-- @proof spread:badPrime | 8403 | hard
/-- A subalgebra that is not finitely generated has a prime at which
no principal neighbourhood is of finite type. -/
theorem badPrime (C : Subring T.F) (h : Set.range (scalar T) ⊆ (C : Set T.F))
    (hf : ¬FiniteType T C) :
    ∃ P : Ideal C, P.IsPrime ∧ ∀ s : C, s ∉ P → ¬FiniteType T (Invert C s.val) := by
  let S : Set C := {s | s ≠ 0 ∧ FiniteType T (Invert C s.val)}
  have hproper : Ideal.span S ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.span, Finsupp.mem_span_iff_linearCombination] at htop
    obtain ⟨b, he⟩ := htop
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
    let e := Fintype.equivFin b.support
    apply hf
    refine finiteOpenCover C h (fun i => (e.symm i).val.val) (fun i => b (e.symm i).val)
      ?_ (fun i => (e.symm i).val.property.1) (fun i => (e.symm i).val.property.2)
    rw [← he, ← Finset.sum_attach b.support]
    exact Fintype.sum_equiv e.symm (fun i => b (e.symm i).val * (e.symm i).val.val)
      (fun i => b i.val * i.val.val) fun i => rfl
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
  refine ⟨P, hP.isPrime, fun s hs hgen => hs (hle (Ideal.subset_span ?_))⟩
  exact ⟨fun he => hs (he.symm ▸ P.zero_mem), hgen⟩

include alg in
-- @proof spread:4 | 8287 | research
/-- Over countable algebraically closed constants of infinite transcendence
degree the non-finite-type complement has a residue character with no
finite-type principal neighbourhood. Its centre lies on the floor image. -/
theorem badCharacter [Countable k] (hk : LargeConstants k) (Z : Chart T)
    (hf : ¬ FiniteType T Z.C) :
    ∃ (χ : T.F → k) (w : Z.W.S), Character T Z.C χ ∧
      (∀ s ∈ Z.C, χ s ≠ 0 → ¬ FiniteType T (Invert Z.C s)) ∧
      IsClosed ({w} : Set Z.W.S) ∧ w ∈ Z.D.locus ∧
      ∀ f ∈ Z.A, χ f = 0 ↔ ∃ t : Z.W.S.presheaf.stalk w,
        ¬ IsUnit t ∧ germ Z.W w t = Z.a.pull.symm (Z.ι f) := by
  exact BCHM.Session3.Descent.badCharacterProof hk Z hf

-- @proof spread:avoidance | 8490 | standard
/-- A finite list of nonzero linear forms over an extension field can
simultaneously be kept nonzero by coefficients from the infinite ground
field, even for inseparable residue extensions. -/
theorem simultaneousAvoidance [Infinite k] (L : Type u) [Field L] [Algebra k L]
    {r n : ℕ} (a : Fin r → Fin n → L) (h : ∀ i, ∃ j, a i j ≠ 0) :
    ∃ c : Fin n → k, ∀ i, (∑ j, a i j * algebraMap k L (c j)) ≠ 0 := by
  let F (i : Fin r) : (Fin n → k) →ₗ[k] L := {
    toFun := fun c => ∑ j, a i j * algebraMap k L (c j)
    map_add' := by intro c d; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro t c
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
        Algebra.smul_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  have hker (i) : LinearMap.ker (F i) ≠ ⊤ := by
    intro he
    obtain ⟨j, hj⟩ := h i
    have hmem : (fun l => if l = j then (1 : k) else 0) ∈ LinearMap.ker (F i) := by
      rw [he]; exact Submodule.mem_top
    apply hj
    simpa [F, apply_ite] using LinearMap.mem_ker.mp hmem
  exact Submodule.exists_forall_notMem_of_forall_ne_top (fun i => LinearMap.ker (F i)) hker

include alg ch in
-- @proof spread:5 | 8470 | research
/-- For a klt pair and a finite system of regular functions vanishing
on a horizontal centre, a single horizontal prime computes the threshold
among horizontal valuations. After shrinking the base it computes the
same minimum among all remaining valuations on the total space. -/
theorem horizontalThreshold (hp : p.Prime) (f : X.S ⟶ U.S)
    (hf : f ≫ U.toSpec = X.toSpec) (K B : Divisor X) (h : KltPair K B) (hr : RationalDiv B)
    (I : Finset X.F) (hi : I.Nonempty) (hz : 0 ∉ I)
    (ha : ∀ t ∈ I, IsSection (0 : Divisor X) ⊤ 1 t)
    (hc : ∃ x : X.S, f x = genericPoint U.S ∧ ∀ g ∈ I, ∃ t : X.S.presheaf.stalk x,
      ¬ IsUnit t ∧ germ X x t = g) :
    ∃ (V : U.S.Opens) (Y : Variety k) (a : Modification Y X) (P : Prime Y) (s : ℚ),
      (V : Set U.S).Nonempty ∧ IsNormal Y.S ∧ f (a.f P.val) = genericPoint U.S ∧
      0 < s ∧ 0 < idealOrder I (fun t => (ord P (a.pull t) : ℝ)) ∧
      LogDiscrepancy a K B P (s * idealOrder I (fun t => (ord P (a.pull t) : ℝ))) ∧
      ∀ (M : Variety k), IsNormal M.S → ∀ (b : Modification M X) (E : Prime M),
        f (b.f E.val) ∈ V → ∀ d, LogDiscrepancy b K B E d →
          (s:ℝ) * idealOrder I (fun t => (ord E (b.pull t) : ℝ)) ≤ d := by
  exact generic_threshold hp f K B h.1 h.2.2 hr I hi hz ha hc

-- Inside the induction use FloorsAt.prime from Session3.DimensionStep.
-- Session3.FloorConclusions gives primeFloorFlip and terminateWithShrinking.

end BCHM.Graphs
end
end
