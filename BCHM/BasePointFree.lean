module

public import BCHM.Session4.InductionBound
import BCHM.Session1.ProjectiveAmple

public import BCHM.Session4.StageUnionStep
public import BCHM.Session4.StageAddCentreFinal
public import BCHM.Session4.DirSecondAssembly
public import BCHM.Session4.ReplaceFinish
public import BCHM.Session4.StageFaceConnectedSteps
public import BCHM.Session4.GlueProjective
public import BCHM.Session4.DirJetOldOpen
public import BCHM.Session4.StageSplitProgram
public import BCHM.Session4.StageThresholdModel
public import BCHM.Session4.NormalSchemes
public import BCHM.Session4.DirJetTrivial
public import BCHM.Session4.DirJetNormalization
public import BCHM.Session4.PatchJets
public import BCHM.Session4.PatchGluing
public import BCHM.Session4.StageThresholdBoundary
public import BCHM.Session4.FirstModel
public import BCHM.Session4.JetTransfer
public import BCHM.Session4.PointMargin
public import BCHM.Session4.FaceAll
public import BCHM.Session4.StageOneComponent
public import BCHM.Session4.StageExtractPlace
public import BCHM.Session4.GlueProper
public import BCHM.Session4.StageVerticalStein
public import BCHM.Session4.StageThresholdBuild
public import BCHM.Session4.StageFibreOrder
public import BCHM.Session4.StageFaceMori
public import BCHM.Session4.EtaleSplit

public import BCHM.Session4.DirFace

public import BCHM.Session4.FaceStein

public import BCHM.Session4.StageFlatten
public import BCHM.Session4.MarkedProgram

public import BCHM.Session4.StageGenericWeight

public import BCHM.Session4.FaceKeel

public import BCHM.Session4.FibreStein
public import BCHM.Session4.AllFibres

public import BCHM.Session4.SliceReturn
public import BCHM.Session4.ThroughCurve

public import BCHM.Session4.FanoSpan

public import BCHM.Session4.GroundPositive

public import BCHM.Session4.OpenGeneration

public import BCHM.Session4.AffineReduction

public import BCHM.Session5.Ample

public import BCHM.Session4.Generation

public import BCHM.Session4.KeelOpen

public import BCHM.Session4.QuotientSupport
public import BCHM.Session4.StageSmall
public import BCHM.Session5.Principal

public import BCHM.Session4.SmallNegative

public import BCHM.Session4.ExDimension
public import BCHM.DirectedSteps
public import BCHM.Session5.MovContractions
public import BCHM.Session5.Box
public import BCHM.Session5.Vertices
public import BCHM.Session3.GStepsSupport
public import BCHM.Session4.DirAvoid

public import BCHM.Session4.FibreLift

public import BCHM.Session4.BaseJets

public import BCHM.Session4.PointBound
public import BCHM.Session4.Vertical

public import BCHM.Session4.MoriDegree

public import BCHM.Session4.Factor

public import BCHM.Session4.Extraction

public import BCHM.Session4.Nilpotent
public import BCHM.Session4.Reserve

public import BCHM.Session4.PointBlowup

public import BCHM.Session4.Divisorial
public import BCHM.Session4.Flip
public import BCHM.Session4.FaceInputs

public import BCHM.Session4.Negativity

public import BCHM.Session4.Perturb

public import BCHM.Session4.Margin

public import BCHM.Session4.Strict

public import BCHM.Session4.Connected
public import BCHM.Session4.Rational

public import BCHM.Session4.FibreDimensions

public import BCHM.Session4.Lines

public import BCHM.Session4.Lengths

public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import BCHM.Cone
public import BCHM.Resolution
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import BCHM.BasePointFreeStages
public import BCHM.Types.BasePointFree

/-!
# Base point freeness and connectedness

Sections 20 and 21.2–3. To handle nonnormal supports, and also the actual
scheme fibres in the Cascini–Tanaka theorem, line bundles are given by
transition units. Generation on their inverse images uses sections on the
scheme itself. Birational pullbacks of weights continue to use Main's divisors.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y Z U V W : Variety k}
variable {S T B : Scheme.{u}}

/-! ### Cascini–Tanaka's descent and fibrewise theorems -/

-- @proof CT:2.11(3) | 9437 | hard
/-- Relative semiampleness descends under a proper surjection with connected
geometric fibres in positive characteristic over a quasi-compact base.
The target need not be normal. -/
theorem connectedDescent [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hB : CompactSpace B)
    (π : S ⟶ B) (hπ : IsProper π) (g : T ⟶ S) (hg : IsProper g)
    (hs : Function.Surjective g) (hc : ConnectedOver g Set.univ)
    (L : Line S) (h : SemiPull π L g) : SemiPull π L (𝟙 S) := by
  exact connectedDescentCompact hp b hb hB π hπ g hg hs hc L h

-- @proof CT:2.11(4) | 9438 | hard
/-- Relative semiampleness descends under a proper surjection with normal
target over a finite type base in positive characteristic. -/
theorem normalDescent [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hB : CompactSpace B)
    (π : S ⟶ B) (hπ : IsProper π) (g : T ⟶ S) (hg : IsProper g)
    (hs : Function.Surjective g) (hn : IsNormal S)
    (L : Line S) (h : SemiPull π L g) : SemiPull π L (𝟙 S) := by
  exact normalDescentCompact b hb hB π hπ g hg hs hn L h

-- @proof CT:generic | 9444 | research
/-- Over an uncountable algebraically closed field, generation by powers on
all closed scheme fibres implies the same on every scheme fibre, including
the generic fibre. The generating power may depend on the point. -/
theorem allFibres [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b)
    (π : S ⟶ B) (hπ : IsHProjective π)
    (L : Line S) (h : ∀ y : B, IsClosed ({y} : Set B) → Fibrewise π L y) :
    ∀ y : B, Fibrewise π L y := by
  exact allFibresProof b hb π hπ L h

-- @proof CT:1.2 | 9445 | frontier
/-- For a projective morphism of finite type schemes over an uncountable
algebraically closed field of positive characteristic, semiampleness on
all closed scheme fibres implies relative semiampleness. -/
theorem closedFibreCriterion [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b) (hc : CompactSpace B)
    (π : S ⟶ B) (hπ : IsHProjective π)
    (L : Line S) (h : ∀ y : B, IsClosed ({y} : Set B) → Fibrewise π L y) :
    SemiPull π L (𝟙 S) := by
  have aux : ∀ d, ConnectedCase k d := by
    intro d
    induction d with
    | zero => exact zeroFibreProblem hp
    | succ d ih =>
      have ha := normalInduction hp d ih
      exact connectedInduction hp d ih ha (conductorInduction hp d ih ha)
  exact steinReduction hp aux b hb hc π hπ L (allFibres hp b hb π hπ L h)

-- @proof CT:reduction | 9446 | standard
/-- For a nilpotent thickening of a closed support, a power of each generator
on the reduction lifts. Thus generation by a power descends to the thickening. -/
theorem nilpotentLifting [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : S ⟶ Spec (CommRingCat.of k)) (hs : IsLocallyNoetherian S) (hc : CompactSpace S)
    (i : T ⟶ S) (hi : IsClosedImmersion i) (hr : IsReduced T) (hsur : Function.Surjective i)
    (L : Line S) (n : ℕ) (hn : 0 < n) (h : Generates L i n ⊤) :
    ∃ e : ℕ, Generates L (𝟙 S) (p^e*n) ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hc' : Stacks.Frobenius.IsInCharacteristic S p := by
    simpa only [map_natCast,map_zero] using congrArg
      ((Scheme.ΓSpecIso (.of k)).inv ≫ b.appTop) (CharP.cast_eq_zero k p)
  exact thickeningPower hc' i hsur L n h

-- @proof CT:2.17 | 9935 | research
/-- For a contraction to a rationally factorial base with no prime mapping into
codimension two or more, a relatively nef rational Cartier weight trivial on
the generic fibre up to a multiple descends up to rational linear equivalence. -/
theorem verticalDescent [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ U.S) (hx : IsNormal X.S)
    (hc : Contraction π) (hu : QFactorial U)
    (hd : ∀ E : Prime X, Order.coheight (π E.val) ≤ 1)
    (D : Divisor X) (hq : QCartier D) (hn : Nef π D) (ht : GenericTrivial π D) :
    ∃ P : Divisor U, QCartier P ∧ QPull π D P := by
  exact verticalDescentOfGeneric π hx hc hu hd D hq hn ht

/-! ### Relative base point freeness -/

variable {π : X.S ⟶ U.S} {K Δ L : Divisor X}

-- @proof bpf:ampleMargin | 9417 | hard
/-- On a rationally factorial model one can replace the real klt boundary by
a rational one and replace the positive scalar by a positive integer while
making the difference ample. -/
theorem ampleMargin [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : Margin π K Δ L) :
    ∃ (B : Divisor X) (m : ℕ), 0 < m ∧ RationalDiv B ∧ KltPair K B ∧
      Ample π (m • L - (K+B)) := by
  exact Session4.makeMargin hp hπ hx h

-- @proof bpf:keel | 9449 | hard
/-- In the relative Keel argument a nef class decomposed into an ample part
and an effective rational Cartier divisor is semiample if it is semiample on
the reduced support of that divisor. -/
theorem keelExtension [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) (A E : Divisor X)
    (hl : QCartier L) (hn : Nef π L) (ha : QCartier A) (ha' : Ample π A)
    (he : QCartier E) (he' : 0 ≤ E) (h : QRel π L (A+E))
    (hs : SemiOn π L (support E)) : SemiampleQ π L := by
  exact relativeKeel hp hx hπ hl hn he he' (qRelAmpleDifference hx hπ hn.1 he ha' h) hs

-- @proof bpf:reserve | 9488 | hard
/-- A rational dlt boundary with an ample fractional part can be replaced in
its class to reserve an effective ample scaling divisor up to any prescribed
positive upper parameter while preserving the floor and dlt singularities. -/
theorem reserveAmple [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : HasAmplePart π Δ) (a : ℚ) (hpos : 0 < a) :
    ∃ B H : Divisor X, RationalDiv B ∧ QRel π Δ B ∧ QCartier H ∧ 0 ≤ H ∧
      Ample π H ∧ (1/2 : ℝ) • H ≤ B - Floor B ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ a → Dlt K (B + t • H) ∧ Floor (B + t • H) = Floor Δ := by
  exact reserveProof hp hπ h hq ha a hpos

-- @proof bpf:wallBound | 9555 | hard
/-- Nefness of an lc adjoint on the zero face of a nef divisor implies global
relative nefness after adding twice the dimension times a Cartier multiple
of that divisor. The index may depend on the current model. -/
theorem zeroFaceBound [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : LC K Δ) (hq : RationalDiv Δ) (n e : ℕ) (hn : topologicalKrullDim X.S = n)
    (he : 0 < e) (hc : Cartier (e • L)) (hne : Nef π L)
    (hface : ∀ α ∈ Cone π, α L = 0 → 0 ≤ α (K+Δ)) :
    Nef π (K + Δ + (2*n*e) • L) := by
  refine Session4.nefIndex hp hd hπ hn h hne he hc ?_
  intro C hv hz
  have eq : C.cls L = 0 := by simp only [Curve.cls, ite_eq_left hne.1, hz]
  have hn' := hface _ (Session1.curve_mem hv) eq
  simpa only [Curve.cls, ite_eq_left h.2.1.2.2] using hn'

-- @proof bpf:thresholds | 9698 | standard
/-- Independent positive perturbations smaller than any fixed positive margin
can be chosen so that the discrepancy ratios at the finitely many relevant
places are positive and pairwise distinct. -/
theorem separateThresholds (n : ℕ) (a v : Fin n → ℚ)
    (ha : ∀ i, 0 < a i) (hv : ∀ i, 0 < v i) (ε : ℚ) (he : 0 < ε) :
    ∃ g : Fin n → ℚ, (∀ i, 0 < g i ∧ g i < min ε (a i)) ∧
      Function.Injective (fun i => (a i - g i) / v i) := by
  have sel : ∀ s : Finset (Fin n), ∃ g : Fin n → ℚ,
      (∀ i ∈ s, 0 < g i ∧ g i < min ε (a i)) ∧
      Set.InjOn (fun i => (a i - g i) / v i) (s : Set (Fin n)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f, hf, hinj⟩ := ih
      let bad := fun j => a i - (a j - f j) / v j * v i
      obtain ⟨x, hx, havoid⟩ := (Set.Ioo_infinite (lt_min he (ha i))).exists_notMem_finite
        (s.finite_toSet.image bad)
      let g := Function.update f i x
      have hi' : g i = x := Function.update_self _ _ _
      have hsame : ∀ j ∈ s, g j = f j := fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hi']
        rw [hsame j hj]
        exact hf j hj
      · rw [Finset.coe_insert, Set.injOn_insert (show i ∉ (s : Set (Fin n)) from hi)]
        constructor
        · intro j hj l hl heq
          simp only [hsame j hj, hsame l hl] at heq
          exact hinj hj hl heq
        · rintro ⟨j, hj, heq⟩
          simp only [hsame j hj, hi'] at heq
          apply havoid
          refine ⟨j, hj, ?_⟩
          dsimp [bad]
          rw [heq, div_mul_cancel₀ _ (hv i).ne', sub_sub_cancel]
  obtain ⟨g, hg, hinj⟩ := sel Finset.univ
  exact ⟨g, fun i => hg i (Finset.mem_univ _), fun _ _ =>
    hinj (Finset.mem_univ _) (Finset.mem_univ _)⟩

-- @proof bpf:negativePart | 9746 | hard
/-- At the nef endpoint over the old model the effective exceptional positive
part disappears if its support has no component in common with the negative part. -/
theorem eliminatePositivePart (hX : IsNormal X.S) (hY : IsNormal Y.S)
    (f : Modification Y X) (P C : Divisor Y) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (hq : QCartier P) (hq' : QCartier C) (hex : PushesTo f P 0)
    (hdis : ∀ E, P E ≠ 0 → C E = 0) (hn : Nef f.f (P-C)) :
    P = 0 ∧ Nef f.f (-C) := by
  have hle : P-C ≤ 0 := Session4.nefNonpositive f hX hY hn fun Q E hE => by
    rw [Finsupp.sub_apply,hex Q E hE,Finsupp.zero_apply]
    exact sub_nonpos.mpr (hc E)
  have hz : P = 0 := by
    apply le_antisymm _ hp
    intro E
    by_cases he : P E = 0
    · exact he.le
    have h := hle E
    rwa [Finsupp.sub_apply,hdis E he,sub_zero] at h
  exact ⟨hz,by simpa [hz] using hn⟩

-- @proof conn:small | 10403 | research
/-- On an affine base a small factorialization of a negative dlt pair
admits an effective rational boundary with the pulled-back floor and ample
negative adjoint. -/
theorem restoreNegativity [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hf : QCartier (Floor Δ))
    (ha : Ample π (-(K+Δ))) (a : Modification Y X) (hs : Small a)
    (hy : IsNormal Y.S) (hfac : QFactorial Y) :
    ∃ K' B : Divisor Y, PushesTo a K' K ∧ RationalDiv B ∧ Dlt K' B ∧
      PullsTo a (Floor Δ) (Floor B) ∧ Ample (a.f ≫ π) (-(K'+B)) := by
  exact Session4.smallNegative hp hc.1 hu h hq hf ha a hs hy hfac

-- @proof conn:nefEnd | 10484 | hard
/-- For an effective rational Cartier divisor with nef negative on a normal
contraction every nonempty geometric fibre of its support is connected. -/
theorem antiNefSupport [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (D : Divisor X) (hq : QCartier D) (he : 0 ≤ D) (hn : Nef π (-D)) :
    ConnectedOver π (support D) := by
  have : LocallyOfFiniteType X.toSpec := locallyOfFiniteTypeOfVariety X
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  exact ConnectedOver.ofClosedFibres (isProper_of_isProjectiveMorphism _ hc.1.1)
    (contractionConnected hx hc) (isClosedDivisorSupport D)
    (supportSaturatedOfConnectedClosedFibre hx hc D hq he hn)

-- @proof conn:moriEnd | 10488 | hard
/-- On a rank-one fibre contraction with negative adjoint there cannot be two
disjoint floor primes, one relatively ample and the other finite onto its
image. The generic curve would have adjoint degree at least zero. -/
theorem moriEndpoint [IsAlgClosed k] (hc : Contraction π) (hr : RankOne π)
    (hd : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (hx : QFactorial X) (h : Dlt K Δ) (hq : RationalDiv Δ)
    (ha : Ample π (-(K+Δ))) (P Q : Prime X) (hp : Δ P = 1) (hq' : Δ Q = 1)
    (hp' : Ample π P.divisor) (hfin : ∀ y : U.S, (Q.locus ∩ π ⁻¹' {y}).Finite) :
    ¬ Disjoint P.locus Q.locus := by
  exact Session4.moriNonDisjoint hc hd h ha P Q hp hq' hp' hfin


end BCHM.BPF

namespace BCHM
variable {k : Type u} [Field k] {X Y : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
include alg ch hp hr

theorem divisorialTargetOfLower {d : ℕ}
    (lower : ∀ {T V : Variety k}, InScope p T → topologicalKrullDim T.S < d →
      ∀ (f : T.S ⟶ V.S), ProjectiveOver f → ∀ K B D,
        BPF.Margin f K B D → SemiampleQ f D ∧ BPF.Descent f D)
    (hlt : topologicalKrullDim X.S < d)
    (K B : Divisor X) (h : Dlt K B) (hf : QFactorial X)
    (a : Modification X Y) (ha : Contraction a.f) (hrank : RankOne a.f)
    (hn : Ample a.f (-(K+B))) (hs : ¬ Small a) :
    QFactorial Y ∧ ∃! P, Exceptional a P := by
  obtain ⟨P,hP⟩ : ∃ P, Exceptional a P := not_forall.mp hs
  have hx := h.1.2.1.1
  refine ⟨Session4.factorialTarget hx ha.2.1 hf hrank hP ?_,
    ⟨P,hP,fun Q hQ => Session4.uniqueExceptional hx ha.2.1 hf hrank hP hQ⟩⟩
  intro D hq hnum
  have hnum' := hnum
  rw [NumEq,sub_zero] at hnum'
  have hnef := (nefCurveCriterion _ a.projective hx _ hnum'.1).mpr fun C hv => (hnum'.2 C hv).ge
  obtain ⟨G,hG,hA⟩ := Session4.shrinkNegative hp a.projective hf h hn
  have hpos : Ample a.f ((1 : ℝ) • D - (K+G)) := by
    rw [one_smul,sub_eq_add_neg,add_comm]
    exact ampleAddNef _ a.projective hx _ _ hA hnef
  exact (lower hr hlt _ a.projective K G D
    ⟨hG,hq,hnef,1,one_pos,Session5.nefOfAmple hpos,_,hpos,le_rfl⟩).2 ha hnum

variable {U : Variety k} {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
include hπ

theorem contractAndDescendOfLower {d : ℕ}
    (lower : ∀ {T V : Variety k}, InScope p T → topologicalKrullDim T.S < d →
      ∀ (f : T.S ⟶ V.S), ProjectiveOver f → ∀ K B D,
        BPF.Margin f K B D → SemiampleQ f D ∧ BPF.Descent f D)
    (hlt : topologicalKrullDim X.S < d)
    (K B : Divisor X) (h : KltPair K B ∨ (QFactorial X ∧ Dlt K B))
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), ContractsRay π f α ∧ Ample f (-(K+B)) ∧
      ∀ D, RCartier D → α D = 0 → BCHM.Descent f D := by
  have hlc : LC K B := h.elim Session4.lcOfKlt fun hh => hh.2.1
  have hx := hlc.2.1.1
  obtain ⟨n,hd,_⟩ := hlc.2.1.2.1
  obtain ⟨L,hq,hs,ha⟩ := rationalSupport hp hr hπ K B hlc α he hn
  obtain ⟨G,hG,hA⟩ := Session4.lowerAtSupport hp hπ h ha
  have hm : BPF.Margin π K G L :=
    ⟨hG,hq,hs.1,1,one_pos,by rw [one_smul]; exact ⟨Session5.nefOfAmple hA,_,hA,le_rfl⟩⟩
  have hsemi := (lower hr hlt _ hπ K G L hm).1
  obtain ⟨C,hv,_,hray,_⟩ := (realLength hp hr hπ hd K B hlc α he hn).1
  obtain ⟨Y,f,hf⟩ := Session4.contractSupport hx hπ he hq hs hsemi C hv hray
  refine ⟨Y,f,hf,Session4.negativeRelative hx hπ hf he.1 hs hlc.2.1.2.2 ha,?_⟩
  have hg := Session4.negativeRelative hx hπ hf he.1 hs hG.1.2.2 hA
  intro D hD hz
  refine Session4.descendAlongRay hx hf C hv hray ?_ hD hz
  intro M hM hzero
  have hzero' := hzero
  rw [NumEq,sub_zero] at hzero'
  have hnef := (nefCurveCriterion f hf.1.1 hx _ hzero'.1).mpr fun T hT => (hzero'.2 T hT).ge
  have hpos : Ample f ((1 : ℝ) • M - (K+G)) := by
    rw [one_smul,sub_eq_add_neg,add_comm]
    exact ampleAddNef _ hf.1.1 hx _ _ hg hnef
  exact (lower hr hlt _ hf.1.1 K G M
    ⟨hG,hM,hnef,1,one_pos,Session5.nefOfAmple hpos,_,hpos,le_rfl⟩).2 hf.1 hzero

end BCHM

namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y Z U V W : Variety k}
variable {S T B : Scheme.{u}}
variable {π : X.S ⟶ U.S} {K Δ L : Divisor X}

theorem Face.stepInputsOfLower (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) {d : ℕ}
    (lower : ∀ {T V : Variety k}, InScope p T → topologicalKrullDim T.S < d →
      ∀ (f : T.S ⟶ V.S), ProjectiveOver f → ∀ K B D,
        BPF.Margin f K B D → SemiampleQ f D ∧ BPF.Descent f D) : Face.StepInputs p k d where
  contract hd hlt hπ K B h hfac α he hn :=
    contractAndDescendOfLower hp hd hπ lower hlt K B (.inr ⟨hfac,h⟩) α he hn
  flip hd _ a hc hs hr hq K B h hn := dltFlip hp hd a hc hs hr hq K B h hn
  factorial hd hlt K B h hf a hc hr hn hs :=
    (divisorialTargetOfLower hp hd lower hlt K B h hf a hc hr hn hs).1

section
open Session5
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem floorCoeff (D : Divisor X) (P : Prime X) :
    Floor D P = if D P = 1 then 1 else 0 := rfl

private theorem floorSet (D : Divisor X) : support (Floor D) = FloorLocus D := by
  ext x
  simp [support,FloorLocus,Finsupp.mem_support_iff,floorCoeff]

private theorem floorBounds (D : Divisor X) (hD : 0 ≤ D) : 0 ≤ Floor D ∧ Floor D ≤ D := by
  constructor
  · intro P
    rw [Finsupp.zero_apply,floorCoeff]
    split <;> simp
  · intro P
    rw [floorCoeff]
    split
    · exact le_of_eq (Eq.symm ‹D P = 1›)
    exact hD P

private theorem scaledRational {D : Divisor X} (h : RationalDiv D) (t : ℚ) :
    RationalDiv ((t:ℝ) • D) := by
  intro P
  obtain ⟨r,hr⟩ := h P
  exact ⟨t*r,by rw [Finsupp.smul_apply,smul_eq_mul,hr,Rat.cast_mul]⟩

theorem noSplitFactorialFromSteps (hp : p.Prime) {d : ℕ} (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d)
    (hx : QFactorial X) (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : Ample π (-(K+Δ)))
    (F G : Set X.S) (hsplit : SplitSupport π F G) (hfg : F ∪ G = FloorLocus Δ) :
    False := by
  obtain ⟨B,H,ε,β,t,hε,hβ,_,hh,hh',hh₀,hb,hsub,hb',hfloor,_,_,he,_⟩ :=
    negativeFloorBoundary hp hd hx hc hu h hq ha
  obtain ⟨hf0,hfle⟩ := floorBounds Δ h.1.1
  have hr : RationalDiv (Floor Δ) := by
    intro P
    rw [floorCoeff]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have hβ' : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hamp : HasAmplePart π B := by
    refine ⟨(β:ℝ) • H,qcOfRat hx (scaledRational (ratOfQC hh) β),scaleAmple hh' hβ',
      smul_nonneg hβ'.le hh₀,?_⟩
    rw [hfloor,le_sub_iff_add_le,add_comm]
    exact (add_le_add_left hfle _).trans hsub
  let C := (ε:ℝ) • Floor Δ
  have hset : FloorLocus B = FloorLocus Δ := by rw [← floorSet,← floorSet,hfloor]
  have hs : support C = FloorLocus B := by
    rw [hset,← floorSet]
    ext x
    simp [support,C,Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul,hε'.ne']
  have he' : QRel π (K+B) (-C) := by simpa only [C,neg_smul] using he
  obtain ⟨Y,v,L,D,hY,hv,hD,hrD,hend⟩ := splitEndpointFromSteps hp I hd hlt hx hc hu hb' hb hamp C
    (smul_nonneg hε'.le hf0) (qcOfRat hx (scaledRational hr ε)) hs he' F G hsplit
    (hfg.trans hset.symm)
  rcases hend with ⟨E,he,hq,hn,hbad⟩|⟨T,r,P,Q,hc,hr,ha,hd,hp,hq,hpa,hdis,hfin⟩
  · exact hbad (antiNefSupport hD.1.2.1.1 hv E hq he hn)
  · exact moriEndpoint hc hr hd hY hD hrD ha P Q hp hq hpa hfin hdis

theorem noSplitAffineFromSteps (hp : p.Prime) {d : ℕ} (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d)
    (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hf : QCartier (Floor Δ))
    (ha : Ample π (-(K+Δ))) (F G : Set X.S) (hsplit : SplitSupport π F G)
    (hfg : F ∪ G = FloorLocus Δ) : False := by
  have hfrac : Δ-Fraction Δ = Floor Δ := by
    ext P
    by_cases he : Δ P = 1 <;> simp [Fraction,he,floorCoeff]
  obtain ⟨Y,a,L,G',hs,hY,hg,_,_,_⟩ := Directed.factorialize_floor hp hd h (hfrac.symm ▸ hf)
  have hx := h.1.2.1.1
  have hy := hg.1.2.1.1
  obtain ⟨K',B,_,hr,hb,hfloor,hamp⟩ :=
    restoreNegativity hp hd hc hu h hq hf ha a hs hy hY
  have hin : InScope p Y := ⟨hd.1,by rw [Session4.dimensionOfModification a]; exact hd.2⟩
  have hc' := NV.contractionComp (NV.contractionOfModification a hx) hc
  refine noSplitFactorialFromSteps hp I hin (by rw [Session4.dimensionOfModification a]; exact hlt) hY hc' hu hb hr hamp (a.f ⁻¹' F) (a.f ⁻¹' G) ?_ ?_
  · obtain ⟨hF,hG,hdis,hmeet⟩ := hsplit
    refine ⟨hF.preimage a.f.continuous,hG.preimage a.f.continuous,
      Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hdis hx hy),?_⟩
    obtain ⟨u,⟨x,hx',hxu⟩,⟨y,hy',hyu⟩⟩ := hmeet
    obtain ⟨x',rfl⟩ := Resolution.surjective a x
    obtain ⟨y',rfl⟩ := Resolution.surjective a y
    exact ⟨u,⟨x',hx',hxu⟩,⟨y',hy',hyu⟩⟩
  · rw [← Set.preimage_union,hfg,← floorSet,← floorSet]
    exact (Graphs.pull_support_eq hx hy hf (floorBounds Δ h.1.1).1 hfloor).symm

end

theorem connectedFloorFromSteps [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) {d : ℕ} (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d) (hc : Contraction π) (h : Dlt K Δ) (hq : RationalDiv Δ)
    (hf : QCartier (Floor Δ)) (ha : Ample π (-(K+Δ))) :
    ConnectedOver π (FloorLocus Δ) := by
  by_contra hn
  have hx := h.1.2.1.1
  have hclosed : IsClosed (FloorLocus Δ) := by rw [← floorSet]; exact isClosedDivisorSupport _
  obtain ⟨V,f,Y,g,v,A,B,hu,he,heq,hy,hsq,hv,hu',hs⟩ :=
    separateEtale hx hc _ hclosed hn
  obtain ⟨hd',L,G,hl,hr,hf',ha',hfg⟩ :=
    Session4.EtaleChange.affineSplit hp hd hc h hq hf ha hu he heq hy hsq hv A B hu'
  have : Etale g := MorphismProperty.of_isPullback hsq.flip he
  have hg : g ≫ X.toSpec = Y.toSpec := by
    rw [← hc.1.2,← Category.assoc,hsq.w,Category.assoc,heq,hv.1.2]
  have hlt' : topologicalKrullDim Y.S < d := by
    rw [Session4.EtaleChange.dimension g hg]
    exact hlt
  exact noSplitAffineFromSteps hp I hd' hlt' hv hu hl hr hf' ha' A B hs hfg

theorem Face.inputsOfLower (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) {d : ℕ}
    (lower : ∀ {T V : Variety k}, InScope p T → topologicalKrullDim T.S < d →
      ∀ (f : T.S ⟶ V.S), ProjectiveOver f → ∀ K B D,
        BPF.Margin f K B D → SemiampleQ f D ∧ BPF.Descent f D) : Face.Inputs p k d where
  toStepInputs := Face.stepInputsOfLower k hp lower
  connected hd hlt hc h hq hf ha := connectedFloorFromSteps hp (Face.stepInputsOfLower k hp lower) hd hlt hc h hq hf ha
  free hd hlt f hf K B M hm := (lower hd hlt f hf K B M hm).1


/-- The field can change in the reduction to an uncountable field.
The dimension bound for the available floor arguments stays fixed. -/
abbrev FacesBelow (p δ : ℕ) [InductionBound.{u} p] : Prop :=
  ∀ (F : Type u) [Field F] [IsAlgClosed F] [CharP F p], Face.Inputs p F δ

theorem effectiveRestrictionBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (m : ℚ) (hm : 0 ≤ m) (J A : Divisor X) (hj : QCartier J) (he : 0 ≤ J)
    (ha : QCartier A) (hn : Nef π A) (hr : QRel π J ((m : ℝ) • L - A)) :
    SemiOn π L (support J) := by
  obtain ⟨T⟩ := orderedThresholds hp hd h he hj
  have hh : RestrictionData π K Δ L J m := ⟨h, hj, he, hm, A, ha, hn, hr⟩
  have hk := h.2.2.2.1
  exact visitThresholds T hk.1.1 hj he hk.2.1 (semiOnEmpty hk.1.1 h.2.2.2.2.2.1)
    (addCentreFromInputs hp (lower k) hd limit m hh T)

section
open Session1
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem relOfLin {D G : Divisor X} (h : QLin D G) : QRel π D G := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,0,hn,Session5.principalTwist (f := 1) ⟨one_ne_zero,by simp [ord]⟩ _,
    by rwa [add_zero]⟩

/-- Over an affine base, Keel's extension step applies directly to the
effective part of a big decomposition. -/
theorem reducedBigBounded (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (hb : Big π L) : SemiampleQ π L := by
  obtain ⟨hu,hc,_,hk,_,hl,hn,_⟩ := id h
  have hx := hk.1.1
  obtain ⟨A,J,_,ha,ha',hj,hq,he⟩ := bigDecomposition hx hu hc.1 hl hb
  have hr : QLin J (((1:ℚ):ℝ) • L-A) := by
    obtain ⟨n,hpos,t,ht⟩ := he
    refine ⟨n,hpos,t⁻¹,inv_ne_zero ht.1,fun P => ?_⟩
    rw [Rat.cast_one,one_smul,show n • J - n • (L-A) = -(n • L - n • (A+J)) by
      rw [smul_add,smul_sub]; abel]
    rw [Finsupp.neg_apply,ht.2,ord,ord,Scheme.ord_inv,Int.cast_neg]
  exact keelExtension hp hx hc.1 A J hl hn ha ha' hq hj (relOfLin he)
    (effectiveRestrictionBounded hp lower limit hd h 1 zero_le_one J A hq hj ha (Session5.nefOfAmple ha')
      (relOfLin hr))

/-- The principal divisor over a closed point gives the fibrewise
hypothesis on the actual scheme fibre. -/
theorem reducedPositiveBounded [Uncountable k] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (h : ReducedSetting π K Δ L) (hu : 0 < topologicalKrullDim U.S) : SemiampleQ π L := by
  have hc := h.2.1
  have hx := h.2.2.2.1.1.1
  obtain ⟨m,hm,hL⟩ := h.2.2.2.2.2.1
  obtain ⟨P,hP⟩ := lineOfCartier hx hL
  have htest (y : U.S) (hy : IsClosed ({y} : Set U.S)) : Fibrewise π P y := by
    obtain ⟨J,hJ,hpos,hlin,hsub⟩ := fibreDivisor h hu y hy
    have hq : QCartier (0 : Divisor X) := ⟨1,one_pos,by
      rw [one_smul]; exact (restrict_zero (𝟙 X.S)).1⟩
    have hn : Nef π 0 := (nefCurveCriterion π hc.1 hx _ realZero).mpr
      (fun C _ => (degree_zero hx C).ge)
    have hr : QLin J (((0:ℚ):ℝ) • L - 0) := ⟨1,one_pos,by simpa using hlin⟩
    have hs := effectiveRestrictionBounded hp lower limit hd h 0 le_rfl J 0 ⟨1,one_pos,by simpa using hJ⟩
      hpos hq hn (relOfLin hr)
    exact fibreGeneration hp hx hc.1 y hy (support J) hsub hs P m hm hP
  obtain ⟨n,hn,hg⟩ := semiampleOfLine hL hP (closedFibreCriterion hp U.toSpec
    (locallyOfFiniteTypeOfVariety U) U.compact π hc.1.1 P htest)
  exact ⟨n*m,Nat.mul_pos hn hm,by rwa [mul_smul]⟩

theorem positiveAffineBounded (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (h : Margin π K Δ L) (hc : Contraction π) (hu : IsAffine U.S)
    (hpos : (Uncountable k ∧ 0 < topologicalKrullDim U.S) ∨ Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  obtain ⟨Z,v,G,D,N,hd',hZ,hr,hbig,hdown⟩ := Session4.reduceAffineMarginBounded hp hd h hc hu
  have hs : SemiampleQ π L := by
    apply hdown
    rcases hpos with ⟨hu',hdim⟩|hb
    · exact reducedPositiveBounded hp lower (hZ.trans limit) hd' hr hdim
    · exact reducedBigBounded hp lower (hZ.trans limit) hd' hr (hbig hb)
  exact ⟨hs,Session4.numericalDescent h.1.1.1 h.2.1 hs⟩

theorem marginBigBounded (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L) (hb : Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  obtain ⟨Y,f,hc,hm,hb',_,hdown⟩ := Session4.globalSteinMargin hπ h
  have hs := hdown (Session4.localizeMarginBounded hd hm hc (fun hd' hW hm' hc' hu _ hbig =>
    (positiveAffineBounded hp lower (hW.trans limit) hd' hm' hc' hu (.inr (hbig (hb' hb)))).1))
  exact ⟨hs,Session4.numericalDescent h.1.1.1 h.2.1 hs⟩

theorem marginPositiveLargeBounded [Uncountable k] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π))) : SemiampleQ π L := by
  obtain ⟨Y,f,hc,hm,_,hy,hdown⟩ := Session4.globalSteinMargin hπ h
  apply hdown
  refine Session4.localizeMarginBounded hd hm hc (fun hd' hW hm' hc' hu he _ =>
    (positiveAffineBounded hp lower (hW.trans limit) hd' hm' hc' hu (.inl ⟨inferInstance,?_⟩)).1)
  rw [he]
  exact hy hpos

theorem marginPositiveBounded (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π))) : SemiampleQ π L ∧ Descent π L := by
  obtain ⟨Y,f,hc,hm,_,hy,hdown⟩ := Session4.globalSteinMargin hπ h
  suffices hs : SemiampleQ f L from
    ⟨hdown hs,Session4.numericalDescent h.1.1.1 h.2.1 (hdown hs)⟩
  apply Session4.localizeMarginBounded hd hm hc
  intro W V g A G D hd' hW hm' hc' hu he _
  obtain ⟨Z,v,M,E,N,hdZ,hZ,hr,_,hdown'⟩ := Session4.reduceAffineMarginBounded hp hd' hm' hc' hu
  apply hdown'
  apply Session4.Ground.reducedBounded hp hdZ hr
  intro Ω _ _ _ _ T S q J F H hdT hT hq hs he' hM
  apply marginPositiveLargeBounded hp lower (hT.trans (hZ.trans (hW.trans limit))) hdT hq hM
  rw [Set.range_eq_univ.mpr hs,(Homeomorph.Set.univ S.S).isHomeomorph.topologicalKrullDim_eq,he',he]
  exact hy hpos

end

theorem positiveCaseBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π)) ∨ Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  rcases hpos with hpos | hb
  · exact marginPositiveBounded hp lower limit hd hπ h hpos
  · exact marginBigBounded hp lower limit hd hπ h hb

-- @proof bpf:steinDescent | 9837 | hard
/-- Numerical triviality of a semiample rational Cartier divisor on a
contraction forces the intermediate Stein map to be finite and gives rational
linear descent to the original base. -/
theorem steinDescent [IsAlgClosed k] (hx : IsNormal X.S) (hl : QCartier L)
    (hs : SemiampleQ π L) : Descent π L := by
  exact Session4.numericalDescent hx hl hs

section
open Session1

theorem bigQuotientBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (hw : IsNormal W.S) (μ : Modification W X) (g : W.S ⟶ Y.S) (hc : Contraction g)
    (v : Y.S ⟶ U.S) (hy : ProjectiveOver v) (comm : μ.f ≫ π = g ≫ v)
    (P : Divisor Y) (hq : QCartier P) (hn : Nef v P) (hb : Big v P)
    (L' G : Divisor W) (hl : PullsTo μ L L') (hg : QPull g G P)
    (hr : QRel (g ≫ v) L' G) : SemiampleQ π L := by
  have hx := h.2.2.2.1.1.1
  have hindex := h.2.2.2.2.2.1
  have normal := hc.2.1
  obtain ⟨Q,hq',hn',hb',hpull⟩ := adjustQuotient hc hy hn hb hg hr
  obtain ⟨A,E,hA,hqa,ha,hE,hqe,he⟩ := bigDecomposition normal h.1 hy hq' hb'
  have hrel : QRel (g ≫ v) L' L' := qRelIffTwist.mpr (by rw [sub_self];exact
    (Bounded.rationalTwists _).zero_mem)
  obtain ⟨J,hj,hqj,hrj,hset⟩ := quotientPush hx hw μ g hc v comm (add_nonneg hA hE)
    he hindex L' L' hl hpull hrel
  have hz : QCartier (0 : Divisor X) := ⟨1,one_pos,by
    rw [one_smul]; exact (restrict_zero (𝟙 X.S)).1⟩
  have hnz : Nef π 0 := (nefCurveCriterion π h.2.1.1 hx _ realZero).mpr
    (fun C _ => (degree_zero hx C).ge)
  have hs := effectiveRestrictionBounded hp lower limit hd h 1 zero_le_one J 0 hqj hj hz hnz
    (by simpa using hrj)
  have hsub : g ⁻¹' support E ⊆ μ.f ⁻¹' support J := by
    rw [hset]
    apply Set.preimage_mono
    intro x hx'
    obtain ⟨R,hR,hr⟩ := Set.mem_iUnion₂.mp hx'
    have hpos : 0 < E R := lt_of_le_of_ne (hE R) (Finsupp.mem_support_iff.mp hR).symm
    have hpos' : 0 < (A+E) R := add_pos_of_nonneg_of_pos (hA R) hpos
    exact Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr hpos'.ne',hr⟩
  have hsemi : SemiOn v Q (support E) :=
    quotientSupport hp h.1 hx hw μ g hc hl hpull _ _ (isClosedDivisorSupport E) hsub hs
  have hqsemi := keelExtension hp normal hy A E hq' hn' hqa ha hqe hE (relOfLin he) hsemi
  refine semiampleOfPull μ hx hw hindex hl ?_
  rw [comm]
  exact hpull.semiample h.1 normal hw hc.2.2.1 hqsemi

end

/-! ### A flat quotient and estimates at one fibre -/

-- @proof bpf:denseZero | 9904 | research
/-- In a flat projective family with pure-dimensional fibres, a nef class
of degree zero on curves of very general fibres is numerically trivial on
every fibre. -/
theorem flatFibreTriviality [IsAlgClosed k] [Uncountable k]
    (h : ProjectiveOver π) (hf : Flat π) (hs : Function.Surjective π)
    (hX : IsNormal X.S) (hU : IsNormal U.S) (hq : QCartier L) (hn : Nef π L)
    (d : ℕ) (hd : ∀ y : U.S, ∀ A : Set (π.fiber y),
      A ∈ irreducibleComponents (π.fiber y) → topologicalKrullDim A = d)
    (Z : ℕ → Closeds U.S) (hz : ∀ i, Z i ≠ ⊤)
    (ht : ∀ C : Curve X, C.Vertical π → (∀ x i, π (C.f x) ∉ Z i) → degree C L = 0) :
    NumEq π L 0 := by
  exact Session4.Slice.flatZero h hX hq hn Z hz ht

-- @proof bpf:primeImages | 9930 | hard
/-- A dominant equidimensional contraction with the expected upper bound
on all fibre dimensions sends every prime to the base or to a prime. -/
theorem primeImages (hc : Contraction π) (hx : IsNormal X.S) (d : ℕ)
    (hd : topologicalKrullDim X.S = topologicalKrullDim U.S + d)
    (h : ∀ y : U.S, topologicalKrullDim (π.fiber y) ≤ d) :
    ∀ E : Prime X, Order.coheight (π E.val) ≤ 1 := by
  exact Session4.imageCodim hc.1 d hd h

theorem genericWeightBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M) :
    GenericTrivial R.b M := by
  exact genericWeightWithPositiveDescentBounded
    (fun hd hT hπ hmargin hpos => (positiveCaseBounded hp lower (hT.trans limit) hd hπ hmargin (.inl hpos)).2) hd h hu R M hm


theorem absoluteQuotientBounded [IsAlgClosed k] [Uncountable k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (hn : ¬ NumEq π L 0) :
    ∃ R : Quotient π L, 0 < topologicalKrullDim R.Y.S := by
  have ⟨haf, hc, _, hk, _, hq, hnef, _⟩ := h
  have hx := hk.1.1
  have hs := Session4.pointSubsingleton hu
  have ha : AbsNef L := ⟨hnef.1, fun C =>
    (nefCurveCriterion π hc.1 hx L hnef.1).mp hnef C (fun _ _ => Subsingleton.elim _ _)⟩
  obtain ⟨G, hg⟩ := NR.nefReduction hx (Session4.projectiveOfPoint hc.1 haf hu) L ha
  obtain ⟨R⟩ := flattenReduction hp hd h hu hn G hg
  obtain ⟨M, hm, _⟩ := pullbackExists hx R.normal R.a L hnef.1
  have ht := genericWeightBounded hp lower limit hd h hu R M hm
  obtain ⟨P, hp', hn', he⟩ := descendedWeight hp hx hq hnef R M hm ht
  have hv := quotientPositive hx hq hnef hu R M hm P hp' he
  obtain ⟨z, hz, hcl, hpos⟩ := NR.simultaneousGeneral (fun _ => PositiveAt P)
    (fun _ => hv) R.O R.dense
  obtain ⟨I, hsupp, hf⟩ := closedFibre R z hz hcl
  exact ⟨⟨hu, R.Y, R.v, R.projective, R.smooth, P, hp', hn', R.W, R.normal, R.a, R.b,
    R.contraction, R.comm, ⟨M, hm, he⟩, z, hcl, hpos 0, R.O, R.V, R.affine, hz, R.flat,
    R.openGraph, I, hsupp, hf⟩, R.positive⟩

-- @proof bpf:baseJets | 10002 | research
/-- Positivity on every curve through the selected point gives arbitrarily
large lower bounds for the degrees of high twists relative to multiplicity
there, expressed by nefness on the point blowup. -/
theorem jetsOnBase [IsAlgClosed k] (R : Quotient π L)
    (h : 2 ≤ topologicalKrullDim R.Y.S) (H : Divisor R.Y) (ha : AmpleCartier R.v H) :
    BaseJets R H := by
  exact Session4.pointJets R H ha

-- @proof bpf:jets | 9983 | research
/-- On the base point blowup, large multiples of the descended weight plus
any fixed positive ample margin remain nef after subtracting a prescribed
exceptional multiple. On the source fibre blowup the analogous weights are ample. -/
theorem jets [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) (H : Divisor R.Y) (ha : AmpleCartier R.v H) :
    BaseJets R H ∧ SourceJets R := by
  have hb := jetsOnBase R hy H ha
  exact ⟨hb, transferJets h R H ha hb⟩

-- @proof bpf:fibrePlace | 10046 | research
/-- A perturbation on a log resolution gives an lc boundary with one lc
place, exceptional above the chosen fibre, and adjoint rationally equivalent
to a positive multiple of the weight. -/
theorem fibrePlace [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) :
    ∃ (m : ℕ) (Θ : Divisor X) (v : Place X),
      Δ ≤ Θ ∧ RationalDiv Θ ∧ OnlyPlace K Θ v ∧ Exceptional v.a v.E ∧
      v.center ∈ R.I.support ∧ QLin (K+Θ) ((m+1) • L) := by
  obtain ⟨Y⟩ := uniqueMinimum hp hd h R hy
  exact Session4.fibrePlaceOfResolution hp h R hy Y

-- @proof bpf:exceptionalFibre | 10107 | hard
/-- An effective relatively anti-nef divisor supported over a point on a
contraction with normal source contains the entire fibre if it meets it. -/
theorem entireFibre [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (E : Divisor X) (hq : QCartier E) (he : 0 ≤ E) (hn : Nef π (-E))
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) (hs : π '' support E = {y}) :
    support E = π ⁻¹' {y} := by
  refine Set.Subset.antisymm (fun x hx' => ?_) ?_
  · change π x ∈ ({y} : Set U.S)
    rw [← hs]
    exact ⟨x,hx',rfl⟩
  have hmem : y ∈ π '' support E := by rw [hs]; exact Set.mem_singleton _
  obtain ⟨x,hx',heq⟩ := hmem
  exact supportSaturatedOfConnectedClosedFibre hx hc E hq he hn y hy
    (connectedSingleton hx hc y) ⟨x,heq,hx'⟩

theorem bigBoundaryAdjointBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (hc : Contraction π) (hu : 0 < topologicalKrullDim U.S)
    (h : KltPair K Δ) (hq : QCartier (K+Δ)) (hb : Big π Δ) (hn : Nef π (K+Δ)) :
    SemiampleQ π (K+Δ) := by
  obtain ⟨D, hm⟩ := Session4.bigKltMargin hp hc.1 h hq hb hn
  have hd' : 0 < topologicalKrullDim (Set.range (⇑π)) := by
    rw [Set.range_eq_univ.mpr hc.2.2.1, (Homeomorph.Set.univ U.S).isHomeomorph.topologicalKrullDim_eq]
    exact hu
  exact (positiveCaseBounded hp lower limit hd hc.1 hm (.inl hd')).1

-- @proof bpf:commonBounds | 10213 | standard
/-- On the fixed common graph, one can dominate the difference of the two
polarizations in both directions by multiples of the two effective fibre
divisors when these have the same prime support. -/
theorem fibreBounds (D S F : Divisor X) (hs : 0 ≤ S) (hf : 0 ≤ F)
    (he : S.support = F.support) (hd : D.support ⊆ S.support) (N : ℕ) :
    ∃ b c : ℕ, N < b ∧ 0 < c ∧ 0 ≤ D + b • S ∧ D + (b+1) • S ≤ c • F := by
  have bound (A B : Divisor X) (hb : 0 ≤ B) (h : A.support ⊆ B.support) (r : ℕ) :
      ∃ m : ℕ, r < m ∧ A ≤ m • B := by
    obtain ⟨a, ha⟩ := (B.support.finite_toSet.image (fun i => A i / B i)).bddAbove
    obtain ⟨m, hm⟩ := exists_nat_gt a
    refine ⟨max (r+1) m, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), ?_⟩
    intro i
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    by_cases hi : i ∈ B.support
    · have hpos : 0 < B i := lt_of_le_of_ne (hb i) (Finsupp.mem_support_iff.mp hi).symm
      apply (div_le_iff₀ hpos).mp
      exact (ha ⟨i, hi, rfl⟩).trans (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
    · have hz := Finsupp.notMem_support_iff.mp hi
      have hz' := Finsupp.notMem_support_iff.mp (mt (@h i) hi)
      simp [hz, hz']
  obtain ⟨b, hb, hb'⟩ := bound (-D) S hs (by simpa using hd) N
  have hsub : (D + (b+1) • S).support ⊆ F.support := by
    rw [← he]
    intro i hi
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (by
      simp [Finsupp.notMem_support_iff.mp h, Finsupp.notMem_support_iff.mp (mt (@hd i) h)])
  obtain ⟨c, hc, hc'⟩ := bound _ _ hf hsub 0
  exact ⟨b, c, hb, hc, by simpa only [add_comm] using neg_le_iff_add_nonneg.mp hb', hc'⟩

theorem replaceFibreBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : Nonempty (Replacement R) := by
  obtain ⟨A,Θ,v,m,hA,hsole,hv,hlin⟩ := extractPlaceWithData hp hd h R hy
  obtain ⟨T,⟨P⟩⟩ := secondProgramAtOfFree hp (fun ht hdim hc => bigBoundaryAdjointBounded hp lower (ht.trans limit) hdim hc)
    hd h A (lt_of_lt_of_le (by decide : (0 : WithBot ℕ∞) < 2) hy)
  have hx := hsole.1.2.1.1
  have hπ := h.2.1.1
  have hq := h.2.2.2.2.2.1
  obtain ⟨G,hn,hg,hi⟩ := Patch.glueOverMarked hx hπ T (Patch.agreement T)
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple R.contraction.2.1 R.projective
  have hj := (jets hp hd h R hy H hH).2
  exact Patch.packaged P hA hsole hv hlin hπ hq G hn (glueProjective hx hπ hq hj T G hn hg) hi

-- @proof bpf:lengthBound | 10273 | hard
/-- The length theorem bounds the extracted divisor by twice the sum of the
adjoint multiplier and the product of twice the dimension with a Cartier index,
times the transformed weight, in nef order. -/
theorem replacementBound [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {R : Quotient π L} (T : Replacement R) (hd : InScope p T.T)
    (n e : ℕ) (hn : topologicalKrullDim T.T.S = n) (he : 0 < e) (hc : Cartier (e • T.L')) :
    Nef T.v ((2*(T.m+1+2*n*e)) • T.L' - T.S) := by
  have hx := T.klt.1.1
  have hl := T.nef.1
  have hs := Session4.realOfQ T.rational
  have ha := T.klt.1.2.2
  have hn' := Session4.nefIndex hp hd T.projective hn (Session4.lcOfKlt T.klt) T.nef he hc
    (fun C _ => T.nonnegative C)
  have hd' : RCartier ((2*(T.m+1+2*n*e)) • T.L' - T.S) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact Session1.realSub (Session1.realSmul hl _) hs
  refine (nefCurveCriterion T.v T.projective hx _ hd').mpr fun C hv => ?_
  have hbound := (nefCurveCriterion T.v T.projective hx _ hn'.1).mp hn' C hv
  rw [← Nat.cast_smul_eq_nsmul ℝ, linearDegree hx C _ _ _ ha hl] at hbound
  obtain ⟨q, hq, hqeq⟩ := T.adjoint
  obtain ⟨f, hf⟩ := hqeq
  have hz := degreePrincipal hx C hf
  rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hz
  have hr := Session1.realSub (Session1.realSmul hl ((T.m + 1 : ℕ) : ℝ))
    (Session1.realSmul hs (1/2))
  rw [Session1.degree_smul hx C (Session1.realSub ha hr)] at hz
  have heq := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hq.ne')
  have subdeg (A B : Divisor T.T) (hA : RCartier A) (hB : RCartier B) :
      degree C (A-B) = degree C A - degree C B := by
    simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using linearDegree hx C A B (-1) hA hB
  rw [subdeg _ _ ha hr, subdeg _ _ (Session1.realSmul hl _) (Session1.realSmul hs _),
    Session1.degree_smul hx C hl, Session1.degree_smul hx C hs] at heq
  rw [← Nat.cast_smul_eq_nsmul ℝ, subdeg _ _ (Session1.realSmul hl _) hs,
    Session1.degree_smul hx C hl]
  push_cast at heq hbound ⊢
  linarith

-- @proof bpf:multiplicity | 10279 | research
/-- Lifting curves through the selected point by multisections converts the
bound on the replacement into a positive nef margin at that point on its blowup. -/
theorem multiplicityBound [IsAlgClosed k] {R : Quotient π L} (T : Replacement R)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) (c : ℕ) (hc : 0 < c) (hn : Nef T.v (c • T.L' - T.S))
    (Z : Variety k) (g : Modification Z R.Y) (hg : BlowupOf (PointIdeal R) g.f)
    (E P : Divisor Z) (he : IdealDivisor ((PointIdeal R).comap g.f) E)
    (hr : PullsTo g R.P P) : ∃ ε : ℚ, 0 < ε ∧ Nef (g.f ≫ R.v) (P - (ε : ℝ) • E) := by
  exact Session4.pointBoundOfVertical T c hc hn g hg he hr
    (Session4.exceptionalNonpositive g (Session4.normalPointBlowup R g hg) he)

theorem bigBaseBounded [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 0 < topologicalKrullDim R.Y.S) : Big R.v R.P := by
  by_cases hdim : 2 ≤ topologicalKrullDim R.Y.S
  · obtain ⟨T⟩ := replaceFibreBounded hp lower limit hd h R hdim
    have heq := (Session4.dimensionOfModification T.b).symm.trans
      ((Session4.dimensionOfModification T.a).trans (Session4.dimensionOfModification R.a))
    have hd' : InScope p T.T := ⟨hd.1,heq.trans_lt hd.2⟩
    obtain ⟨n,hn⟩ := Session4.dimensionNatural T.T
    obtain ⟨e,he,hc⟩ := T.index
    have hbound := replacementBound hp T hd' n e hn he hc
    have hη : genericPoint R.Y.S ∉ (PointIdeal R).support := by
      change genericPoint R.Y.S ∉ ((PointIdeal R).support : Set R.Y.S)
      rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      intro hη
      have he : genericPoint R.Y.S = R.z := hη
      have hall : ({R.z} : Set R.Y.S) = Set.univ := by
        rw [← R.closed.closure_eq,← he,genericPoint_closure]
      have : Subsingleton R.Y.S := ⟨fun a b =>
        (Set.mem_singleton_iff.mp (hall ▸ Set.mem_univ a)).trans
          (Set.mem_singleton_iff.mp (hall ▸ Set.mem_univ b)).symm⟩
      exact hy.not_ge (topologicalKrullDim_zero_of_discreteTopology R.Y.S)
    obtain ⟨Z,g,hg,_⟩ := Applications.blowupModification _ hη
    obtain ⟨E,hE⟩ := Session4.idealDivisorExists _ hg.1
    obtain ⟨P,hP⟩ := Session4.pullsReal g R.contraction.2.1 R.nef.1
    obtain ⟨ε,hε,hnef⟩ := multiplicityBound T hdim _ (by positivity) hbound Z g hg E P hE hP
    exact pointMargin R hdim Z g hg E P hE hP ε hε hnef
  obtain ⟨n,hn⟩ := Session4.dimensionNatural R.Y
  rw [hn] at hy hdim
  have hn₁ : 0 < n := by exact_mod_cast hy
  have hn₂ : n < 2 := by exact_mod_cast lt_of_not_ge hdim
  exact Session4.curveBaseBig R (by rw [hn,show n = 1 by omega,Nat.cast_one])

/-! ### The absolute case and descent of the general case -/

section
open Session1
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem semiampleOfPrincipal {n : ℕ} (hn : 0 < n) (he : LinEq (n • L) 0) :
    SemiampleQ π L := by
  obtain ⟨f,hf⟩ := he
  rw [sub_zero] at hf
  refine ⟨n,hn,fun x => ⟨⊤,f,trivial,hf.1,fun P _ => hf.2 P⟩,fun V x _ => ?_⟩
  refine ⟨f⁻¹,.inr (fun P _ => ?_),inv_ne_zero hf.1,⊤,trivial,fun P _ => ?_⟩
  · simp [hf.2 P,ord,Scheme.ord_inv]
  · simp [hf.2 P,ord,Scheme.ord_inv]

theorem reducedPointBounded [Uncountable k] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (h : ReducedSetting π K Δ L) (hu : PointBase U) : SemiampleQ π L := by
  by_cases ht : NumEq π L 0
  · obtain ⟨n,hn,he⟩ := Session4.numericalUncountable hp hd h hu ht
    rw [smul_zero] at he
    exact semiampleOfPrincipal hn he
  obtain ⟨R,hy⟩ := absoluteQuotientBounded hp lower limit hd h hu ht
  obtain ⟨M,hM,he⟩ := R.desc
  exact bigQuotientBounded hp lower limit hd h R.normal R.a R.b R.contraction R.v R.projective R.comm
    R.P R.index R.nef (bigBaseBounded hp lower limit hd h R hy) M M hM he
    (relOfLin ⟨1,one_pos,by simp only [one_smul]; exact ⟨1,one_ne_zero,by simp [ord]⟩⟩)

theorem affineContractionBounded [Uncountable k] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (h : Margin π K Δ L) (hc : Contraction π) (hu : IsAffine U.S) :
    SemiampleQ π L ∧ Descent π L := by
  obtain ⟨d,hdU⟩ := Session4.dimensionNatural U
  by_cases hd0 : d = 0
  · obtain ⟨Z,v,G,D,N,hd',hZ,hr,_,hdown⟩ := Session4.reduceAffineMarginBounded hp hd h hc hu
    have hs := hdown (reducedPointBounded hp lower (hZ.trans limit) hd' hr (by rw [PointBase,hdU,hd0,Nat.cast_zero]))
    exact ⟨hs,Session4.numericalDescent h.1.1.1 h.2.1 hs⟩
  · exact positiveAffineBounded hp lower limit hd h hc hu (.inl ⟨inferInstance,by
      rw [hdU]; exact_mod_cast Nat.pos_of_ne_zero hd0⟩)

theorem marginUncountableBounded [Uncountable k] (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L) :
    SemiampleQ π L ∧ Descent π L := by
  obtain ⟨Y,f,hc,hm,_,_,hdown⟩ := Session4.globalSteinMargin hπ h
  have hs := hdown (Session4.localizeMarginBounded hd hm hc (fun hd' hW hm' hc' hu _ _ =>
    (affineContractionBounded hp lower (hW.trans limit) hd' hm' hc' hu).1))
  exact ⟨hs,Session4.numericalDescent h.1.1.1 h.2.1 hs⟩

theorem marginGeneralBounded (hp : p.Prime)
    {δ : ℕ} (lower : FacesBelow.{u} p δ) (limit : topologicalKrullDim X.S ≤ δ)
    (hd : InScope p X) (hπ : ProjectiveOver π)
    (h : Margin π K Δ L) : SemiampleQ π L ∧ Descent π L := by
  obtain ⟨Y,f,hc,hm,_,_,hdown⟩ := Session4.globalSteinMargin hπ h
  suffices hs : SemiampleQ f L from
    ⟨hdown hs,Session4.numericalDescent h.1.1.1 h.2.1 (hdown hs)⟩
  apply Session4.localizeMarginBounded hd hm hc
  intro W V g A G D hd' hW hm' hc' hu _ _
  obtain ⟨Z,v,M,E,N,hdZ,hZ,hr,_,hdown'⟩ := Session4.reduceAffineMarginBounded hp hd' hm' hc' hu
  exact hdown' (Session4.Ground.reducedBounded hp hdZ hr
    (fun hdT hT hq _ _ hM => (marginUncountableBounded hp lower (hT.trans (hZ.trans (hW.trans limit))) hdT hq hM).1))

end

/-- Strong dimension induction, simultaneous over the algebraically
closed ground fields of the chosen universe. Each use of the base
point free theorem in the floor program is in strictly smaller dimension. -/
theorem freeInDimension {p : ℕ} [InductionBound.{u} p] (hp : p.Prime) (n : ℕ) :
    ∀ {F : Type u} [Field F] [IsAlgClosed F] [CharP F p]
      {T V : Variety F}, InScope p T → topologicalKrullDim T.S = n →
      ∀ f : T.S ⟶ V.S, ProjectiveOver f → ∀ K B M,
        Margin f K B M → SemiampleQ f M ∧ Descent f M := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have lower : FacesBelow.{u} p n := by
      intro F _ _ _
      apply Face.inputsOfLower F hp
      intro T V hd hlt f hf K B M hm
      obtain ⟨m,he⟩ := Session4.dimensionNatural T
      rw [he] at hlt
      have hmn : m < n := by exact_mod_cast hlt
      exact ih m hmn hd he f hf K B M hm
    intro F _ _ _ T V hd he f hf K B M hm
    exact marginGeneralBounded hp lower he.le hd hf hm

theorem allFaces {p : ℕ} [InductionBound.{u} p] (hp : p.Prime) : FacesBelow.{u} p p := by
  intro F _ _ _
  apply Face.inputsOfLower F hp
  intro T V hd _ f hf K B M hm
  obtain ⟨n,he⟩ := Session4.dimensionNatural T
  exact freeInDimension hp n hd he f hf K B M hm

-- @proof bpf:restriction | 9682 | frontier
/-- In the rational ample-margin case, the weight is semiample on the reduced
support of any effective rational Cartier divisor equivalent over the base to
a nonnegative rational multiple of the weight minus a nef divisor. -/
theorem effectiveRestriction [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (m : ℚ) (hm : 0 ≤ m) (J A : Divisor X) (hj : QCartier J) (he : 0 ≤ J)
    (ha : QCartier A) (hn : Nef π A) (hr : QRel π J ((m : ℝ) • L - A)) :
    SemiOn π L (support J) := by
  exact effectiveRestrictionBounded hp (allFaces hp) hd.inRange.2.le hd h m hm J A hj he ha hn hr

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem reducedBig (hp : p.Prime) (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (hb : Big π L) : SemiampleQ π L := by
  exact reducedBigBounded hp (allFaces hp) hd.inRange.2.le hd h hb

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem reducedPositive [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (h : ReducedSetting π K Δ L) (hu : 0 < topologicalKrullDim U.S) : SemiampleQ π L := by
  exact reducedPositiveBounded hp (allFaces hp) hd.inRange.2.le hd h hu

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem positiveAffine (hp : p.Prime) (hd : InScope p X)
    (h : Margin π K Δ L) (hc : Contraction π) (hu : IsAffine U.S)
    (hpos : (Uncountable k ∧ 0 < topologicalKrullDim U.S) ∨ Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  exact positiveAffineBounded hp (allFaces hp) hd.inRange.2.le hd h hc hu hpos

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem marginBig (hp : p.Prime) (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L) (hb : Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  exact marginBigBounded hp (allFaces hp) hd.inRange.2.le hd hπ h hb

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem marginPositiveLarge [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π))) : SemiampleQ π L := by
  exact marginPositiveLargeBounded hp (allFaces hp) hd.inRange.2.le hd hπ h hpos

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem marginPositive (hp : p.Prime) (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π))) : SemiampleQ π L ∧ Descent π L := by
  exact marginPositiveBounded hp (allFaces hp) hd.inRange.2.le hd hπ h hpos

end

-- @proof bpf:positive | 9822 | research
/-- The base point free theorem and numerical descent hold when the image
has positive dimension or the nef weight is big over the base. -/
theorem positiveCase [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (h : Margin π K Δ L)
    (hpos : 0 < topologicalKrullDim (Set.range (⇑π)) ∨ Big π L) :
    SemiampleQ π L ∧ Descent π L := by
  exact positiveCaseBounded hp (allFaces hp) hd.inRange.2.le hd hπ h hpos

-- @proof bpf:bigquotient | 9847 | research
/-- In the rational ample-margin setting a birational diagram exhibiting
the weight as a pullback of a nef and big weight on a projective quotient
implies relative semiampleness. -/
theorem bigQuotient [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L)
    (hw : IsNormal W.S) (μ : Modification W X) (g : W.S ⟶ Y.S) (hc : Contraction g)
    (v : Y.S ⟶ U.S) (hy : ProjectiveOver v) (comm : μ.f ≫ π = g ≫ v)
    (P : Divisor Y) (hq : QCartier P) (hn : Nef v P) (hb : Big v P)
    (L' G : Divisor W) (hl : PullsTo μ L L') (hg : QPull g G P)
    (hr : QRel (g ≫ v) L' G) : SemiampleQ π L := by
  exact bigQuotientBounded hp (allFaces hp) hd.inRange.2.le hd h hw μ g hc v hy comm P hq hn hb L' G hl hg hr

-- @supports bpf:quotient
-- @proof bpf:genericWeight | 9914 | hard
/-- On the proper open the numerical descent theorem over a positive
dimensional base makes the weight rationally trivial on the generic fibre. -/
theorem genericWeight [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (R : FlatReduction π L) (M : Divisor R.W) (hm : PullsTo R.a L M) :
    GenericTrivial R.b M := by
  exact genericWeightBounded hp (allFaces hp) hd.inRange.2.le hd h hu R M hm

-- @proof bpf:quotient | 9890 | frontier
/-- A numerically nontrivial absolute weight admits a smooth projective
quotient after flattening the nef reduction. The weight descends on the
graph and there is a closed point in the flat open with no trivial curve
through it. -/
theorem absoluteQuotient [IsAlgClosed k] [Uncountable k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (hn : ¬ NumEq π L 0) :
    ∃ R : Quotient π L, 0 < topologicalKrullDim R.Y.S := by
  exact absoluteQuotientBounded hp (allFaces hp) hd.inRange.2.le hd h hu hn

-- @proof bpf:localPolarization | 10121 | hard
/-- If a relatively nef rational klt adjoint has big boundary over a
positive-dimensional base, the ample-margin case makes it semiample. -/
theorem bigBoundaryAdjoint [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hc : Contraction π) (hu : 0 < topologicalKrullDim U.S)
    (h : KltPair K Δ) (hq : QCartier (K+Δ)) (hb : Big π Δ) (hn : Nef π (K+Δ)) :
    SemiampleQ π (K+Δ) := by
  exact bigBoundaryAdjointBounded hp (allFaces hp) hd.inRange.2.le hd hc hu h hq hb hn

-- @proof bpf:replace | 10172 | frontier
/-- The two local programs over the positive-dimensional quotient and the
jet estimates produce a projective replacement of the selected fibre. The
weight pulls back unchanged and the new adjoint is nonnegative on its zero face. -/
theorem replaceFibre [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) : Nonempty (Replacement R) := by
  exact replaceFibreBounded hp (allFaces hp) hd.inRange.2.le hd h R hy

-- @proof bpf:bigBase | 10299 | research
/-- The descended nef weight on a positive-dimensional quotient is big.
In dimension at least two the point blowup gives a strictly positive bound
for its top self-intersection. -/
theorem bigBase [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 0 < topologicalKrullDim R.Y.S) : Big R.v R.P := by
  exact bigBaseBounded hp (allFaces hp) hd.inRange.2.le hd h R hy

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem reducedPoint [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (h : ReducedSetting π K Δ L) (hu : PointBase U) : SemiampleQ π L := by
  exact reducedPointBounded hp (allFaces hp) hd.inRange.2.le hd h hu

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem affineContraction [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (h : Margin π K Δ L) (hc : Contraction π) (hu : IsAffine U.S) :
    SemiampleQ π L ∧ Descent π L := by
  exact affineContractionBounded hp (allFaces hp) hd.inRange.2.le hd h hc hu

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem marginUncountable [Uncountable k] (hp : p.Prime) (hd : InScope p X)
    (hπ : ProjectiveOver π) (h : Margin π K Δ L) :
    SemiampleQ π L ∧ Descent π L := by
  exact marginUncountableBounded hp (allFaces hp) hd.inRange.2.le hd hπ h

end

section
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem marginGeneral (hp : p.Prime) (hd : InScope p X) (hπ : ProjectiveOver π)
    (h : Margin π K Δ L) : SemiampleQ π L ∧ Descent π L := by
  exact marginGeneralBounded hp (allFaces hp) hd.inRange.2.le hd hπ h

end

-- @supports bpf:replace
-- @proof bpf:firstModel | 10100 | research
/-- In the range of the replacement construction the quotient dimension
supplies the missing non-genericity condition for the first program. -/
theorem firstModel [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {R : Quotient π L} (A : LocalStart R) (hd : InScope p A.X₁)
    (hy : 0 < topologicalKrullDim R.Y.S) :
    ∃ (φ : BirationalContraction (A.extract.f ≫ A.f)) (S : Prime φ.Y) (D : Divisor φ.Y),
      QFactorial φ.Y ∧ Contraction φ.ρ ∧ TransformsTo φ A.S.divisor S.divisor ∧
      Negative φ A.adjoint D ∧ QLin D (-(1/2 : ℝ) • S.divisor) ∧ S.locus = φ.ρ ⁻¹' {A.z} ∧
      Nef φ.ρ (-S.divisor) ∧ SemiampleQ φ.ρ (-S.divisor) :=
  firstModelOfPositive hp (fun hdim hc => bigBoundaryAdjoint hp hdim hc) A hd hy

/-- Keep track of the canonical and boundary summands when passing to
the Stein base for the second program. -/
theorem firstProgramBase [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {R : Quotient π L} (A : LocalStart R) (hd : InScope p X)
    (hy : 0 < topologicalKrullDim R.Y.S) :
    ∃ (M : LoweredModel A) (T : Variety k) (r : M.φ.Y.S ⟶ T.S)
        (g : Modification T A.U) (D : Divisor T),
      Contraction r ∧ r ≫ g.f = M.φ.ρ ∧ (∀ y, y ≠ A.z → IsoAt g.f y) ∧
      0 ≤ D ∧ QCartier D ∧ Ample g.f (-D) ∧ Restricts r D M.S.divisor ∧
      support D = g.f ⁻¹' {A.z} := by
  obtain ⟨M⟩ := loweredModelOfPositive hp (fun hdim hc => bigBoundaryAdjoint hp hdim hc)
    A (A.inRange hd) hy
  exact ⟨M,verticalStein A M.φ.ρ M.contraction M.φ.normal M.S M.fibre M.semi⟩

-- @supports bpf:replace
-- @proof bpf:secondProgram | 10139 | research
/-- The second effective program constructs the ample model for the
auxiliary polarization over the first Stein target. Its punctured open
is the original punctured model with the old polarization. -/
theorem secondProgram [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (R : Quotient π L)
    (hy : 2 ≤ topologicalKrullDim R.Y.S) :
    ∃ A : LocalStart R, Nonempty (LocalReplacement A) := by
  obtain ⟨A⟩ := extractPlace hp hd h R hy
  obtain ⟨T,_⟩ := secondProgramAtOfFree hp (fun _ hdim hc => bigBoundaryAdjoint hp hdim hc)
    hd h A (lt_of_lt_of_le (by decide : (0 : WithBot ℕ∞) < 2) hy)
  exact ⟨A,⟨T⟩⟩

section
open Session1
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem numericalPoint (hp : p.Prime) (hd : InScope p X)
    (h : ReducedSetting π K Δ L) (hu : PointBase U) (hz : NumEq π L 0) : QLin L 0 := by
  obtain ⟨_,hc,_,hk,_,hl,hn,ha⟩ := h
  have hm : Margin π K Δ L := ⟨hk,hl,hn,1,one_pos,by
    rw [one_smul]; exact ⟨Session5.nefOfAmple ha,_,ha,le_rfl⟩⟩
  obtain ⟨P,_,m,G,hpos,hG,t,ht⟩ := (marginGeneral hp hd hc.1 hm).2 hc hz
  have hzP : P = 0 := by
    ext Q
    have : Subsingleton U.S := Session4.pointSubsingleton hu
    have h := Q.property
    rw [Subsingleton.elim Q.val (genericPoint U.S),
      show Order.coheight (genericPoint U.S) = 0 from Order.coheight_top _] at h
    contradiction
  rw [hzP,smul_zero] at hG
  obtain ⟨s,hs⟩ := Session1.restrict_principal hc.2.1 hG
  refine ⟨m,hpos,t*s,mul_ne_zero ht.1 hs.1,fun Q => ?_⟩
  have ht' := ht.2 Q
  have hs' := hs.2 Q
  unfold ord at ht' hs'
  rw [smul_zero,sub_zero,ord,Scheme.ord_mul ht.1 hs.1,Int.cast_add,← ht',← hs',
    Finsupp.sub_apply,sub_add_cancel]

end

-- @proof bpf:main | 9376 | frontier
/-- For a projective klt pair with effective real boundary, a rational Cartier
nef divisor is relatively semiample when some positive multiple minus the adjoint
is nef and big. If numerically trivial on a contraction, it descends up to a multiple. -/
theorem relativeBasePointFree [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (K Δ L : Divisor X) (h : Margin π K Δ L) : SemiampleQ π L ∧ Descent π L := by
  exact marginGeneral hp hd hπ h

-- @supports bpf:face
-- @proof bpf:faceStein | 9611 | research
/-- At a nef endpoint a suitable Cartier-index correction of the adjoint
has a Stein contraction. The weight is semiample over that contraction. -/
theorem faceStein [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (M C : Divisor X)
    (h : FaceConditions π K Δ M C) (ha : HasAmplePart π Δ)
    (hn : NefOnZero π M (K+Δ)) :
    ∃ (c : ℕ) (Y : Variety k) (f : X.S ⟶ Y.S), Stein π (K+Δ+c • M) f ∧ SemiampleQ f M := by
  exact Face.steinWithBPF hp hd (fun f hf B L hm =>
    (relativeBasePointFree hp hd f hf K B L hm).1) h ha hn


-- @proof bpf:numerical | 9874 | research
/-- In the absolute case a numerically trivial nef weight with ample adjoint
margin is rationally linearly trivial. -/
theorem numericalCase [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (hnum : NumEq π L 0) : QLin L 0 := by
  exact numericalPoint hp hd h hu hnum

/-! ### Connectedness and gluing -/

end BCHM.BPF

namespace BCHM
variable {k : Type u} [Field k] {X Y : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
include alg ch hp hr

-- @proof step:divisorial | 10358 | hard
/-- A divisorial rank-one contraction of a Q-factorial klt or dlt pair loses
exactly one prime and has Q-factorial target. -/
theorem divisorialTarget (K B : Divisor X) (h : Dlt K B) (hf : QFactorial X)
    (a : Modification X Y) (ha : Contraction a.f) (hrank : RankOne a.f)
    (hn : Ample a.f (-(K+B))) (hs : ¬ Small a) :
    QFactorial Y ∧ ∃! P, Exceptional a P := by
  exact divisorialTargetOfLower hp hr (d := p) (fun hr _ => BPF.relativeBasePointFree hp hr) hr.inRange.2 K B h hf a ha hrank hn hs

variable {U : Variety k} {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
include hπ

-- @proof step:contraction | 10339 | research
/-- Every negative ray of a klt or Q-factorial dlt pair has a rank-one
contraction over the base. Real Cartier divisors of degree zero descend,
and rational ones descend after clearing denominators. -/
theorem contractAndDescend (K B : Divisor X) (h : KltPair K B ∨ (QFactorial X ∧ Dlt K B))
    (α : CurveClass X) (he : Extremal π α) (hn : α (K+B) < 0) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), ContractsRay π f α ∧ Ample f (-(K+B)) ∧
      ∀ D, RCartier D → α D = 0 → Descent f D := by
  exact contractAndDescendOfLower hp hr hπ (d := p) (fun hr _ => BPF.relativeBasePointFree hp hr) hr.inRange.2 K B h α he hn

end BCHM

namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y Z U V W : Variety k}
variable {S T B : Scheme.{u}}
variable {π : X.S ⟶ U.S} {K Δ L : Divisor X}

/-- Specialize the dimension-indexed step theorem to the available range. -/
theorem Face.stepInputs (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) : Face.StepInputs p k p :=
  Face.stepInputsOfLower k hp (fun hr _ => BPF.relativeBasePointFree hp hr)

-- @supports conn:ample bpf:faceConnected
-- @proof conn:splitEndpoint | 10473 | research
/-- A split floor with intersecting images persists to a nef endpoint or
a Mori endpoint. In the latter case there are disjoint floor primes, one
ample and one finite over its image in the Mori base. -/
theorem splitEndpoint [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hx : QFactorial X) (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : HasAmplePart π Δ)
    (C : Divisor X) (he : 0 ≤ C) (hr : QCartier C) (hs : support C = FloorLocus Δ)
    (hl : QRel π (K+Δ) (-C)) (F G : Set X.S)
    (hfg : SplitSupport π F G) (hf : F ∪ G = FloorLocus Δ) :
    ∃ (Y : Variety k) (v : Y.S ⟶ U.S) (K' B : Divisor Y),
      QFactorial Y ∧ Contraction v ∧ Dlt K' B ∧ RationalDiv B ∧
      ((∃ E : Divisor Y, 0 ≤ E ∧ QCartier E ∧ Nef v (-E) ∧ ¬ ConnectedOver v (support E)) ∨
       ∃ (T : Variety k) (r : Y.S ⟶ T.S) (P Q : Prime Y),
        Contraction r ∧ RankOne r ∧ Ample r (-(K'+B)) ∧
        topologicalKrullDim T.S < topologicalKrullDim Y.S ∧ B P = 1 ∧ B Q = 1 ∧
        Ample r P.divisor ∧ Disjoint P.locus Q.locus ∧
        ∀ y : T.S, (Q.locus ∩ r ⁻¹' {y}).Finite) := by
  exact splitEndpointFromSteps hp (Face.stepInputs k hp) hd hd.inRange.2 hx hc hu h hq ha C he hr hs hl F G hfg hf

section
open Session5
variable [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem noSplitFactorial (hp : p.Prime) (hd : InScope p X)
    (hx : QFactorial X) (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : Ample π (-(K+Δ)))
    (F G : Set X.S) (hsplit : SplitSupport π F G) (hfg : F ∪ G = FloorLocus Δ) :
    False := by
  exact noSplitFactorialFromSteps hp (Face.stepInputs k hp) hd hd.inRange.2 hx hc hu h hq ha F G hsplit hfg

/-- The affine negative pair excludes a closed separation with intersecting
images. The pullback of its Cartier floor gives the same separation on the
small factorial model. -/
theorem noSplitAffine (hp : p.Prime) (hd : InScope p X)
    (hc : Contraction π) (hu : IsAffine U.S)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hf : QCartier (Floor Δ))
    (ha : Ample π (-(K+Δ))) (F G : Set X.S) (hsplit : SplitSupport π F G)
    (hfg : F ∪ G = FloorLocus Δ) : False := by
  exact noSplitAffineFromSteps hp (Face.stepInputs k hp) hd hd.inRange.2 hc hu h hq hf ha F G hsplit hfg

end

-- @proof conn:ample | 10377 | frontier
/-- For a rational dlt pair on a projective contraction with ample negative
adjoint and rational Cartier floor, every nonempty geometric fibre of the
floor is connected. -/
theorem connectedFloor [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hc : Contraction π) (h : Dlt K Δ) (hq : RationalDiv Δ)
    (hf : QCartier (Floor Δ)) (ha : Ample π (-(K+Δ))) :
    ConnectedOver π (FloorLocus Δ) := by
  exact connectedFloorFromSteps hp (Face.stepInputs k hp) hd hd.inRange.2 hc h hq hf ha

/-- Contraction, descent, connectedness and generation in the full range.
The inductive uses on normalized components take their own smaller bound. -/
theorem Face.inputs (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) : Face.Inputs p k p :=
  Face.inputsOfLower k hp (fun hr _ => BPF.relativeBasePointFree hp hr)


-- @supports bpf:restriction
-- @proof bpf:addCentre | 9787 | research
/-- Semiampleness on the union of earlier centres extends to the next
centre by adjunction, connected-fibre descent and gluing after powers. -/
theorem addCentre [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {J : Divisor X} (hd : InScope p X) (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hs : SemiOn π L (T.before (T.level E))) :
    SemiOn π L (T.before (T.level E) ∪ T.w.f '' E.locus) := by
  exact addCentreFromInputs hp (Face.inputs k hp) hd hd.inRange.2.le m h T E he hv hs

-- @supports conn:glue bpf:addCentre
-- @proof conn:oneComponent | 10511 | hard
/-- Lowering all other unit coefficients gives semiampleness on each
individual floor prime by normalized adjunction and power descent. -/
theorem oneComponent [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hx : QFactorial X) (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hn : Nef π L)
    (hc : QCartier L) (ha : Ample π (L-(K+Δ))) (P : Prime X) (hp' : Δ P = 1) :
    SemiOn π L P.locus := by
  exact oneComponentFromLowerDimension hp
    (fun _ hr hf hm => (relativeBasePointFree hp hr _ hf _ _ _ hm).1)
    hd hx hπ h hn hc ha P hp'

-- @supports bpf:face
-- @proof bpf:faceConnected | 9638 | research
/-- Over the Stein target of the semiample weight the adjoint is the
negative of the effective remainder up to base terms. The floor then
has connected geometric fibres over this target. -/
theorem faceConnected [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (M C : Divisor X) (h : FaceConditions π K Δ M C)
    (ha : HasAmplePart π Δ) (g : X.S ⟶ Y.S) (hs : Stein π M g) :
    ConnectedOver g (FloorLocus Δ) := by
  exact faceConnectedFromSteps hp (Face.stepInputs k hp) hd hd.inRange.2 h ha g hs

-- @proof bpf:face | 9508 | frontier
/-- In the lower-dimensional dlt zero-face program, if the adjoint equals
a nef weight minus an effective rational Cartier divisor supported exactly
on the floor, semiampleness of the weight there extends to the whole variety.
The floor has connected geometric fibres over the resulting Stein base. -/
theorem zeroFace [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π)
    (K Δ M C : Divisor X) (h : Dlt K Δ) (hq : RationalDiv Δ)
    (hf : QCartier (Floor Δ)) (ha : HasAmplePart π Δ)
    (hm : QCartier M) (hn : Nef π M) (hc : QCartier C) (he : 0 ≤ C)
    (hs : support C = FloorLocus Δ) (hr : QRel π (K+Δ) (M-C))
    (hgen : SemiOn π M (FloorLocus Δ)) :
    SemiampleQ π M ∧ ∃ (Y : Variety k) (g : X.S ⟶ Y.S),
      Stein π M g ∧ ConnectedOver g (FloorLocus Δ) := by
  have valid : FaceConditions π K Δ M C :=
    ⟨hπ,h,hq,hf,hm,hn,hc,he,hs,hr,hgen⟩
  have hsemi := Face.semiample hp (Face.inputs k hp) hd hd.inRange.2 valid ha
  obtain ⟨Y,g,hg⟩ := Face.steinOfSemi h.1.2.1.1 hπ hm hsemi
  exact ⟨hsemi,Y,g,hg,faceConnected hp hd M C valid ha g hg⟩

-- @supports conn:glue
-- @proof conn:unionStep | 10520 | hard
/-- After descending powers on the reduced overlap, Serre extension on
the Stein target and a further power on nilpotents glue generators on a
union of floor primes to those on one additional component. -/
theorem unionStep [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hx : QFactorial X) (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hn : Nef π L)
    (hc : QCartier L) (ha : Ample π (L-(K+Δ))) (P : Prime X) (hp' : Δ P = 1)
    (E : Finset (Prime X)) (he : ∀ Q ∈ E, Δ Q = 1)
    (hs : SemiOn π L (⋃ Q ∈ E, Q.locus)) : SemiOn π L (P.locus ∪ ⋃ Q ∈ E, Q.locus) := by
  exact unionStepFromInputs hp (Face.inputs k hp) hd hd.inRange.2.le hx hπ h hq hn hc ha P hp' E he hs

-- @proof conn:glue | 10500 | research
/-- On a rationally factorial rational dlt pair with nef weight and ample
adjoint margin, the weight is semiample on every reduced union of selected
floor components. -/
theorem glueFloor [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hl : QCartier L)
    (hn : Nef π L) (ha : Ample π (L-(K+Δ)))
    (F : Finset (Prime X)) (hf : ∀ E ∈ F, Δ E = 1) :
    SemiOn π L (⋃ E ∈ F, E.locus) := by
  induction F using Finset.induction_on with
  | empty => simpa using semiOnEmpty (π := π) h.1.2.1.1 hl
  | @insert P F _ ih =>
    have he : ∀ Q ∈ F, Δ Q = 1 := fun Q hQ => hf Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.set_biUnion_insert]
    exact unionStep hp hd hx hπ h hq hn hl ha P (hf P (Finset.mem_insert_self _ _)) F he (ih he)

-- @proof conn:perturb | 10558 | hard
/-- A small rational perturbation on the same support preserves exactly
the union of primes with crepant boundary coefficient at least one and
makes all these coefficients strictly greater than one. -/
theorem strictThresholds [IsAlgClosed k] (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (a : Modification W X) (hr : Resolves a B)
    (K' B' : Divisor W) (hK : IsCanonical K') (hpush : PushesTo a K' K)
    (h : PullsTo a (K+B) (K'+B')) :
    ∃ (D : Divisor X) (G : Divisor W), RationalDiv D ∧ 0 ≤ D ∧ D.support = B.support ∧
      PullsTo a (K+D) (K'+G) ∧ ∀ E, (1 ≤ B' E ↔ 1 < G E) ∧ G E ≠ 1 := by
  exact Session4.strictPerturbation hx hk B he a hr.1 K' B' hK hpush h

-- @proof conn:backward | 10611 | standard
/-- Connected geometric fibres descend backwards across a step whenever
both marked unions have the same image and the old marked union has
connected geometric fibres over that image. -/
theorem connectedBackward (g : X.S ⟶ Y.S) (h : Z.S ⟶ Y.S) (v : Y.S ⟶ U.S)
    (hg : ProjectiveOver g) (hh : ProjectiveOver h)
    (F : Set X.S) (G : Set Z.S) (hf : IsClosed F) (hg' : IsClosed G)
    (he : g '' F = h '' G) (hc : ConnectedOver g F) (hn : ConnectedOver (h ≫ v) G) :
    ConnectedOver (g ≫ v) F := by
  exact ConnectedOver.backward (isProper_of_isProjectiveMorphism _ hg.1) hf he hc hn

end BCHM.BPF


namespace BCHM.BPF
variable {k : Type u} [Field k] {X W : Variety k} {K : Divisor X}

-- @proof conn:bir | 10541 | research
/-- For a log resolution over a rationally factorial klt variety, the union
of all primes of crepant coefficient at least one has connected nonempty
geometric fibres. The crepant boundary need not be effective or bounded above. -/
theorem birationalConnectedness [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (a : Modification W X) (hr : Resolves a B)
    (K' B' : Divisor W) (hK : IsCanonical K') (hpush : PushesTo a K' K)
    (h : PullsTo a (K+B) (K'+B')) : ConnectedOver a.f (NonKltSet B') := by
  obtain ⟨S,control,heq⟩ :=
    Session4.Marked.prepare hp hx hk B he a hr K' B' hK hpush h
  apply heq.mp
  refine Session4.Marked.terminate hp hd hk.1.1 hx ?_ ?_ ?_ S control
  · exact fun T hc hq he hn => antiNefSupport T.s.pair.1.2.1.1 hc _ hq he hn
  · intro s t u w hr hs
    exact (divisorialTarget hp hr s.K s.B s.pair s.fac w.f w.cf w.rank w.neg hs).1
  · intro s t u w hr G hdlt hq hf ha
    exact connectedFloor hp hr w.cf hdlt hq hf ha

end BCHM.BPF
end
end
