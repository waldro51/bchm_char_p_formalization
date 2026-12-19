module

public import BCHM.Session5.MovStage
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Concavity on curves detected on a common refinement of three moving models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

theorem VeryGeneral.forallNat (R : ℕ → X.S → Prop) (h : ∀ i, VeryGeneral X (R i)) :
    VeryGeneral X fun x => ∀ i, R i x := by
  choose B hb he using h
  refine ⟨fun i => B i.unpair.1 i.unpair.2,fun i => hb _ _,fun x hx hu i => he _ _ hx ?_⟩
  intro j
  simpa only [Nat.unpair_pair] using hu (Nat.pair i j)

theorem VeryGeneral.ofOpenCurve (R : Curve X → Prop) (O : X.S.Opens)
    (ho : (O : Set X.S).Nonempty)
    (h : ∀ C : Curve X, C.f (genericPoint C.T.S) ∈ O → R C) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → R C := by
  refine ⟨fun _ => (O : Set X.S)ᶜ, fun _ => ⟨O.isOpen.isClosed_compl, ?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := ho
    exact fun e => e.ge (Set.mem_univ x) hx
  · rintro _ _ hx C ⟨x,rfl⟩
    exact h C (((genericPoint_specializes x).map C.f.continuous).mem_open
      O.isOpen (not_not.mp (hx 0)))

theorem veryGeneralDegree [IsAlgClosed k] (hπ : ProjectiveOver π) (G : Polarized π) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical π →
      ∃ d, GraphDegree G C d ∧ 0 ≤ d := by
  have := isProper_of_isProjectiveMorphism G.a.f G.a.projective.1
  obtain ⟨O,ho,hi⟩ := isoOpenOfBirational G.a.f G.a.birational
  exact VeryGeneral.ofOpenCurve _ O ho fun C hc hv => graphHasDegree hπ G C hv O hc

namespace ComparisonStage
variable {t : ℝ} {T : PositivePart P t} {G : Polarized ζ} {a : Modification W X}

theorem upperOpen [IsAlgClosed k] (hw : IsNormal W.S) (R : ComparisonStage T G a)
    {s : ℝ} {T' : PositivePart P s} {G' : Polarized ζ} (R' : ComparisonStage T' G' a) :
    ∃ O : W.S.Opens, (O : Set W.S).Nonempty ∧ ∀ A : Curve W, A.f (genericPoint A.T.S) ∈ O →
      degree A R.part ≤ degree A R'.part + (t-s) * degree A R'.H := by
  obtain ⟨O,ho,h⟩ := degreeComparisonOpen hw R.realPart
    (realAdd R'.realD (realSmul R'.realH t)) (bound hw R R')
  refine ⟨O,ho,fun A ha => (h A ha).trans_eq ?_⟩
  rw [part,linearDegree hw A _ _ t R'.realD R'.realH,
    linearDegree hw A _ _ s R'.realD R'.realH]
  ring

theorem slopeOpen [IsAlgClosed k] (hw : IsNormal W.S) (R : ComparisonStage T G a) :
    ∃ O : W.S.Opens, (O : Set W.S).Nonempty ∧ ∀ A : Curve W, A.f (genericPoint A.T.S) ∈ O →
      A.Vertical ((a.f ≫ P.f) ≫ ζ) → 0 ≤ degree A R.H := by
  obtain ⟨H,hH,hc,-⟩ := pullbackExists P.normal hw a P.H P.nefH.1
  obtain ⟨O,ho,h⟩ := degreeComparisonOpen hw hc R.realH
    (polarizationComparison P T a R.b hw R.c R.over hH R.pulls.2)
  have hp : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 P.projective.1,
    by rw [Category.assoc,P.projective.2,a.projective.2]⟩
  have hn := nefAlong a P.normal hw (a.f ≫ π) hp π P.projective (𝟙 U.S)
    (Category.comp_id _) P.nefH hH
  refine ⟨O,ho,fun A ha hv => le_trans ?_ (h A ha)⟩
  rw [Category.assoc,P.comp] at hv
  exact (nefCurveCriterion _ hp hw _ hc).mp hn A hv

end ComparisonStage

private theorem unscaleSlope (x y s t h r : ℝ) (hr : 0 < r)
    (he : r * x ≤ r * y + (t-s)*h) : x ≤ y + (t-s)*(h/r) := by
  apply le_of_mul_le_mul_left _ hr
  refine he.trans_eq ?_
  field_simp

/-- On each triple the middle model gives a common upper supporting line,
of nonnegative slope, at the other two parameters. The finite cover may
depend on the triple, and its degree cancels from both inequalities. -/
theorem curveSupportingLine [IsAlgClosed k] (S : MovingSequence P) (i j l : ℕ) :
    VeryGeneral Z fun z => ∀ C : Curve Z, Meets C z → C.Vertical ζ →
      ∀ x y w : ℝ, GraphDegree (S.G i) C x → GraphDegree (S.G j) C y →
        GraphDegree (S.G l) C w → ∃ h : ℝ, 0 ≤ h ∧
          x ≤ y + (S.t i - S.t j) * h ∧ w ≤ y + (S.t l - S.t j) * h := by
  obtain ⟨W,a,hw,⟨R⟩,⟨R'⟩,⟨R''⟩⟩ := ComparisonStage.triple S i j l
  obtain ⟨O,ho,hO⟩ := ComparisonStage.upperOpen hw R R'
  obtain ⟨V,hv,hV⟩ := ComparisonStage.upperOpen hw R'' R'
  obtain ⟨B,hb,hB⟩ := ComparisonStage.slopeOpen hw R'
  have hp : ProjectiveOver (a.f ≫ P.f) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 P.contraction.1.1,
      by rw [Category.assoc,P.contraction.1.2,a.projective.2]⟩
  have hs : Function.Surjective (a.f ≫ P.f) := P.contraction.2.2.1.comp (Resolution.surjective a)
  have hne : ((O ⊓ V ⊓ B : W.S.Opens) : Set W.S).Nonempty :=
    nonempty_preirreducible_inter (O ⊓ V).isOpen B.isOpen
      (nonempty_preirreducible_inter O.isOpen V.isOpen ho hv) hb
  obtain ⟨U,hu,hU⟩ := curvesOverOpen hp hs (O ⊓ V ⊓ B) hne ζ
  apply VeryGeneral.ofOpenCurve _ U hu
  intro C hC hc x y w hx hy hw'
  obtain ⟨A,g,hg,hs',he,ha,⟨⟨ho,hv⟩,hb⟩⟩ := hU C hc hC
  obtain ⟨d,e,hd,hg',hd'⟩ := coverDegree g hs'
  have hi := hO A ho
  have hl := hV A hv
  have hj := ComparisonStage.eval hw R' A C he hs' d e hg' hd' hy
  rw [ComparisonStage.eval hw R A C he hs' d e hg' hd' hx,hj] at hi
  rw [ComparisonStage.eval hw R'' A C he hs' d e hg' hd' hw',hj] at hl
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  exact ⟨degree A R'.H / d,div_nonneg (hB A hb ha) hd0.le,
    unscaleSlope _ _ _ _ _ _ hd0 hi, unscaleSlope _ _ _ _ _ _ hd0 hl⟩

/-- Nonnegative values, a supporting line on each triple, and parameters
tending to zero suffice. In particular this step requires no positivity
of a chosen limiting representative on the curve. -/
theorem monotoneOfSupportingLines (d t : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : ∀ i, 0 < t i) (ht' : Antitone t) (h0 : Tendsto t atTop (𝓝 0))
    (h : ∀ i j l, ∃ s : ℝ, 0 ≤ s ∧
      d i ≤ d j + (t i-t j)*s ∧ d l ≤ d j + (t l-t j)*s) :
    Antitone d ∧ Monotone (fun i => d i / t i) := by
  constructor
  · intro i j hij
    obtain ⟨s,hs,he,-⟩ := h j i i
    exact he.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (ht' hij)) hs))
  · intro i j hij
    apply (div_le_div_iff₀ (ht i) (ht j)).mpr
    have he : ∀ᶠ l in atTop, d i * (t j-t l) ≤ d j * (t i-t l) := by
      filter_upwards [eventually_ge_atTop j] with l hjl
      obtain ⟨s,-,h₁,h₂⟩ := h i j l
      have ha := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (ht' hjl))
      have hb := mul_le_mul_of_nonneg_right ((hd l).trans h₂) (sub_nonneg.mpr (ht' hij))
      linarith only [ha,hb]
    have hi := (tendsto_const_nhds (x := t j) |>.sub h0).const_mul (d i)
    have hj := (tendsto_const_nhds (x := t i) |>.sub h0).const_mul (d j)
    simpa only [sub_zero] using le_of_tendsto_of_tendsto hi hj he

end BCHM.NV
