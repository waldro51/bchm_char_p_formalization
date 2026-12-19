module

public import BCHM.Session1.SystemsThrough
import BCHM.Induction
import BCHM.Session1.CriticalFloorFlip
import BCHM.Session4.ExDimension

/-!
# Horizontal coefficients, simultaneous shifts and leading systems

Apply the lower-dimensional results of SystemsThrough with the program
available up to the dimension of the systems in question. The proof
inside the simultaneous induction uses SystemsThrough directly.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z W : Variety k}
attribute [local instance] Variety.scalars

section
variable {p l n m : ℕ} {M : Fin n → Mark X} {K B : Divisor X} {w : Fin m → Fin n → ℚ}

-- @supports sys:completion
-- @proof sys:restr | 2797 | research
/-- Extraction of a common exceptional place followed by normalized
adjunction gives lc systems one dimension lower. Their relative classes
are the prescribed normalized orders times the ample negative adjoint. -/
theorem restrictComputingRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (hd : topologicalKrullDim X.S = l) (hm : 0 < m)
    (h : RationalPair K B) (hf : Fractions B (K+B) (fun i => (M i).G))
    (R : ComputingRows K B M w) :
    ∃ (Y Z : Variety k) (π : Y.S ⟶ Z.S) (J Θ : Divisor Y) (T : Fin n → Mark Y),
      topologicalKrullDim Y.S + 1 = l ∧ topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      Contraction π ∧ LC J Θ ∧ RationalDiv Θ ∧ QCartier (J+Θ) ∧ Ample π (-(J+Θ)) ∧
      Fractions Θ (J+Θ) (fun i => (T i).G) ∧
      (∀ i, QRel π (T i).G (((R.v i / R.δ : ℚ) : ℝ) • (-(J+Θ)))) ∧
      ∀ j, TestSystems J Θ T (fun i => (w j i : ℝ)) false :=
  restrictComputingRowsOfThrough hp hr (byDimension p l hp hr) hd hm h hf R

-- @supports sys:denominators sys:main
-- @proof sys:completion | 2822 | research
/-- One fixed incidence multiplier converts the restricted systems at a
common exceptional place to ordinary marks on a relative lc completion.
All rows descend with their weights divided by the same multiplier. -/
theorem completeComputingRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (hd : topologicalKrullDim X.S = l) (hm : 0 < m)
    (h : RationalPair K B) (hf : Fractions B (K+B) (fun i => (M i).G))
    (R : ComputingRows K B M w) (N : ℕ) (hn : l*(l+1)*(2*l+1) < N)
    (hw : ∀ j i, w j i ≤ 2*(l : ℚ)+1) :
    ∃ (Y Z : Variety k) (π : Y.S ⟶ Z.S) (J Θ : Divisor Y) (D : Fin n → Divisor Y),
      topologicalKrullDim Y.S = l ∧ topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      Contraction π ∧ LC J Θ ∧ RationalDiv Θ ∧ QCartier (J+Θ) ∧ Ample π (-(J+Θ)) ∧
      Fractions Θ (J+Θ) D ∧
      (∀ i, 0 ≤ D i ∧ QCartier (D i) ∧
        QRel π (D i) ((((N : ℚ)*R.v i / R.δ : ℚ) : ℝ) • (-(J+Θ)))) ∧
      ∀ j, Completion π J (Θ + ∑ i, ((w j i : ℝ)/N) • D i) :=
  completeComputingRowsOfThrough hp hr (byDimension p l hp hr) hd hm h hf R N hn hw

-- @supports sys:denominators
-- @proof sys:ordinaryPrefix | 2892 | hard
/-- A positive normalized system prefix containing a noninteger entry
gives an ordinary divisor prefix in the same dimension with scaled values
and inversely scaled weights. -/
theorem ordinaryPrefix (hp : p.Prime) (hr : max 5 l < p) (hl : 0 < l)
    (ls : ℕ → ℚ) (a : ℕ → ℕ → ℚ) (ht : Triangular ls a) (hpos : ∀ i, 0 < ls i)
    (h : SystemRows.{u} p l m ls a) (hi : ∃ i < m, ¬ ∃ z : ℤ, ls i = z)
    (N : ℕ) (hn : l*(l+1)*(2*l+1) < N) :
    DivisorRows.{u} p l m (fun i => N*ls i) (fun i j => a i j / N) :=
  ordinaryPrefixOfThrough hp hr (byDimension p l hp hr) hl ls a ht hpos h hi N hn

end

-- @proof coeff:special | 1980 | research
/-- After shrinking a positive dimensional base, a Fano type contraction with
rational lc completion admits a model unchanged away from a smooth base divisor.
Its inverse image is supported on one relatively rationally trivial prime and adding
that prime to the horizontal transform preserves log canonicity. -/
theorem singleVerticalPrime [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ Z.S) (K C : Divisor X) (hr : InRange p X)
    (hbase : 0 < topologicalKrullDim Z.S) (hrel : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    (hf : Contraction π) (hq : QFactorial X) (hft : FanoType π)
    (hc : Completion π K C) : SingleVertical π C := by
  obtain ⟨d,hd⟩ := Session4.dimensionNatural X
  have hdp : d < p := Nat.cast_lt.mp (hd.symm.trans_lt hr.2)
  exact singleVerticalPrimeOfThrough hp π K C hr
    (byDimension p d hp (max_lt hr.1 hdp)) hd.le hbase hrel hf hq hft hc

section
variable {p d : ℕ}

-- @supports coeff:main
-- @proof coeff:rankReduction | 1948 | research
/-- Assuming horizontal finiteness in lower dimension, a strictly increasing
sequence of horizontal coefficients of completions reduces after passage to
a subsequence to absolute rank-one klt completions. -/
theorem reduceToRankOne (hp : p.Prime) (hr : max 5 (d+1) < p)
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hd : DCC I) (v : ℕ → ℚ) (hm : StrictMono v)
    (hv : ∀ i, HorizontalValue.{u} p (d+1) I (v i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ i, AbsoluteValueAtRankOne.{u} p (d+1) I (v (a i)) :=
  reduceToRankOneOfThrough hp hr (byDimension p (d+1) hp hr) ih I hd v hm hv

-- @supports coeff:main
-- @proof coeff:noUnitLimit | 2231 | research
/-- Rank-one klt completion coefficients cannot approach one from below.
The induction hypothesis is imposed only on completions of lower dimension. -/
theorem noUnitLimit (hp : p.Prime) (hr : max 5 (d+1) < p)
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hd : DCC I) (v : ℕ → ℚ)
    (hv : ∀ i, AbsoluteValueAtRankOne.{u} p (d+1) I (v i)) :
    ¬ Tendsto v atTop (𝓝 1) :=
  noUnitLimitOfThrough hp hr (byDimension p (d+1) hp hr) ih I hd v hv

end

-- @proof coeff:index | 2054 | frontier
/-- At fixed characteristic and dimension the positive primitive Weil degree of
the anticanonical divisor is uniformly bounded for rank one Fanos with a bare
discrepancy margin and a klt completion in the given rational DCC set. -/
theorem boundedIndex (p j : ℕ) (hp : p.Prime) (hr : max 5 j < p)
    (I : Set ℚ) (hI : DCC I) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
      (π : X.S ⟶ Z.S) (K B : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ),
      topologicalKrullDim X.S = j → RankOneCompletion π K B I →
      (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) →
      PrimitiveDegree π w → w (-K) ≤ M :=
  boundedIndexOfThrough p j hp hr (byDimension p j hp hr) I hI ε hε

-- @proof coeff:alpha | 2061 | research
/-- Rank one Fanos with a bare discrepancy margin and klt completions in a fixed rational DCC set have a
uniform positive lc margin for every effective rational anticanonical representative. -/
theorem uniformAlpha (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (I : Set ℚ) (hI : DCC I) (ε : ℝ) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K B D : Divisor X), topologicalKrullDim X.S ≤ d →
        RankOneCompletion π K B I →
        (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
          (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) → 0 ≤ D → RationalDiv D → QRel π D (-K) →
        LC K (α • D) :=
  uniformAlphaOfThrough p d hp hr (byDimension p d hp hr) I hI ε hε

-- @proof coeff:main | 1828 | frontier
/-- At a fixed prime, lc rationally trivial completions in bounded dimension have only
finitely many horizontal coefficients in a given rational DCC set. -/
theorem horizontalCoefficients (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (I : Set ℚ) (hI : DCC I) :
    ∃ J : Set ℚ, J.Finite ∧ J ⊆ I ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        Contraction π → Completion π K B → Coefficients B I →
        ∀ P : Prime X, Horizontal π P → B P ≠ 0 → ∃ b ∈ J, B P = (b : ℝ) :=
  horizontalCoefficientsOfThrough p d hp hr (byDimension p d hp hr) I hI

-- @proof coeff:gap | 1925 | research
/-- The gap from one for lc thresholds of DCC boundaries is uniform on
rationally factorial klt varieties in the dimension range of the coefficient theorem. -/
theorem localGap (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (I : Set ℚ) (hI : DCC I) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
        (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        QFactorial X → KltPair K 0 → Coefficients B I →
        LC K ((1 - g) • B) → LC K B :=
  localGapOfThrough p d hp hr (byDimension p d hp hr) I hI

/-- For arbitrary mixtures of curve fibres and absolute rank one klt
outputs, the denominator problem either has a solution or descends one
dimension without changing a single row. -/
theorem terminalDivisorReduction (p d : ℕ) (hp : p.Prime) (hr : max 5 (d+1) < p)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 < ls i)
    (ht : Triangular ls e)
    (h : ∀ n, ∃ m ≥ n, Marked.TerminalRows.{u} p (d+1) m ls e) :
    CommonDenominator ls ∨ ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e :=
  terminalDivisorReductionOfThrough p d hp hr (byDimension p (d+1) hp hr) ls e hpos ht h

-- @proof coeff:denominators | 2358 | frontier
/-- Suppose arbitrarily long prefixes of one normalized triangular rational array are
realized on lc contractions by rational Cartier marks, with a positive representative
on the generic fibre and all simultaneous fractional bounds. The positive column
values then have a single common denominator. -/
theorem divisorDenominators (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 < ls i)
    (htri : Triangular ls e) (h : ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e) :
    CommonDenominator ls :=
  divisorDenominatorsOfThrough p d hp hr (byDimension p d hp hr) ls e hpos htri h

-- @proof sys:main | 2538 | frontier
/-- In dimension l, finite systems satisfying the fractional bounds on rational
klt pairs have ACC for finite thresholds against nondecreasing positive background
weights, provided each background is klt. -/
theorem systemThresholdACC (p l n : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p)
    (w : ℕ → Fin n → ℝ) (hw : ∀ j i, 0 < w j i)
    (hm : ∀ i, Monotone (fun j => w j i)) (t : ℕ → ℝ)
    (ht : ∀ j, SystemThreshold.{u} p l (w j) (t j)) : ¬StrictMono t :=
  systemThresholdACCOfThrough p l n hp hl hr (byDimension p l hp hr) w hw hm t ht

-- @proof sys:denominators | 2554 | frontier
/-- When arbitrarily long prefixes of one normalized triangular rational array
are realized by lc system rows with a simultaneous prime, all normalized orders
have one common denominator. Zero orders are allowed by deleting their columns. -/
theorem systemDenominators (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 ≤ ls i)
    (htri : Triangular ls e) (h : ∀ n, ∃ m ≥ n, SystemRows.{u} p l m ls e) :
    CommonDenominator ls :=
  systemDenominatorsOfThrough p l hp hl hr (byDimension p l hp hr) ls e hpos htri h

-- @proof sys:chartDenominators | 2957 | hard
/-- A normalized triangular array admitting leading charts of unbounded prefix
length has a common denominator, even if the charts and ideals vary. -/
theorem chartDenominators (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (htri : Triangular ls e)
    (h : ∀ n, ∃ m ≥ n, ChartPrefix.{u} p l m ls e) : CommonDenominator ls :=
  chartDenominatorsOfThrough p l hp hl hr (byDimension p l hp hr) ls e htri h

-- @proof sys:point | 3077 | standard
/-- In the point ideal specialization the first value is the reciprocal of
the initial threshold. Normalized rows with fixed positive weights on the
individual functions force a common denominator for their values. -/
theorem pointDenominators (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p)
    (c e v : ℕ → ℚ) (hc : ∀ i, 0 < c i) (he : ∀ j, 0 < e j)
    (hn : ∀ i, c i / c 0 + ∑ j ∈ Finset.range i, e j * v j = 1)
    (h : ∀ n, ∃ m ≥ n, ChartPrefix.{u} p l m
      (fun j => if j = 0 then (c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then c i else e (j-1))) :
    CommonDenominator v :=
  pointDenominatorsOfThrough p l hp hl hr (byDimension p l hp hr) c e v hc he hn h

/-- Ordinary thresholds in any total dimension strictly below the
characteristic reduce to the corresponding result for linear systems. -/
theorem divisorThresholdACCBelowCharacteristic (p d n : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (w : ℕ → Fin n → ℝ) (hw : ∀ j i, 0 < w j i)
    (hm : ∀ i, Monotone (fun j => w j i)) (t : ℕ → ℝ)
    (ht : ∀ j, DivisorThreshold.{u} p d (w j) (t j)) : ¬StrictMono t := by
  obtain ⟨l,a,hl,hld,ha,h⟩ := OrdinaryMarks.fixDimension hw ht
  exact fun hs => systemThresholdACC.{u} p l n hp hl
    ((max_le_max le_rfl hld).trans_lt hr) (w ∘ a) (fun j => hw (a j))
    (fun i => (hm i).comp ha.monotone) (t ∘ a) h (hs.comp ha)

/-- An increasing ordinary threshold sequence in the given range would
force failure of the marked floor construction in the single boundary
dimension equal to the characteristic. -/
theorem divisorThresholdObstruction (p d n : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (w : ℕ → Fin n → ℝ) (hw : ∀ j i, 0 < w j i)
    (hm : ∀ i, Monotone (fun j => w j i)) (t : ℕ → ℝ)
    (ht : ∀ j, DivisorThreshold.{u} p (d+1) (w j) (t j))
    (hs : StrictMono t) : p = d+1 ∧ OrdinaryMarks.FloorFailure.{u} p := by
  obtain ⟨l,a,hl,hld,ha,h⟩ := OrdinaryMarks.fixRows hw ht
  have he : l = p := by
    by_contra hne
    have hr' : max 5 l < p := by omega
    exact systemThresholdACC.{u} p l n hp hl hr' (w ∘ a) (fun j => hw (a j))
      (fun i => (hm i).comp ha.monotone) (t ∘ a) (fun i => (h i).toSystem) (hs.comp ha)
  subst l
  have hpd : p = d+1 := by omega
  exact ⟨hpd,OrdinaryMarks.obstruction hp hpd (finiteHorizontalOfThrough.{u} p d hp hr (byDimension p d hp hr))
    (a := w ∘ a) (fun j => hw (a j)) (fun i => (hm i).comp ha.monotone)
    (hs.comp ha) h⟩

-- @proof coeff:threshold | 2254 | research
/-- In dimension at most d + 1 ordinary rational marks satisfying simultaneous
fractional bounds cannot have strictly increasing finite thresholds, even with
nondecreasing positive background weights and varying ground fields. -/
theorem divisorThresholdACC (p d n : ℕ) (hp : p.Prime) (hr : max 5 d < p)
    (w : ℕ → Fin n → ℝ) (hw : ∀ j, ∀ i, 0 < w j i)
    (hm : ∀ i, Monotone (fun j => w j i)) (t : ℕ → ℝ)
    (ht : ∀ j, DivisorThreshold.{u} p (d+1) (w j) (t j)) : ¬StrictMono t := by
  intro hs
  have h := (divisorThresholdObstruction.{u} p d n hp hr w hw hm t ht hs).2
  exact OrdinaryMarks.noFloorFailure.{u} hp (le_max_left 5 d |>.trans_lt hr)
    (fun k _ _ _ X => Session4.primeFloorFlipInput_through_char hp X) h

open Incidence in
-- @proof sys:incidence | 2624 | research
/-- On the affine line over an lc pair of dimension at most l − 1, a
single list of effective rational marks tests both strict and weak
inequalities for every weight in the box from zero to 2l + 1, after
division by N. The smooth projection pulls back B as a Weil divisor.
This agrees with proper restriction when B is real Cartier. -/
theorem incidenceReplacement [IsAlgClosed k] {p l m : ℕ} [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (N : ℕ) (hN : l*(l+1)*(2*l+1) < N)
    (hd : topologicalKrullDim X.S + 1 ≤ l) (K B : Divisor X)
    (h : LC K B) (hb : RationalDiv B) (hq : QCartier (K+B))
    (M : Fin m → Mark X) (hf : Fractions B (K+B) (fun i => (M i).G)) :
    Function.Surjective (proj X) ∧ Smooth (proj X) ∧
    topologicalKrullDim (line X).S = topologicalKrullDim X.S + 1 ∧
    ∃ J : Fin m → Divisor (line X),
      LC (pullLinear K) (pullLinear B) ∧ RationalDiv (pullLinear B) ∧
      QCartier (pullLinear K + pullLinear B) ∧
      (RCartier B → ProperRestriction (proj X) B (pullLinear B)) ∧
      (∀ i, 0 ≤ J i ∧ QCartier (J i)) ∧ Fractions (pullLinear B) (pullLinear K + pullLinear B) J ∧
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2*(l : ℝ) + 1) →
        (TestSystems K B M w false ↔ LC (pullLinear K) (pullLinear B + ∑ i, (w i / N) • J i)) ∧
        (TestSystems K B M w true ↔ KltPair (pullLinear K) (pullLinear B + ∑ i, (w i / N) • J i)) :=
  ⟨(lineSurjective X).surj, lineSmooth X, lineDim X,
    affineReplacement (M := M) hp ((le_max_right 5 l).trans_lt hr) hN hd h hb hq hf⟩

end BCHM.Bounded
end
end
