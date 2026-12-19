module

public import BCHM.Types.Systems
public import BCHM.Types.Induction
import BCHM.Session1.SystemsCurve
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsMissing
import BCHM.Session1.SystemsVolume
import BCHM.Session1.SystemsIncidenceRows
public import BCHM.Bounded
public import BCHM.Session1.SystemsOrders
public import BCHM.Session1.SystemsWeights
public import BCHM.Session1.SystemsTwists
public import BCHM.Session1.SystemsResolution
public import BCHM.Session1.SystemsHorizontal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Supporting statements for horizontal coefficients and finite systems

The coefficient induction separates the generic-curve, rank-one and
specialization cases. For systems the incidence degree is fixed before
the sequence of finite prefixes is chosen.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z W : Variety k} {p d l n m : ℕ}
attribute [local instance] Variety.scalars

def HorizontalValue (p d : ℕ) (I : Set ℚ) (v : ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (π : X.S ⟶ Z.S) (K B : Divisor X) (P : Prime X),
    topologicalKrullDim X.S ≤ d ∧ Contraction π ∧ Completion π K B ∧
    Coefficients B I ∧ Horizontal π P ∧ 0 < v ∧ B P = v

def AbsoluteValueAtRankOne (p j : ℕ) (I : Set ℚ) (v : ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (π : X.S ⟶ Z.S) (K B : Divisor X) (P : Prime X),
    topologicalKrullDim X.S = j ∧ RankOneCompletion π K B I ∧ 0 < v ∧ B P = v

-- @supports coeff:main
-- @proof coeff:genericCurve | 1881 | hard
/-- On a contraction of relative dimension one with a positive horizontal
coefficient, the horizontal coefficients counted with positive integral
degrees sum to two, including over an imperfect generic field. -/
theorem curveWeights [IsAlgClosed k] (π : X.S ⟶ Z.S) (hf : Contraction π)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + 1)
    (K B : Divisor X) (hc : Completion π K B) (P : Prime X)
    (hp : Horizontal π P) (hb : 0 < B P) :
    ∃ w : Prime X → ℕ, (∀ Q ∈ B.support, 0 < w Q ↔ Horizontal π Q) ∧
      ∑ Q ∈ B.support, (w Q : ℝ) * B Q = 2 := by
  exact genericCurveWeights π hf hd K B hc P hp hb

-- @supports coeff:index
-- @proof coeff:volume | 2097 | hard
/-- A common log canonical margin for all effective rational anticanonical
representatives bounds anticanonical volume by the smooth point jet count. -/
theorem alphaVolume [IsAlgClosed k] (π : X.S ⟶ Z.S) (I : Set ℚ)
    (K B : Divisor X) (h : RankOneCompletion π K B I)
    (hd : topologicalKrullDim X.S = d) (hdp : 0 < d)
    (α : ℝ) (ha : 0 < α)
    (hc : ∀ D, 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (α • D)) :
    ∃ v : ℝ, Volume (-K) d v ∧ v ≤ ((d : ℝ)/α)^d := by
  exact anticanonicalVolume π I K B h hd hdp α ha hc

-- @supports coeff:index
-- @proof coeff:missingPrime | 2120 | hard
/-- A missing original prime has log discrepancy zero for the reduced SNC
marking if its crepant discrepancy is at most one, the crepant coefficients
are below one and the prime is exceptional on the marked model. -/
theorem missingPrime [IsAlgClosed k] (a : Modification W X) (hw : IsNormal W.S)
    (E : Prime W) (hex : Order.coheight (a.f E.val) ≠ 1)
    (K B S : Divisor X) (hs : ∀ x, SNCAt S x) (hr : ∀ P, S P = 0 ∨ S P = 1)
    (hb : ∀ P, B P ≠ 0 → S P = 1 ∧ B P < 1)
    (δ : ℝ) (he : LogDiscrepancy a K B E δ) (hd : δ ≤ 1) :
    LogDiscrepancy a K S E 0 := by
  exact exceptionalMarking a hw E hex K B S hs hr hb δ he hd

/-- Clearing denominators in any finite rational family. -/
theorem finiteDenominator {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ r : ι → ℤ, ∀ i, (N : ℚ) * x i = r i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos (fun i _ => (x i).den_pos), ?_⟩
  have hd (i : ι) : (x i).den ∣ ∏ j, (x j).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose d hd using hd
  refine ⟨fun i => d i * (x i).num, fun i => ?_⟩
  have h := (div_eq_iff (by exact_mod_cast (x i).den_ne_zero :
    ((x i).den : ℚ) ≠ 0)).mp (x i).num_div_den
  rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, h]
  ring

-- @supports coeff:index
-- @proof coeff:rowFunctional | 2184 | hard
/-- If the anticanonical column is independent of the exceptional columns
over the rationals, an integral combination of rows kills the latter and
takes a strictly positive value on the former. -/
theorem integralFunctional (A : Fin m → Fin (n+1) → ℤ)
    (hi : ¬ ∃ c : Fin n → ℚ, ∀ i, (A i 0 : ℚ) = ∑ j, c j * A i j.succ) :
    ∃ r : Fin m → ℤ, 0 < ∑ i, r i * A i 0 ∧
      ∀ j : Fin n, ∑ i, r i * A i j.succ = 0 := by
  let col := fun j : Fin (n+1) => fun i : Fin m => (A i j : ℚ)
  let V := Submodule.span ℚ (Set.range (fun j : Fin n => col j.succ))
  have hne : V.mkQ (col 0) ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
    apply hi
    refine ⟨c, fun i => ?_⟩
    simpa only [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun hc i).symm
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  let L := φ.comp V.mkQ
  let b := Pi.basisFun ℚ (Fin m)
  obtain ⟨N, hN, r, hr⟩ := finiteDenominator (fun i => L (b i))
  have eval (j : Fin (n+1)) : ((∑ i, r i * A i j : ℤ) : ℚ) = N * L (col j) := by
    have hx : ∑ i, col j i • b i = col j := by
      simpa only [b, Pi.basisFun_repr] using b.sum_repr (col j)
    rw [← hx, map_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, ← hr]
    change (N : ℚ) * L (b i) * A i j = N * ((A i j : ℚ) * L (b i))
    ring
  refine ⟨r, ?_, fun j => ?_⟩
  · have hp : (0 : ℚ) < ((∑ i, r i * A i 0 : ℤ) : ℚ) := by
      rw [eval, show L (col 0) = 1 from hφ, mul_one]
      exact_mod_cast hN
    exact_mod_cast hp
  · have hz : V.mkQ (col j.succ) = 0 :=
      (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span ⟨j, rfl⟩)
    have he := eval j.succ
    rw [show L (col j.succ) = 0 from by change φ _ = 0; rw [hz, map_zero], mul_zero] at he
    exact_mod_cast he

-- @supports coeff:index
-- @proof coeff:matrixBound | 2190 | standard
/-- A finite set of integral intersection matrices gives a common bound
for all positive indices whose primitive column differs from the scaled
first column only by exceptional columns. -/
theorem matrixIndexBound (M : Set (Fin m → Fin (n+1) → ℤ)) (hf : M.Finite)
    (hi : ∀ A ∈ M, ¬ ∃ c : Fin n → ℚ, ∀ i, (A i 0 : ℚ) = ∑ j, c j * A i j.succ) :
    ∃ N : ℕ, ∀ A ∈ M, ∀ (q : ℕ) (x : Fin m → ℤ) (z : Fin n → ℚ), 0 < q →
      (∀ i, (q : ℚ) * x i = (A i 0 : ℚ) + ∑ j, z j * A i j.succ) → q ≤ N := by
  choose r hr hr' using fun A : M => integralFunctional A.val (hi A.val A.property)
  let f := fun A : M => ∑ i, r A i * A.val i 0
  let _ := hf.fintype
  refine ⟨∑ A : M, (f A).toNat, fun A hA q x z hq hx => ?_⟩
  let B : M := ⟨A, hA⟩
  let t := ∑ i, r B i * x i
  have hqt : (q : ℤ) * t = f B := by
    have he : (q : ℚ) * (t : ℚ) = (f B : ℚ) := by
      dsimp only [t, f]
      push_cast
      rw [Finset.mul_sum]
      have hterm (i : Fin m) :
          (q : ℚ) * ((r B i : ℚ) * x i) =
            (r B i : ℚ) * A i 0 + ∑ j, z j * ((r B i : ℚ) * A i j.succ) := by
        rw [mul_left_comm, hx, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => z j *
        ((r B i : ℚ) * A i j.succ))]
      have hz (j : Fin n) : ∑ i, (r B i : ℚ) * A i j.succ = 0 := by
        exact_mod_cast hr' B j
      simp_rw [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    exact_mod_cast he
  have hpos : (0 : ℤ) < (q : ℤ) * t := hqt.symm ▸ hr B
  have ht : 0 < t := pos_of_mul_pos_right hpos (by positivity)
  have hqf : (q : ℤ) ≤ f B := hqt ▸ le_mul_of_one_le_right (by positivity) (by omega)
  exact le_trans (show q ≤ (f B).toNat by omega)
    (Finset.single_le_sum (f := fun C => (f C).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B))

-- @supports coeff:main
-- @proof coeff:roundedPair | 2222 | standard
/-- In rank one, shifting the first coefficient to one and decreasing the
second by the corresponding proportional amount preserves the weighted
degree. For two sufficiently late coefficients this keeps the second
positive, below one and tending to one. -/
theorem roundTwo (a b v : ℕ → ℚ) (ha : ∀ i, a i < 1) (hb : ∀ i, b i < 1)
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hta : Tendsto a atTop (𝓝 1))
    (htb : Tendsto b atTop (𝓝 1)) :
    let c := fun i => b i - v i * (1-a i)
    Tendsto c atTop (𝓝 1) ∧ (∀ᶠ i in atTop, 0 < c i ∧ c i < 1) ∧
      ∀ i, a i * v i + b i = v i + c i := by
  let c := fun i => b i - v i * (1 - a i)
  have hlt (i : ℕ) : c i < b i :=
    sub_lt_self _ (mul_pos (hv i).1 (sub_pos.mpr (ha i)))
  have hc : Tendsto c atTop (𝓝 1) := by
    have hlow : Tendsto (fun i => b i - (1 - a i)) atTop (𝓝 1) := by
      simpa using htb.sub (tendsto_const_nhds (x := (1 : ℚ)) |>.sub hta)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow htb ?_ (fun i => (hlt i).le)
    exact fun i => sub_le_sub_left (mul_le_of_le_one_left (sub_nonneg.mpr (ha i).le) (hv i).2) _
  refine ⟨hc, ?_, fun i => by ring⟩
  filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℚ) < 1 by decide))] with i hi
  exact ⟨hi, (hlt i).trans (hb i)⟩

/-! ## Cyclic fractional subgroups and triangular systems -/

/-- The gap to one divides any nonnegative shift. A positive remainder
would give a negative shift with fractional part larger than the bound. -/
private theorem gap_divides {b x : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hx : 0 ≤ x)
    (h : ∀ n : ℕ, Int.fract (-(n : ℝ)*b - x) ≤ b) :
    ∃ n : ℕ, x = n * (1 - b) := by
  let n := ⌊x / (1-b)⌋₊
  have hd : 0 < 1 - b := sub_pos.mpr hb'
  have hle : (n : ℝ) * (1-b) ≤ x :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
  have hlt : x < ((n : ℝ)+1) * (1-b) :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨n, hle.eq_or_lt.elim Eq.symm fun hpos => ?_⟩
  let y := x - (n : ℝ) * (1-b)
  have hy : 0 < y := sub_pos.mpr hpos
  have hy' : y < 1-b := by dsimp [y]; linarith
  have hf : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.le, by linarith⟩
  have hnb := h n
  rw [show -(n : ℝ)*b - x = -y - ((n : ℤ) : ℝ) by dsimp [y]; push_cast; ring,
    Int.fract_sub_intCast, Int.fract_neg (hf.symm ▸ hy.ne' : Int.fract y ≠ 0), hf] at hnb
  linarith

private theorem fractionalGap {K B : Divisor X} {D : Fin n → Divisor X}
    (hk : IntegralDiv K) (h : Fractions B (K+B) D) (P : Prime X) (hp : B P < 1) :
    ∃ r : ℕ, 0 < r ∧ B P = 1 - 1/(r : ℝ) ∧ ∀ i, ∃ z : ℤ, D i P * r = z := by
  obtain ⟨a, ha⟩ := hk P
  have hb : 0 ≤ B P := by simpa using h 0 0 P
  have bound (m : ℕ) (z : Fin n → ℤ) :
      Int.fract (-(m : ℝ) * B P + (∑ i, z i • D i) P) ≤ B P := by
    have hh := h (-(m : ℤ)) z P
    rw [Finsupp.add_apply, Finsupp.smul_apply, zsmul_eq_mul, Finsupp.add_apply, ha] at hh
    rw [Int.cast_neg, Int.cast_natCast] at hh
    rw [show -(m : ℝ) * ((a : ℝ) + B P) + (∑ i, z i • D i) P =
        ((-(m : ℤ) * a : ℤ) : ℝ) + (-(m : ℝ)* B P + (∑ i, z i • D i) P) by
          push_cast; ring, Int.fract_intCast_add] at hh
    exact hh
  obtain ⟨r, hr⟩ := gap_divides hb hp (show (0 : ℝ) ≤ 1 by norm_num) (fun m => by
    simpa using bound m 0)
  have hr' : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hr
  have heq : (1-B P)*r = 1 := (mul_comm _ _).trans hr.symm
  refine ⟨r, hr', ?_, fun i => ?_⟩
  · rw [← (eq_div_iff (by positivity : (r : ℝ) ≠ 0)).mpr heq, sub_sub_cancel]
  have hi (m : ℕ) : Int.fract (-(m : ℝ)*B P - Int.fract (D i P)) ≤ B P := by
    rw [show -(m : ℝ)*B P - Int.fract (D i P) =
        -(m : ℝ)*B P - D i P + (⌊D i P⌋ : ℝ) by rw [Int.fract]; ring,
      Int.fract_add_intCast]
    simpa [sub_eq_add_neg] using bound m (fun j => if i = j then -1 else 0)
  obtain ⟨s, hs⟩ := gap_divides hb hp (Int.fract_nonneg _) hi
  refine ⟨⌊D i P⌋ * r + s, ?_⟩
  push_cast
  have hs' : Int.fract (D i P) * r = s := by rw [hs, mul_assoc, heq, mul_one]
  rw [Int.fract, sub_mul, sub_eq_iff_eq_add'] at hs'
  exact hs'

-- @supports coeff:threshold coeff:denominators sys:main sys:denominators
-- @proof coeff:cyclic | 2275 | standard
/-- At a prime of coefficient below one the fractional inequalities force
coefficient 1 − 1/r and all nonnegative mark coefficients in (1/r)ℕ. -/
theorem cyclicFractions (K B : Divisor X) (hk : IntegralDiv K) (hb : RationalDiv B)
    (D : Fin n → Divisor X) (hd : ∀ i, QCartier (D i) ∧ 0 ≤ D i)
    (h : Fractions B (K+B) D) (P : Prime X) (hp : B P < 1) :
    ∃ r : ℕ, 0 < r ∧ B P = 1 - 1/(r : ℝ) ∧
      ∀ i, ∃ m : ℕ, D i P = (m : ℝ)/r := by
  obtain ⟨r, hr, hb', hv⟩ := fractionalGap hk h P hp
  refine ⟨r, hr, hb', fun i => ?_⟩
  obtain ⟨z, hz⟩ := hv i
  have hz' : 0 ≤ z := by
    have hp' : 0 ≤ D i P := (hd i).2 P
    exact_mod_cast (show (0 : ℝ) ≤ z by rw [← hz]; exact mul_nonneg hp' (by positivity))
  refine ⟨z.toNat, (eq_div_iff (by positivity : (r : ℝ) ≠ 0)).mpr ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hz').symm

private theorem rowWeights_normalized {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
    (ht : Triangular ls e) (i : Fin m) :
    ∑ j, rowWeights e i j * (ls j.val : ℝ) = 1 := by
  have hr : ∑ j ∈ Finset.range (i.val + 1), (e i.val j : ℝ) * (ls j : ℝ) = 1 := by
    exact_mod_cast ht.2.2 i.val
  rw [← hr]
  simp only [rowWeights, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro j hj
    have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨⟨j, lt_of_le_of_lt hji i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact hji

-- @supports coeff:denominators sys:denominators
-- @proof coeff:triangleUnique | 2395 | standard
/-- A normalized triangular list with positive diagonal determines the
column values uniquely on every prefix. -/
theorem triangularUnique (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (ht : Triangular ls e)
    (v : Fin m → ℝ) (hv : ∀ i : Fin m, ∑ j, rowWeights e i j * v j = 1) :
    ∀ i, v i = (ls i.val : ℝ) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs : ∑ j, rowWeights e i j * v j = ∑ j, rowWeights e i j * (ls j.val : ℝ) :=
      (hv i).trans (rowWeights_normalized ht i).symm
    have he : rowWeights e i i * v i = rowWeights e i i * (ls i.val : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j : Fin m => rowWeights e i j * (ls j.val : ℝ))
          (Finset.mem_univ i)] at hs
      apply add_right_cancel
      refine hs.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_))
      by_cases hji : j ≤ i
      · rw [ih j (lt_of_le_of_ne hji (Finset.mem_erase.mp hj).1)]
      · simp [rowWeights, hji]
    apply mul_left_cancel₀ _ he
    simp only [rowWeights, le_refl, ite_true]
    exact_mod_cast (ht.2.1 i.val).ne'

-- @supports coeff:denominators
-- @proof coeff:weil | 2401 | hard
/-- When an integer clears the marked coefficients, Bézout applied to the
finite list of rational multiples produces a representative of one denominator
unit with that same clearing integer. -/
theorem weilDenominator (π : X.S ⟶ Z.S) (L : Divisor X) (R : Fin m → Divisor X)
    (ls : Fin m → ℚ) (h : ∀ i, QRel π (R i) ((ls i : ℝ) • L))
    (M N : ℕ) (hm : IntegralDiv (M • L)) (hr : ∀ i, IntegralDiv (M • R i))
    (hn : 0 < N) (hz : ∃ (a : ℤ) (b : Fin m → ℤ),
      1/(N : ℚ) = (a : ℚ) + ∑ i, (b i : ℚ)*ls i) :
    ∃ D : Divisor X, IntegralDiv (M • D) ∧ QRel π L (N • D) := by
  obtain ⟨a, b, hab⟩ := hz
  let D := a • L + ∑ i, b i • R i
  refine ⟨D, ?_, ?_⟩
  · intro P
    obtain ⟨s, hs⟩ := hm P
    choose t ht using fun i => hr i P
    refine ⟨a*s + ∑ i, b i * t i, ?_⟩
    unfold D
    rw [smul_add, Finset.smul_sum, Finsupp.add_apply, Finsupp.finsetSum_apply]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, ← hs, ← ht, Finsupp.smul_apply,
      zsmul_eq_mul, nsmul_eq_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · have hh : ∑ i, b i • (R i - (ls i : ℝ) • L) ∈ rationalTwists π :=
      (rationalTwists π).sum_mem fun i _ => (rationalTwists π).zsmul_mem (h i) (b i)
    have heq : L - N • D = -(N • ∑ i, b i • (R i - (ls i : ℝ) • L)) := by
      have he : 1/(N : ℝ) = (a : ℝ) + ∑ i, (b i : ℝ)*(ls i : ℝ) := by
        have he := congrArg (fun q : ℚ => (q : ℝ)) hab
        simpa using he
      have hmul := (div_eq_iff (by positivity : (N : ℝ) ≠ 0)).mp he
      ext P
      simp only [D, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.add_apply,
        Finsupp.finsetSum_apply, zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
      linear_combination L P * hmul
    change L - N • D ∈ rationalTwists π
    rw [heq]
    exact (rationalTwists π).neg_mem ((rationalTwists π).nsmul_mem hh N)

-- @supports coeff:denominators
-- @proof coeff:averagePlace | 2443 | hard
/-- A zero discrepancy for the average of lc rows forces equality on each
row. The triangular equations then recover all normalized orders. -/
theorem averageOrders [IsAlgClosed k] (K B : Divisor X) (h : KltPair K B)
    (R : Fin m → Divisor X) (hr : ∀ i, QCartier (R i))
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (ht : Triangular ls e)
    (hm : 0 < m) (hc : ∀ i, LC K (B + row e i R))
    (a : Modification W X) (hw : IsNormal W.S) (E : Prime W)
    (he : LogDiscrepancy a K (B + (m : ℝ)⁻¹ • ∑ i, row e i R) E 0) :
    ∃ δ : ℝ, 0 < δ ∧ LogDiscrepancy a K B E δ ∧
      ∀ i, PullbackCoeff a (R i) E ((ls i.val : ℝ)*δ) := by
  obtain ⟨δ, hδ, hd⟩ := discPositive h hw a E
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℝ, ∀ i, PullbackCoeff a (R i) E (v i) :=
    Classical.axiomOfChoice fun i =>
      (pullbackCoeffUnique h.1.1 hw a E _ (qCartierReal (hr i))).exists
  let s := fun i : Fin m => ∑ j, rowWeights e i j * v j
  have hs (i : Fin m) : PullbackCoeff a (row e i R) E (s i) := by
    have heq : row e i R = ∑ j, rowWeights e i j • R j := by
      simp [row, rowWeights, ite_smul]
    rw [heq]
    exact coeffSum _ fun j => coeffSmul (hv j) _
  have hle (i) : s i ≤ δ := by
    obtain ⟨d, hd', hd0⟩ := (hc i).2.2 W hw a E
    rw [discUnique (hc i).2.1 hw hd' (discSub hd (hs i))] at hd0
    exact sub_nonneg.mp hd0
  have ha := coeffSmul (coeffSum Finset.univ hs) (m : ℝ)⁻¹
  have hcart : RCartier (K + (B + (m : ℝ)⁻¹ • ∑ i, row e i R)) := by
    rw [← add_assoc]
    refine Session1.realAdd h.1.2.2 (Session1.realSmul (Session1.realSum _ _ ?_) _)
    intro i
    have hrow := (hc i).2.1.2.2
    rw [← add_assoc] at hrow
    simpa using Session1.realSub hrow h.1.2.2
  have hzero := discUnique ⟨h.1.1, h.1.2.1, hcart⟩ hw (discSub hd ha) he
  have heq : ∑ i, s i = ∑ _i : Fin m, δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_eq_zero.mp hzero, ← mul_assoc, mul_inv_cancel₀ (by positivity : (m : ℝ) ≠ 0), one_mul]
  have ht' (i) : s i = δ :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp heq i (Finset.mem_univ _)
  have hn (i : Fin m) : ∑ j, rowWeights e i j * (v j / δ) = 1 := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact (div_eq_iff hδ.ne').mpr ((ht' i).trans (one_mul δ).symm)
  refine ⟨δ, hδ, hd, fun i => ?_⟩
  rw [← (div_eq_iff hδ.ne').mp (triangularUnique ls e ht (fun j => v j / δ) hn i)]
  exact hv i


/-! ## Computing primes, ordinary completions and their weights -/

-- @supports sys:main sys:bound sys:chart
-- @proof sys:finiteTest | 2535 | research
/-- There is a single smooth model with a finite list of divisors testing
all nonnegative system weights for both log canonicity and klt. -/
theorem finiteSystemTest [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (K B : Divisor X) (h : RationalPair K B) (M : Fin n → Mark X) :
    ∃ (Y : Variety k) (a : Modification Y X) (S : Finset (Prime Y)),
      Smooth Y.toSpec ∧ ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∀ strict : Bool,
        TestSystems K B M w strict ↔
          ∀ E ∈ S, ∃ (δ : ℝ) (v : Fin n → ℝ),
            LogDiscrepancy a K B E δ ∧ (∀ i, MarkOrder a E (M i) (v i)) ∧
            if strict then ∑ i, w i * v i < δ else ∑ i, w i * v i ≤ δ := by
  obtain ⟨R⟩ := resolveSystems hp h M
  obtain ⟨S, ht⟩ := R.test h
  exact ⟨R.Y, R.a, S, R.smooth, fun w _ => ht w⟩

/-- Fix the discrepancy and all orders once for each prime of the finite
test, so that changing weights only changes the linear inequalities. -/
theorem thresholdEquations [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : RationalPair K B) {M : Fin (n+1) → Mark X}
    {w : Fin n → ℝ} (h0 : TestSystems K B M (Fin.cons 0 w) true) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → ℚ) (v : ι → Fin (n+1) → ℚ),
      (∀ i j, 0 ≤ v i j) ∧
      ∀ b : Fin n → ℝ, (∀ j, 0 ≤ b j) → ∀ x : ℝ, 0 ≤ x →
        (TestSystems K B M (Fin.cons x b) false ↔
          ∀ i, x * (v i 0 : ℝ) + ∑ j, b j * v i j.succ ≤ d i) := by
  obtain ⟨Y, a, S, hy, hs⟩ := finiteSystemTest hp K B h M
  have hY : IsNormal Y.S := isNormal_of_isRegular _ (isRegular_of_smooth_over_field Y.toSpec)
  have hex (E : S) : ∃ (d : ℚ) (v : Fin (n+1) → ℚ),
      LogDiscrepancy a K B E.val d ∧ ∀ i, MarkOrder a E.val (M i) (v i) := by
    obtain ⟨δ, z, hd, hz, _⟩ := h0 Y hY a E.val
    obtain ⟨d, rfl⟩ := rationalDisc h hY hd
    choose v hv using fun i => (hz i).rational h.1.1.1 hY
    exact ⟨d, v, hd, fun i => (hv i) ▸ hz i⟩
  choose d v hd hv using hex
  refine ⟨S, inferInstance, d, v, fun i j => Rat.cast_nonneg.mp ((hv i j).nonneg h.1.1.1 hY),
    fun b hb x hx => ?_⟩
  have hw : ∀ i, 0 ≤ (Fin.cons x b : Fin (n+1) → ℝ) i := by
    intro i
    cases i using Fin.cases
    · simpa using hx
    · rename_i j
      simpa using hb j
  rw [hs _ hw false]
  constructor
  · intro H i
    obtain ⟨δ, z, hδ, hz, H'⟩ := H i.val i.property
    have heq : z = fun j => (v i j : ℝ) :=
      funext fun j => (hz j).unique h.1.1.1 hY (hv i j)
    rw [heq, discUnique h.1.1 hY hδ (hd i)] at H'
    simpa [Fin.sum_univ_succ] using H'
  · intro H E he
    let i : S := ⟨E, he⟩
    exact ⟨d i, fun j => (v i j : ℝ), hd i, hv i, by simpa [Fin.sum_univ_succ] using H i⟩

-- @supports sys:main sys:denominators
-- @proof sys:sourcePrime | 2846 | hard
/-- For a prime on the original pair, every system order divided by log
discrepancy is a nonnegative integer under simultaneous fractional bounds. -/
theorem sourcePrime (K B : Divisor X) (h : RationalPair K B) (M : Fin n → Mark X)
    (hf : Fractions B (K+B) (fun i => (M i).G)) (a : Modification W X)
    (hw : IsNormal W.S) (E : Prime W) (he : Order.coheight (a.f E.val) = 1)
    (δ : ℝ) (hd : LogDiscrepancy a K B E δ) (v : Fin n → ℝ)
    (hv : ∀ i, MarkOrder a E (M i) (v i)) :
    ∀ i, ∃ m : ℕ, v i = (m : ℝ)*δ := by
  let P : Prime X := ⟨a.f E.val, he⟩
  have hx := h.1.1.1
  obtain ⟨L, _, hp, he'⟩ := hd
  have hd := coeffSource hx hw h.1.1.2.2 he' P rfl
  rw [hp P E rfl, Finsupp.add_apply] at hd
  have hδ : δ = 1 - B P := by linarith
  have hB : B P < 1 := by
    obtain ⟨T, _, hT, hlt⟩ := h.1.2.2 X hx (Modification.identity X)
    obtain ⟨b, hb, hb'⟩ := hlt P
    rw [identityCoeff _ _ hb, Finsupp.add_apply, hT P P rfl] at hb'
    linarith
  have hk : IntegralDiv K := by
    obtain ⟨_, _, _, _, hc⟩ := h.1.1.2.1
    intro Q
    obtain ⟨t, ht, _⟩ := hc Q
    exact ⟨t, ht⟩
  obtain ⟨r, hr, heq, hz⟩ := fractionalGap hk hf P hB
  rw [heq, sub_sub_cancel] at hδ
  intro i
  have hv0 := (hv i).nonneg hx hw
  obtain ⟨z, hzi⟩ := hz i
  obtain ⟨b, hb, ⟨f, _, _, hfi⟩, _⟩ := hv i
  rw [coeffSource hx hw (qCartierReal (M i).rational) hb P rfl] at hfi
  let t := z + ord E (a.pull f) * (r : ℤ)
  have ht : v i * r = (t : ℝ) := by
    unfold t
    rw [hfi, add_mul, hzi]
    push_cast
    rfl
  have ht' : 0 ≤ t := by
    exact_mod_cast (show 0 ≤ (t : ℝ) by rw [← ht]; positivity)
  refine ⟨t.toNat, ?_⟩
  rw [hδ, ← mul_div_assoc, mul_one, eq_div_iff (by positivity : (r : ℝ) ≠ 0), ht]
  exact_mod_cast (Int.toNat_of_nonneg ht').symm

-- @supports sys:main
-- @proof sys:sourceACC | 2852 | standard
/-- The integral equations for thresholds computed on the source admit no
strictly increasing sequence against nondecreasing positive weights. -/
theorem integralThresholds (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (w : ℕ → Fin n → ℝ) (hw : ∀ i j, 0 < w i j)
    (hm : ∀ j, Monotone (fun i => w i j)) (a : ℕ → ℕ) (ha : ∀ i, 0 < a i)
    (b : ℕ → Fin n → ℕ)
    (he : ∀ i, s i * a i + ∑ j, w i j * b i j = 1) : ¬ StrictMono s := by
  intro hstrict
  obtain ⟨i, j, hij, haij, hbij⟩ := wellQuasiOrdered_le (fun i => (a i, b i))
  have h₁ : s i * a i < s j * a j :=
    calc
      _ < s j * a i := mul_lt_mul_of_pos_right (hstrict hij) (by exact_mod_cast ha i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr haij) (hs j).le
  have h₂ : ∑ k, w i k * b i k ≤ ∑ k, w j k * b j k :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul (hm k hij.le) (Nat.cast_le.mpr (hbij k)) (by positivity) (hw j k).le
  have hlt := add_lt_add_of_lt_of_le h₁ h₂
  rw [he, he] at hlt
  exact lt_irrefl _ hlt

structure ComputingRows (K B : Divisor X) (M : Fin n → Mark X)
    (w : Fin m → Fin n → ℚ) where
  lc : ∀ j, TestSystems K B M (fun i => (w j i : ℝ)) false
  nonneg : ∀ i j, 0 ≤ w i j
  Y : Variety k
  a : Modification Y X
  normal : IsNormal Y.S
  E : Prime Y
  exceptional : Order.coheight (a.f E.val) ≠ 1
  δ : ℚ
  pos : 0 < δ
  v : Fin n → ℚ
  discrepancy : LogDiscrepancy a K B E δ
  values : ∀ i, MarkOrder a E (M i) (v i)
  equal : ∀ j, ∑ i, w j i * v i = δ

variable {M : Fin n → Mark X} {K B : Divisor X} {w : Fin m → Fin n → ℚ}

-- @supports sys:restr
-- @proof sys:averagedRows | 2758 | hard
/-- An arbitrarily long general average in every column preserves all lc
rows at once. Each member attains the prescribed order at the common prime. -/
theorem averageComputingRows [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (R : ComputingRows K B M w) (N : ℕ) :
    ∃ (r : ℕ) (D : Fin n → Fin r → Divisor X), N < r ∧
      (∀ i j, 0 ≤ D i j ∧ (∃ s ∈ (M i).V, Principal (D i j - (M i).G) s) ∧
        PullbackCoeff R.a (D i j) R.E (R.v i)) ∧
      ∀ j, LC K (B + ∑ i, ((w j i : ℝ)/r) • ∑ a, D i a) := by
  by_cases hm : 0 < m
  · obtain ⟨r, A, hr, hA, _, hlc, he⟩ := averageList hp h M w R.nonneg R.lc N
    let j : Fin m := ⟨0,hm⟩
    have heq : ∑ i, (w j i : ℝ) * (R.v i : ℝ) = R.δ := by exact_mod_cast R.equal j
    exact ⟨r, A, hr, fun i l => ⟨(hA i l).1, (hA i l).2.1,
      he j R.Y R.normal R.a R.E R.δ (fun i => R.v i) R.discrepancy R.values heq i l⟩, hlc⟩
  · have member (i) : ∃ D : Divisor X, 0 ≤ D ∧
        (∃ s ∈ (M i).V, Principal (D-(M i).G) s) ∧ PullbackCoeff R.a D R.E (R.v i) := by
      obtain ⟨b, hb, ⟨s, hs, hs0, he⟩, _⟩ := R.values i
      obtain ⟨H, hH, _⟩ := principalExists s hs0
      refine ⟨(M i).G + H, fun P => ?_, ⟨s, hs, by simpa using hH⟩, ?_⟩
      · rw [Finsupp.add_apply, hH.2]
        exact (M i).effective s hs hs0 P
      · rw [he]
        exact coeffAdd hb (coeffPrincipal hH)
    choose D hD using member
    exact ⟨N+1, fun i _ => D i, Nat.lt_succ_self _, fun i _ => hD i,
      fun j => (hm (Nat.zero_lt_of_lt j.isLt)).elim⟩

/- These arguments are used in the floor construction one dimension
higher. Keep the program bound explicit here. Systems supplies the
unconditional versions by dimension induction. -/
/-- Extraction of a common exceptional place followed by normalized
adjunction gives lc systems one dimension lower. Their relative classes
are the prescribed normalized orders times the ample negative adjoint. -/
theorem restrictComputingRowsOfThrough [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (pr : Through.{u} p l) (hd : topologicalKrullDim X.S = l) (hm : 0 < m)
    (h : RationalPair K B) (hf : Fractions B (K+B) (fun i => (M i).G))
    (R : ComputingRows K B M w) :
    ∃ (Y Z : Variety k) (π : Y.S ⟶ Z.S) (J Θ : Divisor Y) (T : Fin n → Mark Y),
      topologicalKrullDim Y.S + 1 = l ∧ topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      Contraction π ∧ LC J Θ ∧ RationalDiv Θ ∧ QCartier (J+Θ) ∧ Ample π (-(J+Θ)) ∧
      Fractions Θ (J+Θ) (fun i => (T i).G) ∧
      (∀ i, QRel π (T i).G (((R.v i / R.δ : ℚ) : ℝ) • (-(J+Θ)))) ∧
      ∀ j, TestSystems J Θ T (fun i => (w j i : ℝ)) false := by
  have hX : InRange p X := ⟨(le_max_left _ l).trans_lt hr,by
    rw [hd]
    exact_mod_cast (le_max_right 5 l).trans_lt hr⟩
  obtain ⟨r,D,hr',hD,hlc⟩ := averageComputingRows hp h R 0
  have hmem (i j) : LinEq (D i j) (M i).G := by
    obtain ⟨s,_,hs⟩ := (hD i j).2.1
    exact ⟨s,hs⟩
  obtain ⟨U,Y,g,f,Q,L,G,H,hu,_,hf',hex,hh,ha,hl,hQ,hc,hpull,hH,hrow⟩ :=
    Computing.extractRows hp hX pr hd.le hm hr' h R.normal R.exceptional R.discrepancy
      (fun i j => (hD i j).1) (fun i j => qCartierReal (Computing.qMember (hmem i j)))
      (fun i j => (hD i j).2.2) R.nonneg (fun j => by rw [R.equal]) hlc
  rw [← hd]
  obtain ⟨T,Z,π,A,Θ,M',ht,hz,hπ,ha,hrat,hq,ham,hfrac,hrel,htest,_⟩ :=
    Computing.restricted hp hX hr' h hf R.pos hu hf' hex hh ha hl hQ hc hpull
      hmem hH R.nonneg hrow
  exact ⟨T,Z,π,A,Θ,M',ht,hz,hπ,ha,hrat,hq,ham,hfrac,hrel,htest⟩

/-- One fixed incidence multiplier converts the restricted systems at a
common exceptional place to ordinary marks on a relative lc completion.
All rows descend with their weights divided by the same multiplier. -/
theorem completeComputingRowsOfThrough [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (pr : Through.{u} p l) (hd : topologicalKrullDim X.S = l) (hm : 0 < m)
    (h : RationalPair K B) (hf : Fractions B (K+B) (fun i => (M i).G))
    (R : ComputingRows K B M w) (N : ℕ) (hn : l*(l+1)*(2*l+1) < N)
    (hw : ∀ j i, w j i ≤ 2*(l : ℚ)+1) :
    ∃ (Y Z : Variety k) (π : Y.S ⟶ Z.S) (J Θ : Divisor Y) (D : Fin n → Divisor Y),
      topologicalKrullDim Y.S = l ∧ topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      Contraction π ∧ LC J Θ ∧ RationalDiv Θ ∧ QCartier (J+Θ) ∧ Ample π (-(J+Θ)) ∧
      Fractions Θ (J+Θ) D ∧
      (∀ i, 0 ≤ D i ∧ QCartier (D i) ∧
        QRel π (D i) ((((N : ℚ)*R.v i / R.δ : ℚ) : ℝ) • (-(J+Θ)))) ∧
      ∀ j, Completion π J (Θ + ∑ i, ((w j i : ℝ)/N) • D i) := by
  obtain ⟨Y,Z,π,J,Θ,T,hy,hz,hπ,hlc,hq,hc,ha,hfrac,hrel,htest⟩ :=
    restrictComputingRowsOfThrough hp hr pr hd hm h hf R
  exact Incidence.newRows hp ((le_max_right 5 l).trans_lt hr) hm hn R.pos
    (fun j i => ⟨R.nonneg j i,hw j i⟩) R.equal hy hz hπ hlc hq hc ha hfrac hrel htest

/-- A positive normalized system prefix containing a noninteger entry
gives an ordinary divisor prefix in the same dimension with scaled values
and inversely scaled weights. -/
theorem ordinaryPrefixOfThrough (hp : p.Prime) (hr : max 5 l < p) (pr : Through.{u} p l) (hl : 0 < l)
    (ls : ℕ → ℚ) (a : ℕ → ℕ → ℚ) (ht : Triangular ls a) (hpos : ∀ i, 0 < ls i)
    (h : SystemRows.{u} p l m ls a) (hi : ∃ i < m, ¬ ∃ z : ℤ, ls i = z)
    (N : ℕ) (hn : l*(l+1)*(2*l+1) < N) :
    DivisorRows.{u} p l m (fun i => N*ls i) (fun i j => a i j / N) := by
  obtain ⟨i, hi, hnz⟩ := hi
  let j : Fin m := ⟨i, hi⟩
  obtain ⟨k, _, _, _, X, K, B, M, hd, h, hf, ht', W, b, E, d, hw, hd', hv⟩ := h
  obtain ⟨δ, hδ, hδ'⟩ := discPositive h.1 hw b E
  obtain rfl := discUnique h.1.1 hw hd' hδ'
  have hex : Order.coheight (b.f E.val) ≠ 1 := by
    intro hsrc
    obtain ⟨z, hz⟩ := sourcePrime K B h M hf b hw E hsrc d hd' _ hv j
    have heq : (ls i : ℝ) = z := mul_right_cancel₀ hδ.ne' hz
    exact hnz ⟨z, by exact_mod_cast heq⟩
  obtain ⟨q, hq⟩ := rationalDisc h hw hd'
  have hq' : 0 < q := Rat.cast_pos.mp (hq ▸ hδ : (0 : ℝ) < q)
  let w := fun u v : Fin m => if v ≤ u then a u.val v.val else 0
  have hw' (u v) : (w u v : ℝ) = rowWeights a u v := by
    by_cases h : v ≤ u <;> simp [w, rowWeights, h]
  have hw0 (u v) : 0 ≤ w u v := by
    unfold w
    split
    · exact ht.1 _ _
    · exact le_rfl
  let R : ComputingRows K B M w :=
    { lc := fun u => by simpa only [hw'] using ht' u
      nonneg := hw0
      Y := W
      a := b
      normal := hw
      E := E
      exceptional := hex
      δ := q
      pos := hq'
      v := fun u => ls u.val * q
      discrepancy := hq ▸ hd'
      values := fun u => by rw [Rat.cast_mul, ← hq]; exact hv u
      equal := fun u => by
        have hsum : ∑ v, w u v * ls v.val = 1 := by
          apply Rat.cast_injective (α := ℝ)
          simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_one, hw']
          exact rowWeights_normalized ht u
        simp only [← mul_assoc, ← Finset.sum_mul, hsum, one_mul] }
  have hbound (u v) : w u v ≤ 2 * (l : ℚ) + 1 := by
    have hδv : 0 < (ls v.val : ℝ) * d := mul_pos (Rat.cast_pos.mpr (hpos _)) hδ
    have hv' := activeWeightBound hp hl hd h hf (fun r => Rat.cast_nonneg.mpr (hw0 u r))
      (R.lc u) v ⟨W, hw, b, E, _, hv v, hδv⟩
    have hle : w u v ≤ (l : ℚ) := by exact_mod_cast hv'
    linarith [show 0 ≤ (l : ℚ) by positivity]
  obtain ⟨Y, Z, π, J, Θ, D, hy, hz, hc, hlc, hr', _, hamp, hfrac, hD, hrow⟩ :=
    completeComputingRowsOfThrough hp hr pr hd (Nat.zero_lt_of_lt hi) h hf R N hn hbound
  have hrel (u) : QRel π (D u) ((((N : ℚ)*ls u.val : ℚ) : ℝ) • (-(J+Θ))) := by
    have he : N * R.v u / R.δ = (N : ℚ) * ls u.val := by
      change N * (ls u.val * q) / q = _
      rw [← mul_assoc, mul_div_cancel_right₀ _ hq'.ne']
    rw [← he]
    exact (hD u).2.2
  refine ⟨k, inferInstance, inferInstance, inferInstance, Y, Z, π, J, Θ, -(J+Θ), D, hy.le,
    hz, hc, hlc, hr', rfl, ?_, fun u => ⟨(hD u).1, (hD u).2.1, hrel u, ?_⟩, ?_⟩
  · let t : ℚ := N*ls j.val
    have ht0 : 0 < t := mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)) (hpos _)
    have hpos' : (0 : ℝ) < ((t⁻¹ : ℚ) : ℝ) := Rat.cast_pos.mpr (inv_pos.mpr ht0)
    obtain ⟨P, hp', hpD⟩ := horizontalOfAmple hlc.2.1.1 hc hz (hD j).1 hamp
      (Rat.cast_pos.mpr ht0) (hrel j)
    refine ⟨((t⁻¹ : ℚ) : ℝ) • D j, fun Q => ?_, smul_nonneg hpos'.le (hD j).1,
      QRel.reciprocal ht0 (hrel j), P, hp', ?_⟩
    · obtain ⟨x, hx⟩ := rationalOfQCartier (hD j).2.1 Q
      exact ⟨t⁻¹ * x, by rw [Finsupp.smul_apply, smul_eq_mul, Rat.cast_mul, hx]⟩
    · rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_pos hpos' hpD
  · have he : row (fun i j => a i j / N) u D = ∑ v, ((w u v : ℝ)/N) • D v := by
      unfold row
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hvu : v ≤ u <;> simp [w, hvu]
    rw [he]
    exact (hrow u).2.1
  · intro c z P
    simpa only [smul_neg, neg_smul] using hfrac (-c) z P

-- @supports sys:denominators
-- @proof sys:clearScaled | 2908 | routine
/-- Clearing the scaled values and multiplying the denominator by the
single incidence multiplier clears the original list. -/
theorem clearScaled (ls : ℕ → ℚ) (N : ℕ) (hn : 0 < N)
    (h : CommonDenominator (fun i => N*ls i)) : CommonDenominator ls := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨M*N, mul_pos hM hn, fun i => ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using h i

-- @supports sys:main
-- @proof sys:rationalApprox | 2878 | hard
/-- A proposed strictly increasing system threshold sequence with real
background weights can be replaced by one with rational nondecreasing
weights and rational thresholds by approximating from below. -/
theorem rationalThresholdSequence [Fact p.Prime] (hr : max 5 l < p)
    (a : ℕ → Fin n → ℝ) (ha : ∀ i j, 0 < a i j)
    (hm : ∀ j, Monotone (fun i => a i j)) (s : ℕ → ℝ) (hs : StrictMono s)
    (ht : ∀ i, SystemThreshold.{u} p l (a i) (s i)) :
    ∃ (b : ℕ → Fin n → ℚ) (t : ℕ → ℚ), (∀ i j, 0 < b i j ∧ (b i j : ℝ) ≤ a i j) ∧
      (∀ j, Monotone (fun i => b i j)) ∧ (∀ i, s i ≤ t i ∧ (t i : ℝ) < s (i+1)) ∧
      ∀ i, SystemThreshold.{u} p l (fun j => (b i j : ℝ)) (t i) := by
  have hp : p.Prime := Fact.out
  have approx (i : ℕ) :
      ∃ b : Fin n → ℚ, (∀ j, 0 < b j ∧ (b j : ℝ) ≤ a i j) ∧
        ∀ c : Fin n → ℚ, b ≤ c → (∀ j, (c j : ℝ) ≤ a i j) →
          ∃ t : ℚ, (s i ≤ t ∧ (t : ℝ) < s (i+1)) ∧
            SystemThreshold.{u} p l (fun j => (c j : ℝ)) t := by
    obtain ⟨k, _, _, _, X, K, B, M, hd, h, hf, h0, ht⟩ := ht i
    obtain ⟨ι, _, d, v, hv, htest⟩ := thresholdEquations hp h h0
    have hs0 := ht.1.1
    have hs1 := hs (Nat.lt_succ_self i)
    have hfail : ¬ TestSystems K B M (Fin.cons (s (i+1)) (a i)) false :=
      fun hc => hs1.not_ge (ht.2 ⟨hs0.trans hs1.le, hc⟩)
    rw [htest _ (fun j => (ha i j).le) _ (hs0.trans hs1.le)] at hfail
    obtain ⟨r, hr⟩ := not_forall.mp hfail
    have hlt := lt_of_not_ge hr
    obtain ⟨b, hb, happrox⟩ := lowerApproximation (a i) (ha i)
      (fun j => (v r j.succ : ℝ)) (fun j => Rat.cast_nonneg.mpr (hv r _))
      ((d r : ℝ) - s (i+1) * v r 0) (by linarith)
    refine ⟨b, hb, fun c hc hca => ?_⟩
    let w := fun j => (c j : ℝ)
    have hw (j) : 0 ≤ w j := Rat.cast_nonneg.mpr ((hb j).1.le.trans (hc j))
    have hw' (x : ℝ) : (Fin.cons x w : Fin (n+1) → ℝ) ≤ Fin.cons x (a i) := by
      intro j
      cases j using Fin.cases
      · simp
      · rename_i j
        simpa [w] using hca j
    have hith := (htest w hw _ hs0).mp (ht.1.2.decrease h.1.1.1 (hw' _))
    obtain ⟨t, hst, hts, ht'⟩ := rationalEndpoint d v hv c _ hs0 hith (s (i+1))
      ⟨r, by linarith [happrox c hc]⟩
    refine ⟨t, ⟨hst, hts⟩, k, inferInstance, inferInstance, inferInstance, X, K, B, M,
      hd, h, hf, h0.decrease h.1.1.1 (hw' 0), ?_⟩
    exact ⟨⟨ht'.1.1, (htest w hw _ ht'.1.1).mpr ht'.1.2⟩, fun x hx =>
      ht'.2 ⟨hx.1, (htest w hw _ hx.1).mp hx.2⟩⟩
  choose b hb happrox using approx
  let I := fun i => Finset.range (i+1)
  have hmem (i) : i ∈ I i := Finset.mem_range.mpr (Nat.lt_succ_self i)
  let c := fun i j => (I i).sup' ⟨i, hmem i⟩ fun l => b l j
  have hbc (i) : b i ≤ c i := fun j => Finset.le_sup' (fun l => b l j) (hmem i)
  have hca (i j) : (c i j : ℝ) ≤ a i j := by
    obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_sup' (s := I i) ⟨i, hmem i⟩ fun l => b l j
    rw [show c i j = b l j from he]
    exact (hb l j).2.trans (hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  choose t ht hth using fun i => happrox i _ (hbc i) (hca i)
  refine ⟨c, t, fun i j => ⟨(hb i j).1.trans_le (hbc i j), hca i j⟩, ?_, ht, hth⟩
  intro j i l hil
  apply Finset.sup'_le
  intro r hr
  exact Finset.le_sup' (fun x => b x j)
    (Finset.range_mono (Nat.succ_le_succ hil) hr)


/-! ## Common place on a leading chart -/

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

structure ChartList (C : LeadingChart K B A) (n : ℕ) where
  f : Fin n → A
  nonzero : ∀ i, f i ≠ 0
  value : Fin n → ℚ
  val : ∀ i, C.u (f i) = value i
  weight : Fin n → ℚ
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i * value i = 1
  strict : C.q < ∑ i, (weight i : ℝ) * C.a (f i)
  lc : LC K (B + ∑ i, (weight i : ℝ) • C.G (f i))

variable {C : LeadingChart K B A}

def ChartList.D (T : ChartList C n) : Divisor X :=
  ∑ i, (T.weight i : ℝ) • C.G (T.f i)

structure EqualityPlace (T : ChartList C n) where
  Y : Variety k
  normal : IsNormal Y.S
  a : Modification Y X
  E : Prime Y
  δ : ℝ
  positive : 0 < δ
  discrepancy : LogDiscrepancy a K B E δ
  zero : LogDiscrepancy a K (B + T.D) E 0

def EqualityPlace.order {T : ChartList C n} (P : EqualityPlace T) (g : A) (v : ℝ) : Prop :=
  PullbackCoeff P.a (C.G g) P.E (P.δ*v)

-- @supports sys:chart
-- @proof sys:allColumns | 2966 | standard
/-- A positive rational convex combination of all triangular rows can keep
the last strict order inequality while assigning positive weight to every column. -/
theorem positiveRow (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (ht : Triangular ls e)
    (a : Fin (m+1) → ℤ) (q : ℝ)
    (h : q < ∑ i, rowWeights e (Fin.last m) i * (a i : ℝ)) :
    ∃ v t : Fin (m+1) → ℚ, (∀ i, 0 < v i ∧ 0 < t i) ∧ ∑ i, v i = 1 ∧
      (∀ i, (t i : ℝ) = ∑ j, (v j : ℝ)*rowWeights e j i) ∧
      ∑ i, t i * ls i.val = 1 ∧ q < ∑ i, (t i : ℝ)*a i := by
  let u := fun (x : ℝ) (j : Fin (m+1)) =>
    x + (if j = Fin.last m then (1 : ℝ) else 0) * (1 - ((m : ℝ)+1)*x)
  let F := fun x => ∑ i, (∑ j, u x j * rowWeights e j i) * (a i : ℝ)
  have hF : Continuous F := by
    unfold F u
    fun_prop
  have h0 : q < F 0 := by simpa [F, u, ite_mul] using h
  obtain ⟨δ, hδ, hgood⟩ := Metric.continuousAt_iff.mp
    (hF.continuousAt (x := 0)) (F 0 - q) (sub_pos.mpr h0)
  obtain ⟨x, hx, hx'⟩ := exists_rat_btwn
    (show (0 : ℝ) < min δ (1 / ((m : ℝ)+1)) from lt_min hδ (by positivity))
  have hsmall := (lt_div_iff₀ (by positivity : 0 < (m : ℝ)+1)).mp (lt_min_iff.mp hx').2
  have hFx : q < F x := by
    have hd := hgood (show dist (x : ℝ) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact (lt_min_iff.mp hx').1)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  let v := fun j : Fin (m+1) =>
    x + (if j = Fin.last m then (1 : ℚ) else 0) * (1 - ((m : ℚ)+1)*x)
  have hv (j) : (v j : ℝ) = u x j := by by_cases h : j = Fin.last m <;> simp [u, v, h]
  have hvpos (j) : 0 < v j := by
    rw [← Rat.cast_pos (K := ℝ), hv]
    unfold u
    split <;> linarith
  have hsum : ∑ j, v j = 1 := by
    simp [v, Finset.sum_add_distrib, ite_mul]
  let t := fun i => ∑ j, v j * (if i ≤ j then e j.val i.val else 0)
  have ht' (i) : (t i : ℝ) = ∑ j, (v j : ℝ) * rowWeights e j i := by
    simp [t, rowWeights, apply_ite]
  refine ⟨v, t, fun i => ⟨hvpos i, ?_⟩, hsum, ht', ?_, ?_⟩
  · apply Finset.sum_pos'
    · intro j _
      apply mul_nonneg (hvpos j).le
      split
      · exact ht.1 _ _
      · exact le_rfl
    · exact ⟨i, Finset.mem_univ _, mul_pos (hvpos i) (by simpa using ht.2.1 i.val)⟩
  · apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_one, ht', Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rowWeights_normalized ht, mul_one]
    exact_mod_cast hsum
  · simpa only [ht', hv] using hFx

-- @supports sys:chart
-- @proof sys:generatingList | 2970 | research
/-- Long generating lists with both minima attained realize the normalized
positive combination as an ordinary lc list. On each higher prime the least
order in each list is exactly its system order. -/
theorem generatingList [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (C : LeadingChart K B A) (M : Fin (m+1) → Mark X)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (ht : Triangular ls e)
    (hc : LeadingRows C M ls e) :
    ∃ (n : ℕ) (T : ChartList C n) (j : Fin n → Fin (m+1)),
      (∀ i, T.value i = ls (j i).val) ∧ ∀ (Y : Variety k), IsNormal Y.S →
      ∀ (a : Modification Y X) (E : Prime Y) (i : Fin (m+1)) (v : ℝ),
        MarkOrder a E (M i) v ↔
          IsLeast {d : ℝ | ∃ s, j s = i ∧ PullbackCoeff a (C.G (T.f s)) E d} v := by
  obtain ⟨d, hcol, hlc, hq⟩ := hc
  obtain ⟨v, t, hpos, hs, hv, ht', hq'⟩ := positiveRow ls e ht d C.q hq
  have htest := testPositiveRow h hlc v t (fun i => (hpos i).1) hs hv
  obtain ⟨n, f, j, w, hf, hu, hw, hsum, hqf, hlf, hj⟩ :=
    leadingAverage hp h C M t (fun i => ls i.val) d hcol (fun i => (hpos i).2)
      ht' hq' htest
  exact ⟨n, ⟨f, hf, fun i => ls (j i).val, hu, w, hw, hsum, hqf, hlf⟩, j, fun i => rfl, hj⟩

-- @supports sys:chart sys:max
-- @proof sys:notKlt | 2983 | hard
/-- The normalized list cannot remain klt, since a small rational increase
would violate the chart support inequality. A divisorial lc place exists. -/
theorem strictSupport [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (T : ChartList C n) :
    ¬ Klt K (B+T.D) ∧ Nonempty (EqualityPlace T) := by
  have hT : LC K (B+T.D) := T.lc
  have hn : ¬ Klt K (B+T.D) := by
    intro hk
    have hd : RCartier T.D := by
      have ht := hT.2.1.2.2
      rw [← add_assoc] at ht
      simpa using Session1.realSub ht h.1.1.2.2
    have he : 0 ≤ T.D := Finset.sum_nonneg fun i _ =>
      smul_nonneg (Rat.cast_nonneg.mpr (T.pos i).le) (C.shifts _ (T.nonzero i)).1
    obtain ⟨ε, hε, hpert⟩ := kltSmallAddition hp K (B+T.D) T.D
      ⟨hT.2.1, hT.1, hk⟩ hd he
    obtain ⟨x, hx, hx'⟩ := exists_rat_btwn hε
    let w := fun i => (1+x)*T.weight i
    have hx0 : 0 < x := Rat.cast_pos.mp hx
    have heq (g : Fin n → ℝ) :
        ∑ i, (w i : ℝ)*g i = (1+(x : ℝ)) * ∑ i, (T.weight i : ℝ)*g i := by
      simp [w, Finset.mul_sum, mul_assoc]
    have hs : C.q < ∑ i, (w i : ℝ)*C.a (T.f i) := by
      rw [heq]
      exact T.strict.trans_le (le_mul_of_one_le_left (C.qpos.trans T.strict).le
        (le_add_of_nonneg_right hx.le))
    have hlc : LC K (B + ∑ i, (w i : ℝ) • C.G (T.f i)) := by
      have hsum : ∑ i, (w i : ℝ) • C.G (T.f i) = T.D + (x : ℝ) • T.D := by
        rw [← show (1 + (x : ℝ)) • T.D =
            T.D + (x : ℝ) • T.D by rw [add_smul, one_smul]]
        simp [w, ChartList.D, Finset.smul_sum, mul_smul]
      rw [hsum, ← add_assoc]
      exact kltSubLC (hpert _ hx.le hx'.le)
    have hb := C.bound n T.f w
      (fun i => ⟨T.nonzero i, mul_nonneg (by positivity) (T.pos i).le⟩) hs hlc
    have ht : ∑ i, (T.weight i : ℝ) * C.u (T.f i) = 1 := by
      simp_rw [T.val]
      exact_mod_cast T.total
    rw [heq, ht, mul_one] at hb
    linarith
  refine ⟨hn, ?_⟩
  by_contra hp'
  apply hn
  intro Y hy a
  obtain ⟨L, ⟨hl, hpush⟩, _⟩ := canonicalLift a h.1.1.1 hy K h.1.1.2.1
  refine ⟨L, hl, hpush, fun E => ?_⟩
  obtain ⟨d, hdisc, hd⟩ := hT.2.2 Y hy a E
  rcases hd.eq_or_lt with hzero | hpos
  · obtain ⟨δ, hδ, hbase⟩ := discPositive h.1 hy a E
    exact False.elim (hp' ⟨⟨Y, hy, a, E, δ, hδ, hbase, hzero.symm ▸ hdisc⟩⟩)
  obtain ⟨L', hl', hpush', hd'⟩ := hdisc
  obtain rfl := (canonicalLift a h.1.1.1 hy K h.1.1.2.1).unique
    ⟨hl, hpush⟩ ⟨hl', hpush'⟩
  exact ⟨_, hd', sub_lt_self _ hpos⟩

-- @supports sys:chart sys:largePower
-- @proof sys:max | 2989 | hard
/-- For any additional shift, the maximal normalized order over divisorial
lc places exists and dominates its chart valuation. -/
theorem maximumShift [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (T : ChartList C n) (g : A) (hg : g ≠ 0) :
    ∃ b : ℝ, C.u g ≤ b ∧ IsGreatest {z | ∃ P : EqualityPlace T, P.order g z} b := by
  let f : Fin (n+1) → A := Fin.cons g T.f
  have hf (i) : f i ≠ 0 := by
    cases i using Fin.cases
    · simpa [f] using hg
    · rename_i i
      simpa [f] using T.nonzero i
  let D := C.G ∘ f
  have hD (i) : 0 ≤ D i ∧ QCartier (D i) := C.shifts _ (hf i)
  let M := fun i => divisorMark (hD i)
  obtain ⟨Y, a, S, hy, htest⟩ := finiteSystemTest hp K B h M
  have hY : IsNormal Y.S := isNormal_of_isRegular _ (isRegular_of_smooth_over_field Y.toSpec)
  have hx := h.1.1.1
  choose δ hδ hdisc using fun E : S => discPositive h.1 hY a E.val
  choose v hv using fun (E : S) i =>
    (pullbackCoeffUnique hx hY a E.val (D i) (qCartierReal (hD i).2)).exists
  let d := fun E => ∑ i, (T.weight i : ℝ) * v E i.succ
  have hval (E : S) : PullbackCoeff a T.D E.val (d E) := by
    exact coeffSum _ fun i => coeffSmul
      (show PullbackCoeff a (C.G (T.f i)) E.val (v E i.succ) by
        simpa only [D, Function.comp_apply, f, Fin.cons_succ] using hv E i.succ) _
  have hd (E : S) : d E ≤ δ E := by
    obtain ⟨x, hdisc', hx⟩ := T.lc.2.2 Y hY a E.val
    rw [discUnique T.lc.2.1 hY hdisc' (discSub (hdisc E) (hval E))] at hx
    exact sub_nonneg.mp hx
  let U := fun y : ℝ => ∀ (P : EqualityPlace T) (b : ℝ), P.order g b → b ≤ y
  have hpert (z e : ℚ) (he : 0 < e) (hz : 0 < 1 - e*z)
      (hq : C.q < (1-(e : ℝ)*z)*(∑ i, (T.weight i : ℝ)*C.a (T.f i)) + e*C.a g)
      (hrow : ∀ E, (1-(e:ℝ)*z)*d E + e*v E 0 ≤ δ E) : C.u g ≤ z ∧ U z := by
    let w : Fin (n+1) → ℚ := Fin.cons e (fun i => (1-e*z)*T.weight i)
    have hw (i) : 0 ≤ w i := by
      cases i using Fin.cases
      · simpa [w] using he.le
      · rename_i i
        simpa [w] using (mul_pos hz (T.pos i)).le
    have hsum (r : Fin (n+1) → ℝ) : ∑ i, (w i : ℝ) * r i =
        (1-(e:ℝ)*z) * (∑ i, (T.weight i : ℝ)*r i.succ) + e*r 0 := by
      conv_rhs => rw [add_comm]
      simp [w, Fin.sum_univ_succ, Finset.mul_sum, mul_assoc]
    have hlc : LC K (B + ∑ i, (w i : ℝ) • D i) := by
      rw [lcDivisorTest h hD (fun i => Rat.cast_nonneg.mpr (hw i))]
      apply (htest _ (fun i => Rat.cast_nonneg.mpr (hw i)) false).mpr
      intro E hE
      let F : S := ⟨E, hE⟩
      exact ⟨δ F, v F, hdisc F, fun i => divisorOrder hx hY (hD i) (hv F i),
        (hsum (v F)).trans_le (hrow F)⟩
    have he' := Rat.cast_pos (K := ℝ) |>.mpr he
    constructor
    · have hap := C.bound (n+1) f w (fun i => ⟨hf i, hw i⟩)
        (by rw [hsum (fun i => (C.a (f i) : ℝ))]; simpa [f] using hq) hlc
      rw [hsum (fun i => C.u (f i))] at hap
      simp only [f, Fin.cons_zero, Fin.cons_succ, T.val] at hap
      have htot : ∑ i, (T.weight i : ℝ) * T.value i = 1 := by exact_mod_cast T.total
      rw [htot] at hap
      apply le_of_mul_le_mul_left _ he'
      linarith
    · intro P b hb
      have hsumD : ∑ i, (w i : ℝ) • D i =
          (1-(e:ℝ)*z) • T.D + (e:ℝ) • C.G g := by
        conv_rhs => rw [add_comm]
        simp [D, f, w, ChartList.D, Fin.sum_univ_succ, Finset.smul_sum, mul_smul]
      rw [hsumD] at hlc
      have hcart : RCartier T.D :=
        Session1.realSum _ _ fun i => Session1.realSmul
          (qCartierReal (C.shifts _ (T.nonzero i)).2) _
      obtain ⟨r, hr⟩ := (pullbackCoeffUnique hx P.normal P.a P.E _ hcart).exists
      have hzero := discUnique T.lc.2.1 P.normal (discSub P.discrepancy hr) P.zero
      rw [← sub_eq_zero.mp hzero] at hr
      obtain ⟨q, hq, hq'⟩ := hlc.2.2 P.Y P.normal P.a P.E
      rw [discUnique hlc.2.1 P.normal hq (discSub P.discrepancy
        (coeffAdd (coeffSmul hr (1-(e:ℝ)*z)) (coeffSmul hb (e:ℝ))))] at hq'
      apply le_of_mul_le_mul_left _ (mul_pos he' P.positive)
      linarith
  obtain ⟨E, he, hle, hU⟩ := finiteSupportSlope δ d (fun E => v E 0) hδ hd
    C.q _ (C.a g) (C.u g) T.strict (C.nonneg _ hg) U hpert
  let P : EqualityPlace T :=
    ⟨Y, hY, a, E.val, δ E, hδ E, hdisc E, by
      simpa [he] using discSub (hdisc E) (hval E)⟩
  refine ⟨v E 0 / δ E, hle, ⟨P, ?_⟩, ?_⟩
  · change PullbackCoeff a (C.G g) E.val (δ E * (v E 0 / δ E))
    rw [mul_div_cancel₀ _ (hδ E).ne']
    simpa [D, f] using hv E 0
  · rintro b ⟨Q, hb⟩
    by_contra! hlt
    obtain ⟨z, hz, hz'⟩ := exists_rat_btwn hlt
    exact hz'.not_ge (hU z hz Q b hb)

-- @supports sys:largePower
-- @proof sys:auxiliary | 3005 | hard
/-- A single actual leading section in the comparison ideal extends to all
sufficiently large divisible pole degrees with unchanged orders on every
lc place, even if its zero divisor contains some lc centres. -/
theorem constantOrderLifts [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (T : ChartList C n) :
    ∃ (b m₀ : ℕ) (f : A), 0 < b ∧ C.period ∣ b ∧ f ≠ 0 ∧ C.a f = -(m₀ : ℤ) ∧
      ∀ m ≥ m₀, b ∣ m → ∃ g : A, g ≠ 0 ∧ C.a g = -(m : ℤ) ∧
        ∀ (P : EqualityPlace T) (v : ℝ), P.order g v ↔ P.order f v := by
  have hD : 0 ≤ T.D ∧ QCartier T.D :=
    ⟨Finset.sum_nonneg fun i _ => smul_nonneg (Rat.cast_nonneg.mpr (T.pos i).le)
        (C.shifts _ (T.nonzero i)).1,
      rationalCartierSum (fun i => rationalCartierScale (C.shifts _ (T.nonzero i)).2 _)⟩
  obtain ⟨b, m₀, f, hb, hper, hf, haf, hall⟩ := liftWithoutNewOrders hp h hD T.lc C
  refine ⟨b, m₀, f, hb, hper, hf, haf, fun m hm hd => ?_⟩
  obtain ⟨g, hg, hag, he⟩ := hall m hm hd
  exact ⟨g, hg, hag, fun P v => he P.Y P.normal P.a P.E P.zero (P.δ*v)⟩

def MinimumRatio (T : ChartList C n) (P : EqualityPlace T) (b : ℝ) : Prop :=
  IsLeast {r : ℝ | ∃ i, 0 < T.value i ∧ P.order (T.f i) (r * (T.value i : ℝ))} b

/-- On a projective variety over an affine base one system can measure
the minimum of all positive-column ratios, up to a uniform positive factor.
This uses a common ample twist of the Cartier multiples of the shifts. -/
private theorem ratioMark (h : RationalPair K B) (T : ChartList C n) :
    ∃ (N : ℕ) (M : Mark X), 0 < N ∧
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y)
        (δ : ℝ), 0 < δ → ∃ r : ℝ, MarkOrder a E M (N * (δ*r)) ∧
           IsLeast {u : ℝ | ∃ i, 0 < T.value i ∧
             PullbackCoeff a (C.G (T.f i)) E (δ * (u * (T.value i : ℝ)))} r := by
  let I := {i // 0 < T.value i}
  have hI : Nonempty I := by
    by_contra hn
    have hle : ∑ i, T.weight i * T.value i ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (T.pos i).le
        (le_of_not_gt fun hi => hn ⟨⟨i, hi⟩⟩)
    rw [T.total] at hle
    exact one_pos.not_ge hle
  let D := fun i : I => (((T.value i.val)⁻¹ : ℚ) : ℝ) • C.G (T.f i.val)
  obtain ⟨N, hn, hc⟩ := commonCartierMultiple (D := D)
    fun i => rationalCartierScale (C.shifts _ (T.nonzero i.val)).2 _
  have hD (i : I) : 0 ≤ N • D i :=
    nsmul_nonneg (smul_nonneg (Rat.cast_nonneg.mpr (inv_pos.mpr i.property).le)
      (C.shifts _ (T.nonzero i.val)).1) _
  have := C.affine
  obtain ⟨M, hM⟩ := minimumMark h.1.1.1 C.ample _ hc hD
  refine ⟨N, M, hn, fun Y hy a E δ hδ => ?_⟩
  choose v hv using fun i => (pullbackCoeffUnique h.1.1.1 hy a E _
    (qCartierReal (C.shifts _ (T.nonzero i)).2)).exists
  let r := fun i : I => v i.val / (δ * (T.value i.val : ℝ))
  have hi (i : I) : 0 < δ * (T.value i.val : ℝ) := mul_pos hδ (Rat.cast_pos.mpr i.property)
  have he (i : I) : δ * (r i * (T.value i.val : ℝ)) = v i.val := by
    rw [mul_left_comm]
    exact div_mul_cancel₀ _ (hi i).ne'
  have hd (i : I) : PullbackCoeff a (N • D i) E (N * (δ*r i)) := by
    have hp := coeffSmul (hv i.val) ((T.value i.val : ℝ)⁻¹)
    rw [← he i, ← mul_assoc δ, mul_comm (δ * r i) _, inv_mul_cancel_left₀ (Rat.cast_pos.mpr i.property).ne'] at hp
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simpa only [D, Rat.cast_inv] using coeffSmul hp (N:ℝ)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  refine ⟨r j, hM Y hy a E _ hd j (fun i => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) hδ.le) (Nat.cast_nonneg _)),
    ⟨j.val, j.property, by rw [he]; exact hv _⟩, ?_⟩
  rintro u ⟨i, hi', hu⟩
  let j' : I := ⟨i, hi'⟩
  have he' := (pullbackCoeffUnique h.1.1.1 hy a E _
    (qCartierReal (C.shifts _ (T.nonzero i)).2)).unique (hv i) hu
  refine (hj j' (Finset.mem_univ _)).trans ?_
  apply (div_le_iff₀ (hi j')).mpr
  change v i ≤ u * (δ * (T.value i : ℝ))
  rw [he', mul_left_comm]

-- @supports sys:chart
-- @proof sys:largePower | 3020 | research
/-- Products with auxiliary sections in a common pole degree, followed by
a general linear combination, give arbitrarily large M with M bounded by
an auxiliary normalized order plus M times the minimum ratio at one lc place. -/
theorem largePowerBound [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (T : ChartList C n) :
    ∃ g : A, g ≠ 0 ∧ ∀ N : ℕ, ∃ (m : ℕ) (P : EqualityPlace T) (b r : ℝ),
      N < m ∧ P.order g b ∧ MinimumRatio T P r ∧ (m : ℝ) ≤ b + m*r := by
  obtain ⟨b, m₀, f, hb, hper, hf, _, hlift⟩ := constantOrderLifts hp h T
  let I := {i // 0 < T.value i}
  have hI : Nonempty I := by
    by_contra hn
    have hle : ∑ i, T.weight i * T.value i ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (T.pos i).le
        (le_of_not_gt fun hi => hn ⟨⟨i, hi⟩⟩)
    rw [T.total] at hle
    exact one_pos.not_ge hle
  have hD : 0 ≤ T.D ∧ QCartier T.D :=
    ⟨Finset.sum_nonneg fun i _ => smul_nonneg (Rat.cast_nonneg.mpr (T.pos i).le)
        (C.shifts _ (T.nonzero i)).1,
      rationalCartierSum (fun i => rationalCartierScale (C.shifts _ (T.nonzero i)).2 _)⟩
  let L := fun g => ∀ (P : EqualityPlace T) (v : ℝ), P.order g v ↔ P.order f v
  refine ⟨f, hf, fun N => ?_⟩
  obtain ⟨M, g, hM, hg, hu, hle⟩ := leadingProducts hp h hD T.lc
    (fun i : I => T.f i.val) (fun i => T.value i.val) (fun i => i.property)
    (fun i => T.nonzero _) (fun i => T.val _) b m₀ N hb hper L hlift
  obtain ⟨x, hx, ⟨P, hp'⟩, _⟩ := maximumShift hp h T g hg
  obtain ⟨z, hz⟩ := (pullbackCoeffUnique h.1.1.1 P.normal P.a P.E _
    (qCartierReal (C.shifts _ hf).2)).exists
  let a := z / P.δ
  have ha : P.order f a := by
    unfold EqualityPlace.order a
    rwa [mul_div_cancel₀ _ P.positive.ne']
  obtain ⟨_, _, _, htest⟩ := ratioMark h T
  obtain ⟨r, _, hr⟩ := htest P.Y P.normal P.a P.E P.δ P.positive
  refine ⟨M, P, a, r, hM, ha, hr, (hu.trans hx).trans ?_⟩
  obtain ⟨i, hi, hi'⟩ := hr.1
  have hbound := hle P.Y P.normal P.a P.E P.zero ⟨i,hi⟩ (P.δ*x) (P.δ*r) (P.δ*a) hp'
    (by rw [mul_assoc]; exact hi') (fun g' h' => (h' P a).mpr ha)
  apply (mul_le_mul_iff_right₀ P.positive).mp
  rw [mul_add, mul_left_comm P.δ (M : ℝ)]
  exact hbound

set_option maxHeartbeats 800000 in
-- @supports sys:chart
-- @proof sys:vertices | 3047 | research
/-- Subdividing the normalized lc simplices according to which ratio is
least yields finitely many divisorial vertices sufficient to maximize every
auxiliary order plus a nonnegative multiple of the minimum ratio. -/
theorem ratioVertices [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) (T : ChartList C n) (g : A) (hg : g ≠ 0) :
    ∃ S : Finset (EqualityPlace T), ∀ (P : EqualityPlace T) (b r t : ℝ),
      P.order g b → MinimumRatio T P r → 0 ≤ t →
      ∃ Q ∈ S, ∃ c s : ℝ, Q.order g c ∧ MinimumRatio T Q s ∧ b + t*r ≤ c + t*s := by
  obtain ⟨N, L, hn, hL⟩ := ratioMark h T
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hx := h.1.1.1
  have hd : 0 ≤ T.D ∧ QCartier T.D :=
    ⟨Finset.sum_nonneg fun i _ => smul_nonneg (Rat.cast_pos.mpr (T.pos i)).le
      (C.shifts _ (T.nonzero i)).1, rationalCartierSum fun i =>
        rationalCartierScale (C.shifts _ (T.nonzero i)).2 (T.weight i)⟩
  have hG := C.shifts g hg
  let M : Fin 3 → Mark X := ![L, divisorMark hG, divisorMark hd]
  obtain ⟨Y, a, S, hy, htest⟩ := finiteSystemTest hp K B h M
  have hY : IsNormal Y.S := isNormal_of_isRegular _ (isRegular_of_smooth_over_field Y.toSpec)
  choose δ hδ hdisc using fun E : S => discPositive h.1 hY a E.val
  choose v hv using fun E : S => (pullbackCoeffUnique hx hY a E.val _ (qCartierReal hG.2)).exists
  choose d hd' using fun E : S => (pullbackCoeffUnique hx hY a E.val _ (qCartierReal hd.2)).exists
  choose s hs hs' using fun E : S => hL Y hY a E.val (δ E) (hδ E)
  have hle (E : S) : d E ≤ δ E := by
    obtain ⟨u, hu, hu'⟩ := T.lc.2.2 Y hY a E.val
    rw [discUnique T.lc.2.1 hY hu (discSub (hdisc E) (hd' E))] at hu'
    exact sub_nonneg.mp hu'
  let I := {E : S // d E = δ E}
  let place := fun i : I => (⟨Y, hY, a, i.val.val, δ i.val, hδ i.val, hdisc i.val,
    by simpa [i.property] using discSub (hdisc i.val) (hd' i.val)⟩ : EqualityPlace T)
  refine ⟨Finset.univ.image place, fun P b r t hb hr ht => ?_⟩
  have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_right
    (coeffNonneg hx P.normal (qCartierReal hG.2) hG.1 hb) P.positive
  obtain ⟨r', hm, hm'⟩ := hL P.Y P.normal P.a P.E P.δ P.positive
  have her : r' = r := hm'.unique hr
  subst r'
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right (hm.nonneg hx P.normal) hN) P.positive
  have hδP : PullbackCoeff P.a T.D P.E P.δ := by
    obtain ⟨z, hz⟩ := (pullbackCoeffUnique hx P.normal P.a P.E _ (qCartierReal hd.2)).exists
    have he := discUnique T.lc.2.1 P.normal (discSub P.discrepancy hz) P.zero
    rwa [sub_eq_zero.mp he]
  let u := fun E => v E + t * (δ E * s E)
  have hpert (z e : ℚ) (he : 0 < e) (hz : 0 < 1-e*z)
      (_ : (0:ℝ) < (1-(e:ℝ)*z)*1 + e*0)
      (hrow : ∀ E, (1-(e:ℝ)*z)*d E + e*u E ≤ δ E) : b+t*r ≤ z ∧ True := by
    let w : Fin 3 → ℝ := ![(e:ℝ)*t/N, e, 1-e*z]
    have he' : (0:ℝ) < e := Rat.cast_pos.mpr he
    have hw (i) : 0 ≤ w i := by
      fin_cases i
      · exact div_nonneg (mul_nonneg he'.le ht) hN.le
      · exact he'.le
      · exact (show (0:ℝ) < 1-(e:ℝ)*z by exact_mod_cast hz).le
    have hsum (x y c : ℝ) :
        ∑ i, w i * (![N*x, y, c] : Fin 3 → ℝ) i = (1-(e:ℝ)*z)*c + e*(y+t*x) := by
      rw [Fin.sum_univ_three]
      change (e:ℝ)*t/N*(N*x) + (e:ℝ)*y + (1-e*z)*c = _
      rw [← mul_assoc, div_mul_cancel₀ _ hN.ne']
      ring
    have htest' : TestSystems K B M w false := by
      apply (htest _ hw false).mpr
      intro E hE
      let F : S := ⟨E, hE⟩
      refine ⟨δ F, ![N*(δ F*s F), v F, d F], hdisc F, fun i => ?_,
        (hsum _ _ _).trans_le (hrow F)⟩
      fin_cases i
      · exact hs F
      · exact divisorOrder hx hY hG (hv F)
      · exact divisorOrder hx hY hd (hd' F)
    obtain ⟨q, y, hq, hy, hbound⟩ := htest' P.Y P.normal P.a P.E
    have hy' : y = ![N*(P.δ*r), P.δ*b, P.δ] := by
      funext i
      refine (hy i).unique hx P.normal ?_
      fin_cases i
      · exact hm
      · exact divisorOrder hx P.normal hG hb
      · exact divisorOrder hx P.normal hd hδP
    change ∑ i, w i*y i ≤ q at hbound
    rw [hy', hsum, discUnique h.1.1 P.normal hq P.discrepancy] at hbound
    refine ⟨le_of_mul_le_mul_left ?_ (mul_pos he' P.positive), trivial⟩
    linarith
  obtain ⟨E, he, hmax, _⟩ := finiteSupportSlope δ d u hδ hle 0 1 0 (b+t*r)
    one_pos (add_nonneg hb0 (mul_nonneg ht hr0)) (fun _ => True) hpert
  let i : I := ⟨E, he⟩
  refine ⟨place i, Finset.mem_image_of_mem place (Finset.mem_univ i),
    v E / δ E, s E, ?_, hs' E, ?_⟩
  · change PullbackCoeff a (C.G g) E.val (δ E * (v E / δ E))
    rw [mul_div_cancel₀ _ (hδ E).ne']
    exact hv E
  · unfold u at hmax
    rwa [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (hδ E).ne'] at hmax

-- @supports sys:chart
-- @proof sys:equality | 3059 | standard
/-- Two nonnegative normalized lists with identical positive weighted sum
agree term by term if the second dominates the first on all positive entries.
This also forces equality in the zero columns. -/
theorem recoverAllOrders (a b w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i, 0 < a i → a i ≤ b i)
    (he : ∑ i, w i * a i = ∑ i, w i * b i) : a = b := by
  have hle (i : Fin n) : a i ≤ b i := by
    rcases le_or_gt (a i) 0 with hi | hi
    · exact hi.trans (hb i)
    · exact h i hi
  funext i
  by_contra hne
  have hsum : ∑ j, w j * a j < ∑ j, w j * b j :=
    Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j).le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left ((hle i).lt_of_ne hne) (hw i)⟩
  exact hsum.ne he

-- @supports sys:chartDenominators sys:denominators
-- @proof sys:deleteZeros | 3068 | standard
/-- Keeping precisely the positive columns and their own diagonal rows
preserves normalization and positive diagonal, and a common denominator
for the retained values clears the entire sequence. -/
theorem retainPositive (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (ht : Triangular ls e)
    (hn : ∀ i, 0 ≤ ls i) (a : ℕ → ℕ) (ha : StrictMono a)
    (hr : Set.range a = {i | 0 < ls i}) :
    Triangular (ls ∘ a) (fun i j => e (a i) (a j)) ∧
      (CommonDenominator (ls ∘ a) → CommonDenominator ls) := by
  refine ⟨⟨fun i j => ht.1 _ _, fun i => ht.2.1 _, fun i => ?_⟩, ?_⟩
  · rw [← ht.2.2 (a i)]
    let f := fun j => e (a i) j * ls j
    change ∑ j ∈ Finset.range (i+1), f (a j) = ∑ j ∈ Finset.range (a i+1), f j
    rw [← Finset.sum_image ha.injective.injOn]
    apply Finset.sum_subset
    · intro j hj
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (ha.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp ht'))))
    · intro j hj hnj
      have hz : ls j = 0 := by
        by_contra hne
        have hmem : j ∈ Set.range a := hr.symm ▸ (show j ∈ {i | 0 < ls i} from (hn j).lt_of_ne (Ne.symm hne))
        obtain ⟨t, rfl⟩ := hmem
        apply hnj
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (ha.le_iff_le.mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))), rfl⟩
      simp [f, hz]
  · rintro ⟨N, hN, h⟩
    refine ⟨N, hN, fun i => ?_⟩
    rcases (hn i).eq_or_lt with hi | hi
    · exact ⟨0, by simp [← hi]⟩
    · have hmem : i ∈ Set.range a := by rw [hr]; exact hi
      obtain ⟨j, rfl⟩ := hmem
      exact h j

end BCHM.Bounded
end
end
