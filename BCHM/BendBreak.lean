module

public import BCHM.Quotient
public import BCHM.Bounded
public import BCHM.BendBreakSteps
import BCHM.Session1.BBRestriction
import BCHM.Session1.BBApproximate
import BCHM.Session1.BBFrobenius
import Mathlib.Tactic.Positivity
public import BCHM.Types.BendBreak
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace BB

-- @proof bb:average | 8833 | standard
/-- Disjoint lists of base orders of total weight at least e for each of m
marks and square sum at most twice d times e contain an order at most 2d/m. -/
theorem smallOrder {m r : ℕ} (hm : 0 < m) (d e : ℝ) (he : 0 < e)
    (b : Fin r → ℕ) (F : Fin m → Finset (Fin r))
    (hs : (∑ i, (b i : ℝ)^2) ≤ 2*d*e) (hl : ∀ i, e ≤ ∑ j ∈ F i, (b j : ℝ))
    (hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i, 0 < b i ∧ (m : ℝ)*b i ≤ 2*d := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd' : 0 ≤ 2*d := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun i _ => sq_nonneg (b i : ℝ)).trans hs) he
  have hl' : m * e ≤ ∑ i, (b i : ℝ) := by
    calc
      (m : ℝ) * e = ∑ _ : Fin m, e := by simp
      _ ≤ ∑ i, ∑ j ∈ F i, (b j : ℝ) := Finset.sum_le_sum fun i _ => hl i
      _ = ∑ j ∈ Finset.univ.biUnion F, (b j : ℝ) := by
        rw [Finset.sum_biUnion (fun i _ j _ hij => hd i j hij)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ => Nat.cast_nonneg _)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (ne_of_gt ((mul_pos hm' he).trans_le hl'))
  by_contra! h
  have hlt : 2*d * (∑ i, (b i : ℝ)) < m * (∑ i, (b i : ℝ)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      rcases Nat.eq_zero_or_pos (b i) with hi | hi
      · simp [hi]
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h i hi).le (Nat.cast_nonneg _)
    · refine ⟨j, hj, ?_⟩
      have hbj : 0 < (b j : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hj'.symm
      rw [sq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (h j (by exact_mod_cast hbj)) hbj
  exact (not_lt_of_ge (calc
    (m : ℝ) * (∑ i, (b i : ℝ)^2) ≤ m * (2*d*e) :=
      mul_le_mul_of_nonneg_left hs hm'.le
    _ = 2*d * (m * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl' hd')) hlt

variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
include alg hx hproj

-- @proof bb:blowup | 8833 | research
/-- Resolving the finite base locus of a marked pencil by point blowups
gives the square bound, one multiplicity budget per mark, and rational
images of bounded degree from the exceptional trees. -/
theorem resolvePencil (H : Divisor X) (ha : NV.VeryAmple H)
    {m : ℕ} {d : ℝ} (F : Pencil H m d) : BaseOrders H m d (sumDegree F.B) := by
  obtain ⟨R⟩ := resolveByPoints hx hproj ha F
  obtain ⟨hD,hL,hpos⟩ := movingSquare hx R ha
  refine ⟨R.r, R.b, R.through, R.positive, ?_, fun i => (markedOrders hx R i).ge, R.disjoint, ?_⟩
  · linarith
  intro i
  obtain ⟨j, _, hj, hle⟩ := descendant R.b R.near R.positive R.later
    (fun j => degree (R.exceptional j) R.L) (proximity hx R ha) i
  let C := R.exceptional j
  let f := C.f ≫ R.g
  have hdeg (D : Divisor C.T) (h : RestrictsCartier f H D) :
      degree C R.L = D.sum (fun _ a => a) :=
    (degreeRestriction C R.L (Session1.realCartier R.pull.2.1) R.normal).2 D
      ⟨1, fun _ => 1, fun _ => R.L, fun _ => D,
        fun _ => Session1.restrictCartierThrough hx R.pull h, by simp, by simp⟩
  have hnc : ∃ x y, f x ≠ f y := by
    by_contra! hf
    exact hj.ne (degreePullZero hx R.normal R.pull C hf).symm
  let D : Curve X := { C with f := f, overK := by unfold f; rw [Category.assoc, R.over, C.overK], nonconstant := hnc }
  obtain ⟨G, hG⟩ := Session1.restrictCartier_exists hx f ha.1
  have he : degree D H = degree C R.L :=
    ((degreeRestriction D H (Session1.realCartier ha.1) hx).2 G
      ⟨1, fun _ => 1, fun _ => H, fun _ => G, fun _ => hG, by simp, by simp⟩).trans
        (hdeg G hG).symm
  exact ⟨D, R.rational j, he.symm ▸ hj, he.trans_le hle⟩

-- @proof bb:break | 8833 | hard
/-- A nonconstant pencil of fixed-bundle maps fixing m positive marked points
produces one rational curve of degree at most twice the source degree over m. -/
theorem breakPencil (H : Divisor X) (ha : NV.VeryAmple H)
    {m : ℕ} (hm : 0 < m) {d : ℝ} (F : Pencil H m d) :
    ∃ R : Curve X, R.Rational ∧ 0 < degree R H ∧ m * degree R H ≤ 2*d := by
  obtain ⟨r, b, F', _, hs, hl, hd, hR⟩ := resolvePencil hx hproj H ha F
  obtain ⟨i, _, hi⟩ := smallOrder hm d _ F.varies b F' hs hl hd
  obtain ⟨R, hr, hpos, hle⟩ := hR i
  exact ⟨R, hr, hpos, (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)).trans hi⟩

-- @proof bb:equations | 8833 | frontier
/-- The fixed-line-bundle equation count on a smooth source of genus g gives
a moving pencil after imposing m marked values if the expected dimension
minus the genus is positive. The image of the original curve must be smooth
in the ambient variety. -/
theorem markedPencil (n : ℕ) (hd : topologicalKrullDim X.S = n)
    (C : Curve X) (K H : Divisor X) (d : ℝ) (hk : CanonicalDegree C K (-d))
    (ha : NV.VeryAmple H) (J : Divisor C.T) (hj : IsCanonical J)
    (m : ℕ) (hm : (n : ℝ)*m + hZero J < d + n * (1 - (hZero J : ℝ))) :
    Nonempty (Pencil H m (degree C H)) := by
  obtain ⟨N, h, b, P, _, hdeg, a, ha'⟩ := presentBundle hx hproj C ha
  have hr := countLocalEquations P hx hproj hk.2.1
  have hnum := countParameters d (hZero J) P.normalDimension
    (normalSectionBound P hx hproj hd K d hk J hj) hm
  have hproper := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have hjac := LocallyOfFiniteType.jacobsonSpace C.T.toSpec
  have hinf : Infinite (closedPoints C.T.S) := by
    by_contra! hfin
    have := JacobsonSpace.discreteTopology (show (closedPoints C.T.S).Finite from hfin)
    have hle := topologicalKrullDim_zero_of_discreteTopology C.T.S
    rw [C.dim] at hle
    exact not_le_of_gt zero_lt_one hle
  have hc (x : closedPoints C.T.S) : Order.coheight x.val = 1 := by
    have he : closure {x.val} ≠ Set.univ := by
      rw [(mem_closedPoints_iff.mp x.property).closure_eq]
      intro h
      have hfin : (closedPoints C.T.S).Finite :=
        (Set.finite_singleton x.val).subset (by rw [h]; exact Set.subset_univ _)
      exact @Infinite.false _ hfin hinf
    have hlt : x.val < genericPoint C.T.S :=
      QuasiSober.val_lt_genericPoint_of_closure_ne_univ he ⟨_, Set.mem_singleton _⟩
    have hle : (Order.coheight x.val : WithBot ℕ∞) ≤ 1 := by
      rw [← C.dim, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    exact le_antisymm (by exact_mod_cast hle)
      (le_trans (le_add_self) (Order.coheight_add_one_le hlt))
  let j : closedPoints C.T.S ↪ Prime C.T := ⟨fun x => ⟨_, hc x⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun y : Prime C.T => y.val) he)⟩
  let S : Fin m ↪ Prime C.T := (Fin.valEmbedding.trans (Infinite.natEmbedding _)).trans j
  obtain ⟨I, hI, hlocal⟩ := imposeMarks P hx hproj hd hk.2.1 S a ha' _ hr
  obtain ⟨T⟩ := cutParameterCurve P.z I hI.2.1 _ hlocal hnum
  obtain ⟨F, _, _⟩ := pencilFromCurve P hx hproj S a ha' I hI T
  rw [← hdeg]
  exact ⟨F⟩

variable {p : ℕ} [ch : CharP k p] (hp : p.Prime)
include ch hp

-- @proof bb:frobenius | 8833 | hard
/-- Precomposition with an iterated relative Frobenius leaves the genus
unchanged and multiplies the canonical and polarization degrees by its degree. -/
theorem frobeniusCurve (C : Curve X) (K H : Divisor X) (d : ℝ)
    (hk : CanonicalDegree C K d) (hc : Cartier H) (e : ℕ)
    (J : Divisor C.T) (hj : IsCanonical J) :
    ∃ (R : Curve X) (J' : Divisor R.T), IsCanonical J' ∧ hZero J' = hZero J ∧
      CanonicalDegree R K ((p : ℝ)^e*d) ∧ degree R H = (p : ℝ)^e * degree C H := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero =>
    refine ⟨C,J,hj,rfl,?_,?_⟩
    · simpa using hk
    · simp
  | succ e ih =>
    obtain ⟨R, J', hj', hg, hk', he⟩ := ih
    obtain ⟨T, J'', hj'', hg', hk'', he'⟩ :=
      singleFrobenius p hx R K H _ hk' hc J' hj'
    refine ⟨T, J'', hj'', hg'.trans hg, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact hk''
    · rw [he', he, pow_succ', mul_assoc]

-- @proof CTX5.3:length | 8833 | research
/-- Quantitative bend-and-break in the required form. For a curve in the smooth
locus with anticanonical degree d positive and a very ample H, any rational
strict upper bound on 2n times its H-degree divided by d is beaten by the
H-degree of some nonconstant rational curve. -/
theorem quantitative (n : ℕ) (hd : topologicalKrullDim X.S = n)
    (C : Curve X) (K H : Divisor X) (d : ℝ) (hk : CanonicalDegree C K (-d))
    (hpos : 0 < d) (ha : NV.VeryAmple H) (l : ℚ)
    (hl : 2*n*degree C H < (l : ℝ)*d) :
    ∃ R : Curve X, R.Rational ∧ 0 < degree R H ∧ degree R H < l := by
  obtain ⟨J, hj⟩ := canonicalExists C.T C.normal
  have bound (e m : ℕ) (hm : 0 < m)
      (hs : (n : ℝ)*m + hZero J < (p : ℝ)^e*d + n*(1-(hZero J : ℝ))) :
      ∃ R : Curve X, R.Rational ∧ 0 < degree R H ∧
        m * degree R H ≤ 2*((p : ℝ)^e*degree C H) := by
    obtain ⟨C', J', hj', hgen, hk', he⟩ := frobeniusCurve hx hproj hp C K H (-d) hk ha.1 e J hj
    rw [mul_neg] at hk'
    rw [← hgen] at hs
    obtain ⟨F⟩ := markedPencil hx hproj n hd C' K H _ hk' ha J' hj' m hs
    rw [← he]
    exact breakPencil hx hproj H ha hm F
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdH : 0 < degree C H := by
    obtain ⟨e, he⟩ := pow_unbounded_of_one_lt
      (((n : ℝ) + hZero J - n*(1-(hZero J : ℝ)))/d) hp'
    obtain ⟨R, _, hr, hle⟩ := bound e 1 Nat.one_pos (by
      rw [Nat.cast_one]; linarith [(div_lt_iff₀ hpos).mp he])
    rw [Nat.cast_one, one_mul] at hle
    exact pos_of_mul_pos_right (pos_of_mul_pos_right (hr.trans_le hle) (by norm_num))
      (pow_nonneg (Nat.cast_nonneg p) e)
  have hl' : 0 < (l : ℝ) := pos_of_mul_pos_left
    ((mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hdH.le).trans_lt hl) hpos.le
  have hgap : 0 < (l : ℝ)*d - 2*n*degree C H := sub_pos.mpr hl
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt
    (((l : ℝ) * (n + hZero J - n*(1-(hZero J : ℝ)))) / (l*d - 2*n*degree C H)) hp'
  let u := 2*((p : ℝ)^e*degree C H) / (l : ℝ)
  let m := ⌊u⌋₊ + 1
  have hu : 0 ≤ u := div_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (Nat.cast_nonneg p) e) hdH.le)) hl'.le
  have hm : u < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one u
  have hm' : (m : ℝ) ≤ u+1 := by simpa [m] using Nat.floor_le hu
  have hmu := (le_div_iff₀ hl').mp (show (m : ℝ)-1 ≤ u by linarith)
  have hs : (n : ℝ)*m + hZero J < (p : ℝ)^e*d + n*(1-(hZero J : ℝ)) := by
    apply lt_of_mul_lt_mul_left _ hl'.le
    linarith only [(div_lt_iff₀ hgap).mp he, mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg n)]
  obtain ⟨R, hr, hpos', hle⟩ := bound e m (Nat.succ_pos _) hs
  exact ⟨R, hr, hpos', lt_of_mul_lt_mul_left (hle.trans_lt ((div_lt_iff₀ hl').mp hm))
    (Nat.cast_nonneg m)⟩

-- @proof bb:limit | 8833 | research
/-- If a nef class vanishes on a smooth-locus curve and its positive ample
degree is bounded by the anticanonical degree, approximation and discreteness
give a rational null curve of ample degree at most twice the dimension. -/
theorem rationalNull (n : ℕ) (hd : topologicalKrullDim X.S = n)
    (C : Curve X) (K L A : Divisor X) (d : ℝ) (hk : CanonicalDegree C K (-d))
    (ha : AbsAmple A) (hl : AbsNef L) (h0 : degree C L = 0)
    (hbound : degree C A ≤ d) :
    ∃ R : Curve X, R.Rational ∧ degree R L = 0 ∧ 0 < degree R A ∧ degree R A ≤ 2*n := by
  have hA := positiveAmple hx ha
  have hd' : 0 < d := (hA C).trans_le hbound
  obtain ⟨Y, π, hy, hp', hπ⟩ := ha
  have hf := boundedCurveClasses π hp' hx A hπ (2*n + 1)
  obtain ⟨u, hu, hu'⟩ := finiteGap (fun α : CurveClass X => α A) _ hf (2*n)
  obtain ⟨v, hv, hv'⟩ := finiteGap (fun α : CurveClass X => α L) _ hf 0
  let δ := min u 1
  have hδ : 0 < δ := lt_min hu one_pos
  let t := (2*(n : ℝ) + 1) / v
  have ht : 0 < t := div_pos (by positivity) hv
  let B := A + t • L
  have hB : AbsAmple B := by
    have hn := Session1.realSmul hl.1 t
    refine ⟨Y, π, hy, hp', ampleAddNef π hp' hx _ _ hπ
      ((nefCurveCriterion π hp' hx _ hn).mpr (fun R _ => ?_))⟩
    rw [Session1.degree_smul hx R hl.1]
    exact mul_nonneg ht.le (hl.2 R)
  have heq (R : Curve X) : degree R B = degree R A + t * degree R L :=
    linearDegree hx R _ _ _ (Session1.ampleReal hπ) hl.1
  have hlt : 2*n*degree C B < (2*n+δ)*d := by
    rw [heq, h0, mul_zero, add_zero, add_mul]
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_pos hδ hd')
  obtain ⟨G, m, hG, hm, hupper, hlower⟩ := approximateAmple hx hproj hB C (2*n)
    ((2*n+δ)*d) (by positivity) hlt
  rw [← mul_assoc m] at hupper
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ((div_lt_iff₀ hd').mpr hupper)
  obtain ⟨R,hrat,_,hr⟩ := quantitative hx hproj hp n hd C K G d hk hd' hG q
    ((div_lt_iff₀ hd').mp hq)
  have hR := (mul_lt_mul_iff_right₀ hm).mp ((hlower R).trans_lt (hr.trans hq'))
  rw [heq] at hR
  have hA' : degree R A < 2*n+δ :=
    (le_add_of_nonneg_right (mul_nonneg ht.le (hl.2 R))).trans_lt hR
  have hmem : R.cls ∈ {α | ∃ C : Curve X,
      C.Vertical π ∧ α = C.cls ∧ degree C A ≤ 2*n+1} :=
    ⟨R, fun _ _ => Y.toSpec.homeomorph.injective (Subsingleton.elim _ _),
      rfl, hA'.le.trans (add_le_add_right (min_le_right u 1) _)⟩
  have hRA : R.cls A = degree R A := by simp [Curve.cls, Session1.ampleReal hπ]
  have hRL : R.cls L = degree R L := by simp [Curve.cls, hl.1]
  refine ⟨R, hrat, le_antisymm ?_ (hl.2 R), hA R, ?_⟩
  · by_contra! h
    have he := hv' R.cls hmem (by rwa [hRL])
    rw [zero_add, hRL] at he
    have hh := mul_le_mul_of_nonneg_left he ht.le
    rw [show t * v = 2*n+1 by exact div_mul_cancel₀ _ hv.ne'] at hh
    linarith only [hh, hR, hA R, show δ ≤ 1 from min_le_right _ _]
  · by_contra! h
    have he := hu' R.cls hmem (by rwa [hRA])
    rw [hRA] at he
    exact (not_lt_of_ge ((add_le_add_right (show δ ≤ u from min_le_left _ _) _).trans he)) hA'

end BB

end BCHM
end
end
