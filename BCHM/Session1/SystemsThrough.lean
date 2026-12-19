module

public import BCHM.Adjunction
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import BCHM.SystemsSteps
public import BCHM.Session1.SystemsProgram
import BCHM.Session1.SystemsACC
import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsJet
import BCHM.Session1.SystemsOrdinary
public import BCHM.Session1.SystemsThresholdFloor
public import BCHM.Session1.SystemsIncidenceAffine
import BCHM.Session1.SystemsMarked
import BCHM.Session1.SystemsRankCurve
import BCHM.Session1.SystemsIndexUniform
public import BCHM.Session1.SystemsTerminal
import BCHM.Session1.SystemsSpecial
import BCHM.Session1.SystemsCodes
import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsRatio
import BCHM.Session1.SystemsLimit
import BCHM.Session1.SystemsAlphaBound
import BCHM.Session1.SystemsVerticalBuild
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsCoefficient
import BCHM.Session4.StagePoint
import BCHM.Session4.DirRepresentative
import BCHM.Session1.SystemsTransport
import BCHM.Session1.SystemsMix
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session1.SystemsFraction
import BCHM.Session1.SystemsGap
import Mathlib.Topology.Order.IsLUB
public import BCHM.Types.Systems
public import Mathlib.Algebra.Group.Submonoid.Pointwise
public import Mathlib.Data.Finset.MulAntidiagonal
public import Mathlib.Data.Nat.Nth

/-!
# Horizontal coefficients, simultaneous shifts and leading systems

Program-dependent statements for §§6–7 have an explicit bound on
the dimensions in which the program is available. In a floor argument
in dimension n this bound is at most n − 1. The original versions are
recovered in BCHM.Systems. Bounds precede the quantifiers over fields.
All thresholds
are finite by definition when they occur as a real number. Lists of length m + 1
are indexed by Fin (m + 1), including the distinguished column zero.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z W : Variety k}
attribute [local instance] Variety.scalars

private theorem DCC.isPWO {I : Set ℚ} (hI : DCC I) : I.IsPWO :=
  Set.isPWO_iff_isWF.mpr (Set.isWF_iff_no_descending_seq.mpr
    fun f hf hm => hI.2 f hm hf)

private theorem DCC.sums {I : Set ℚ} (hI : DCC I) :
    (AddSubmonoid.closure I : Set ℚ).IsPWO :=
  hI.isPWO.addSubmonoid_closure (fun _ hx => (hI.1 hx).1)

-- @proof coeff:weighted | 1885 | standard
/-- A positive coefficient in a sum of elements of a rational DCC set,
with positive integral multiplicities and fixed total, has only finitely many values. -/
theorem finiteWeightedTerms (I : Set ℚ) (hI : DCC I) (q : ℚ) :
    Set.Finite {t | ∃ (n : ℕ) (b : Fin n → ℚ) (w : Fin n → ℕ),
      (∀ i, b i ∈ I ∧ 0 < b i ∧ 0 < w i) ∧
      ∑ i, (w i : ℚ) * b i = q ∧ t ∈ Set.range b} := by
  let C := AddSubmonoid.closure I
  have hf := (Finset.antidiagonal hI.isPWO hI.sums q).finite_toSet.image Prod.fst
  apply hf.subset
  rintro _ ⟨n, b, w, hp, he, i, rfl⟩
  let x := ∑ j ∈ Finset.univ.erase i, (w j : ℚ) * b j
  have hmul (j) (m : ℕ) : (m : ℚ) * b j ∈ C := by
    rw [← nsmul_eq_mul]
    exact C.nsmul_mem (AddSubmonoid.subset_closure (hp j).1) _
  refine ⟨(b i, ((w i - 1 : ℕ) : ℚ) * b i + x),
    Finset.mem_antidiagonal.mpr ⟨(hp i).1, ?_, ?_⟩, rfl⟩
  · exact C.add_mem (hmul i _) (C.sum_mem fun j _ => hmul j _)
  · rw [← he, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    change b i + (((w i - 1 : ℕ) : ℚ)*b i + x) = (w i : ℚ)*b i + x
    rw [Nat.cast_sub (hp i).2.2, Nat.cast_one]
    ring

set_option maxHeartbeats 800000 in
-- @proof coeff:diff | 1896 | standard
/-- Different coefficients from a rational DCC set again satisfy DCC.
Repeated entries encode the integral weights. -/
theorem differentDCC (I : Set ℚ) (hI : DCC I) : DCC (differentCoefficients I) := by
  have hfull : differentCoefficients I ⊆ Set.Icc 0 1 := by
    rintro t (rfl | ⟨m, n, b, hm, hb, hs, rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => (hI.1 (hb i)).1
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    exact ⟨sub_nonneg.mpr ((div_le_self (sub_nonneg.mpr hs) hm').trans
      (sub_le_self _ hsum)), sub_le_self _ (div_nonneg (sub_nonneg.mpr hs) (by positivity))⟩
  refine ⟨hfull, fun a ha hs => ?_⟩
  have hex (i : ℕ) : ∃ m : ℕ, ∃ t ∈ AddSubmonoid.closure I, 0 < m ∧ t ≤ 1 ∧
      a (i+1) = 1 - (1-t) / (m : ℚ) := by
    rcases ha (i+1) with he | ⟨m, n, b, hm, hb, ht, he⟩
    · exact False.elim ((lt_of_lt_of_le (hs (Nat.lt_succ_self i)) (hfull (ha i)).2).ne he)
    · exact ⟨m, ∑ j, b j, (AddSubmonoid.closure I).sum_mem
        (fun j _ => AddSubmonoid.subset_closure (hb j)), hm, ht, he⟩
  choose m t hm ht using hex
  obtain ⟨g, hg⟩ := hI.sums.exists_monotone_subseq (f := t) hm
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (m ∘ g)
  have hlt := hs (Nat.succ_lt_succ (g.strictMono hij))
  rw [(ht (g i)).2.2, (ht (g j)).2.2] at hlt
  apply hlt.not_ge
  have hmij : (m (g i) : ℚ) ≤ m (g j) := Nat.cast_le.mpr hle
  have hmi : 0 < (m (g i) : ℚ) := by exact_mod_cast (ht (g i)).1
  have htij : 1 - t (g j) ≤ 1 - t (g i) := sub_le_sub_left (hg hij.le) _
  exact sub_le_sub_left (div_le_div₀ (sub_nonneg.mpr (ht (g i)).2.1) htij hmi hmij) _

/-- After shrinking a positive dimensional base, a Fano type contraction with
rational lc completion admits a model unchanged away from a smooth base divisor.
Its inverse image is supported on one relatively rationally trivial prime and adding
that prime to the horizontal transform preserves log canonicity. -/
theorem singleVerticalPrimeOfThrough [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ Z.S) (K C : Divisor X) (hr : InRange p X)
    {d : ℕ} (pr : Through.{u} p d) (hd : topologicalKrullDim X.S ≤ d)
    (hbase : 0 < topologicalKrullDim Z.S) (hrel : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    (hf : Contraction π) (hq : QFactorial X) (hft : FanoType π)
    (hc : Completion π K C) : SingleVertical π C := by
  exact Vertical.build hp hr pr hd hbase hf hq hft hc


open Marked in
set_option maxHeartbeats 1300000 in
private theorem markedValue {p d : ℕ} {I J : Set ℚ} {v : ℚ}
    (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1)) (hi : DCC I)
    (hsmall : {w | HorizontalValue.{u} p d I w} ⊆ J)
    (h : {w | HorizontalValue.{u} p d (BranchCodes (insert 1 I)) w} ⊆ J)
    (hv1 : v < 1) (hm : HorizontalValue.{u} p (d+1) I v) :
    Reduces (insert 1 I) J v ∨ AbsoluteValueAtRankOne.{u} p (d+1) I v := by
  obtain ⟨k,hk,halg,hchar,X,Z,π,K,B,P,hd,hπ,hc,hI,hP,hv,he⟩ := hm
  by_cases hs : topologicalKrullDim X.S ≤ d
  · exact Or.inl (Or.inl (hsmall ⟨k,hk,halg,hchar,X,Z,π,K,B,P,hs,hπ,hc,hI,hP,hv,he⟩))
  have hd' : topologicalKrullDim X.S = ↑(d+1 : ℕ) := by
    obtain ⟨a,ha⟩ := Session4.dimensionNatural X
    rw [ha] at hs hd ⊢
    have h1 : ¬a ≤ d := by exact_mod_cast hs
    have h2 : a ≤ d+1 := by exact_mod_cast hd
    exact_mod_cast (show a = d+1 by omega)
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,hd.trans_lt
    (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  obtain ⟨Y,U,f,L,G,C,Q,hY,hlt,hq,hg,hR,ha,hl,hQ,_,heQ⟩ :=
    coefficientMori hp hX pr hd hπ hc hI hP hv he
  have hc' := hl.2.1
  have hr' : InRange p Y := ⟨hX.1,hY.trans_lt hX.2⟩
  have hdY := hY.le.trans hd
  by_cases hdim : topologicalKrullDim Y.S = topologicalKrullDim U.S + 1
  · exact Or.inl (curveCode hl.1 hdim hc' hl.2.2.1 hQ hv heQ)
  have hrel : topologicalKrullDim U.S + 1 < topologicalKrullDim Y.S := by
    obtain ⟨a,ha⟩ := Session4.dimensionNatural Y
    obtain ⟨b,hb⟩ := Session4.dimensionNatural U
    rw [ha,hb] at hlt hdim ⊢
    have h1 : b < a := by exact_mod_cast hlt
    have h2 : a ≠ b + 1 := by exact_mod_cast hdim
    exact_mod_cast (show b + 1 < a by omega)
  by_cases hu : ∃ R, C R = 1
  · obtain ⟨R,hR'⟩ := hu
    exact Or.inl (ampleCode hp hr' h hi hv hv1 hdY hq hrel ha hl hR')
  have hlt' (R) : C R < 1 := (hc'.2.1.2.bound R).lt_of_ne (not_exists.mp hu R)
  have hkg := Directed.klt_empty_floor hp hg (by
    intro R hR'
    rcases hl.2.2.2 R with e|⟨e,_⟩
    · exact (hlt' R).ne (e.trans hR')
    exact zero_ne_one (e.symm.trans hR'))
  by_cases hklt : KltPair L C
  · have hrG := loweredRational hl
    by_cases hz : 0 < topologicalKrullDim U.S
    · have hs' := singleVerticalPrimeOfThrough hp f L C hr' pr hdY hz hlt hl.1 hq ⟨L,G,hkg,hrG,ha⟩ hc'
      exact Or.inl (verticalCode hp hr' h (unitDCC hi) (Or.inl rfl) hv hdY hlt
        hc' hl.2.2.1 hQ heQ hs')
    have hu' : IsIso U.toSpec := by
      apply BPF.pointStructureIso
      obtain ⟨b,hb⟩ := Session4.dimensionNatural U
      exact le_antisymm (le_of_not_gt hz) (by rw [hb];exact Nat.cast_nonneg _)
    have hK := bareAmple hg.1.2.1.1 hu' hl.1 hq hR ha hg.1.1 hrG
    refine Or.inr ⟨k,hk,halg,hchar,Y,U,f,L,C,Q,hY.trans hd',
      ⟨hu',hl.1,hR,hq,hK,hklt,?_,hc'.2.2⟩,hv,heQ⟩
    intro R hR'
    obtain ⟨c,hc'',he'⟩ := hl.2.2.1 R hR'
    exact ⟨c,hc''.resolve_left (fun e => (hlt' R).ne (by simp [he',e])),he'⟩
  exact Or.inl (lcCode hp hr' pr h hi hv hdY hq hkg hl hlt' hklt)

section
variable {p d : ℕ}

/-- Assuming horizontal finiteness in lower dimension, a strictly increasing
sequence of horizontal coefficients of completions reduces after passage to
a subsequence to absolute rank-one klt completions. -/
theorem reduceToRankOneOfThrough (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hd : DCC I) (v : ℕ → ℚ) (hm : StrictMono v)
    (hv : ∀ i, HorizontalValue.{u} p (d+1) I (v i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ i, AbsoluteValueAtRankOne.{u} p (d+1) I (v (a i)) := by
  let J := {w | HorizontalValue.{u} p d I w}
  let T := {w | HorizontalValue.{u} p d (Marked.BranchCodes (insert 1 I)) w}
  have hJ : J.Finite := ih I hd
  have hT : T.Finite := ih _ (Marked.branchDCC (Marked.unitDCC hd))
  apply Marked.absoluteTail hd (hJ.union hT) hm
  intro i
  have hv1 : v i < 1 := by
    have hle : v (i+1) ≤ 1 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,P,_,_,hc,_,_,_,he⟩ := hv (i+1)
      have h := hc.2.1.2.bound P
      rw [he] at h
      exact_mod_cast h
    exact (hm (Nat.lt_succ_self i)).trans_le hle
  exact markedValue hp hr pr hd Set.subset_union_left Set.subset_union_right hv1 (hv i)

end

/-- The induction step uses the horizontal theorem only up to dimension d.
This form is available inside the proof of finiteness in dimension d + 1. -/
private theorem boundedIndexStep {p d : ℕ} (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hI : DCC I) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
      (π : X.S ⟶ Z.S) (K B : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ),
      topologicalKrullDim X.S = ↑(d+1 : ℕ) → RankOneCompletion π K B I →
      (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) →
      PrimitiveDegree π w → w (-K) ≤ M := by
  cases d with
  | zero =>
    refine ⟨2,?_⟩
    intro k hk ha hc X Z π K B w hd h _ hw
    have hd' : topologicalKrullDim X.S = 1 := by simpa using hd
    simpa using RankCurve.index hd' h hw
  | succ n =>
    obtain ⟨α,ha,hα⟩ := Alpha.uniformAlphaStep hp hr pr ih differentDCC I hI
    obtain ⟨M,hM⟩ := Index.large_bound.{u} p n hp α ε ha hε
    refine ⟨M,?_⟩
    intro k hk halg hchar X Z π K B w hd h he hw
    exact hM k X Z π K B w I hd h he (fun D => hα k X Z π K B D hd.le h) hw

private theorem horizMem {p d : ℕ} {I : Set ℚ} {v : ℚ}
    (h : HorizontalValue.{u} p d I v) : v ∈ I := by
  obtain ⟨k,_,_,_,X,Z,π,K,B,P,_,_,_,hi,_,hp,he⟩ := h
  obtain ⟨q,hq,hq'⟩ := hi P (by rw [he]; exact (Rat.cast_pos.mpr hp).ne')
  rwa [show v = q from Rat.cast_injective (he.symm.trans hq')]

private theorem horizEnlarge {p d : ℕ} {I J : Set ℚ} {v : ℚ}
    (h : HorizontalValue.{u} p d I v) (hij : I ⊆ J) : HorizontalValue.{u} p d J v := by
  obtain ⟨k,hk,ha,hp,X,Z,π,K,B,P,hd,hπ,h,hi,hh,hv,he⟩ := h
  refine ⟨k,hk,ha,hp,X,Z,π,K,B,P,hd,hπ,h,fun Q hn => ?_,hh,hv,he⟩
  obtain ⟨q,hq,e⟩ := hi Q hn
  exact ⟨q,hij hq,e⟩

private theorem marginCoefficient {p j : ℕ} [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hr : max 5 j < p) (pr : Through.{u} p j) {I : Set ℚ} {π : X.S ⟶ Z.S}
    {K B : Divisor X} (hd : topologicalKrullDim X.S = j)
    (h : RankOneCompletion π K B I)
    (hw : IsNormal W.S) (a : Modification W X) (P : Prime W) {δ : ℝ}
    (hδ : LogDiscrepancy a K 0 P δ) (hle : δ < 1) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧ 1 - δ ≤ q ∧
      HorizontalValue.{u} p j (insert q I) q := by
  have hk := h.2.2.2.2.2.1
  have hc := realCartierOfFactorial h.2.2.2.1 B
  obtain ⟨t,ht,_⟩ := pullbackCoeffUnique hk.1.1 hw a P B hc
  have ht' := coeffNonneg hk.1.1 hw hc hk.2.1 ht
  obtain ⟨d,hd',he⟩ := discPositive hk hw a P
  have e : d = δ-t := discUnique hk.1 hw he (by simpa using discSub hδ ht)
  have hle' : d ≤ δ := e.le.trans (sub_le_self _ ht')
  have hx : InRange p X := ⟨(max_lt_iff.mp hr).1,by rw [hd]; exact_mod_cast (max_lt_iff.mp hr).2⟩
  obtain ⟨Y,ρ,L,G,Q,hdY,hρ,hc,hq,hQ,hi⟩ :=
    extractCoefficient hp hx pr hd.le h hw a P he (hle'.trans_lt hle)
  obtain ⟨q,hq'⟩ := hc.1 Q
  rw [hQ] at hq'
  have hq0 : 0 < q := Rat.cast_pos.mp (hq' ▸ sub_pos.mpr (hle'.trans_lt hle))
  refine ⟨q,hq0,?_,by linarith,k,inferInstance,inferInstance,inferInstance,Y,Z,ρ,L,G,Q,
    (hdY.trans hd).le,hρ,hc,fun R hn => ?_,hq,hq0,hQ.trans hq'⟩
  · exact_mod_cast (show (q : ℝ) < 1 by linarith)
  rcases hi R hn with e | ⟨r,hr,er⟩
  · exact ⟨q, Set.mem_insert q I,e.trans hq'⟩
  · exact ⟨r,Set.mem_insert_of_mem q hr,er⟩

private theorem indexedWeights [IsAlgClosed k] {π : X.S ⟶ Z.S} {K B : Divisor X}
    {I : Set ℚ} (h : RankOneCompletion π K B I) {w : Divisor X →ₗ[ℝ] ℝ}
    (hw : PrimitiveDegree π w) (hp : ∀ P : Prime X, 0 < w P.divisor)
    {M : ℕ} (hle : w (-K) ≤ M) {P : Prime X} {t : ℚ} (ht : 0 < t) (he : B P = t) :
    ∃ q : ℕ, q ≤ M ∧ ∃ (n : ℕ) (b : Fin n → ℚ) (r : Fin n → ℕ),
      (∀ i, b i ∈ I ∧ 0 < b i ∧ 0 < r i) ∧
      ∑ i, (r i : ℚ) * b i = q ∧ t ∈ Set.range b := by
  obtain ⟨_,hπ,_,_,ha,hk,hi,m,hm,hr⟩ := h
  have h0 : w (K+B) = 0 := by
    refine (hw.2.2.1 _).mpr (numericalOfLinear π hπ.1 hk.1.1 _ _ ?_)
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • (K+B-0),fun _ => hr,?_⟩
    rw [Finset.univ_unique, Finset.sum_singleton, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)]
  have hpos := hw.2.2.2 _ ha
  obtain ⟨z,hz⟩ := hw.1 _ (integralNegative (integralCanonical hk.1.2.1))
  have hz' : 0 < z := by rw [hz] at hpos; exact_mod_cast hpos
  let q := z.toNat
  have hq : w (-K) = q := by rw [hz,show (q : ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hz'.le]
  have hB : w B = q := by rw [map_add] at h0; rw [← hq,map_neg]; linarith
  let e := B.support.equivFin
  have hrR (R : B.support) : ∃ r : ℕ, 0 < r ∧ w R.val.divisor = r := by
    obtain ⟨a,ha⟩ := hw.1 _ (integralPrime R.val)
    have ha' : 0 < a := by have g := hp R.val; rw [ha] at g; exact_mod_cast g
    exact ⟨a.toNat,by omega, by rw [ha]; exact_mod_cast (Int.toNat_of_nonneg ha'.le).symm⟩
  choose r hr hr' using hrR
  choose b hb hb' using fun R : B.support => hi R.val (Finsupp.mem_support_iff.mp R.property)
  refine ⟨q,by rw [hq] at hle; exact_mod_cast hle,_,fun i => b (e.symm i),fun i => r (e.symm i),
    fun i => ⟨hb _,?_,hr _⟩,?_,?_⟩
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [← hb']
    exact lt_of_le_of_ne (hk.2.1 _) (Ne.symm (Finsupp.mem_support_iff.mp (e.symm i).property))
  · have hsum : (∑ i, (r (e.symm i) : ℝ) * b (e.symm i)) = (q : ℝ) := by
      rw [Equiv.sum_comp e.symm (fun i => (r i : ℝ) * b i),← hB]
      calc
        _ = ∑ R : B.support, w (B R.val • R.val.divisor) := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [map_smul, smul_eq_mul,hr',hb',mul_comm]
        _ = w B := by
          rw [← map_sum, Finset.sum_coe_sort B.support (fun R => B R • R.divisor)]
          congr 1
          ext R
          rw [Finset.sum_apply',Finset.sum_eq_single R]
          · simp [Prime.divisor]
          · intro Q _ hne
            simp [Prime.divisor,hne]
          · intro h
            simp [Finsupp.notMem_support_iff.mp h]
    exact_mod_cast hsum
  · let R : B.support := ⟨P,Finsupp.mem_support_iff.mpr (by rw [he]; exact (Rat.cast_pos.mpr ht).ne')⟩
    refine ⟨e R,?_⟩
    change b (e.symm (e R)) = t
    rw [e.symm_apply_apply]
    exact Rat.cast_injective ((hb' R).symm.trans he)


open Marked in
set_option maxHeartbeats 1200000 in
private theorem uniformPair {p d : ℕ} (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hi : DCC I) :
    ∃ a : ℚ, a < 1 ∧ ∀ v y, PairValue.{u} p (d+1) I v y → a < v → y ≤ a := by
  obtain ⟨t,ht,hdet⟩ := uniformDetected ih hi
  obtain ⟨g,hg,hg',hlog⟩ := Gap.ofLower hp hr pr (fun _ J hJ => by simpa using ih J hJ)
    differentDCC (unitDCC hi)
  have hgap : RoundGap.{u} p (d+1) I g := ⟨hg,hg',hlog⟩
  have ht' : (t:ℝ) < 1 := by exact_mod_cast ht
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show max (1-g) (max (1/2) ((1+(t:ℝ))/2)) < 1
    by rw [max_lt_iff,max_lt_iff]; constructor <;> [linarith; constructor <;> linarith])
  obtain ⟨hga,ha⟩ := max_lt_iff.mp ha
  obtain ⟨ha,hat⟩ := max_lt_iff.mp ha
  refine ⟨a,by exact_mod_cast ha',?_⟩
  rintro v y ⟨_,_,_,_,k,hk,halg,hchar,X,U,π,K,C,P,Q,hd,hz,hf,hq,hklt,hc,hI,hne,hP,hQ⟩ hav
  by_contra! hay
  have hv : (a:ℝ) < v := by exact_mod_cast hav
  have hy : (a:ℝ) < y := by exact_mod_cast hay
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,by rw [hd];exact_mod_cast (max_lt_iff.mp hr).2⟩
  obtain ⟨B,hdlt,hm,hn⟩ := lowerTwo (ha.trans hv) (ha.trans hy) hz hq hf hklt hc hI hne hP hQ
  obtain ⟨Y,Z,f,L,G,F,hY,hlt,hqY,hG,hR,hamp,hmarks,hround⟩ :=
    twoMori hp hX pr hgap (hga.trans hv).le (hga.trans hy).le hd.le hq hdlt hm hn
  have hY' : InRange p Y := ⟨hX.1,hY.trans_lt hX.2⟩
  obtain ⟨q,hq0,hq1,hqle,hcode⟩ := twoCode hp hY' pr (hY.trans hd).le hlt hqY hG hR hamp
    hmarks hround (ha.trans hv) (ha.trans hy)
    (fun hpos => singleVerticalPrimeOfThrough hp f L F hY' pr (hY.trans hd).le hpos hlt hmarks.1 hqY
      ⟨L,G,hG,(twoEffect hmarks).2.2,hamp⟩ hmarks.2.1)
  have he := hqle.trans (hdet q hq0 hq1 hcode)
  exact (show t < v+y-1 by exact_mod_cast (show (t:ℝ) < (v:ℝ)+y-1 by linarith)).not_ge he

section
open Filter
open scoped Topology
variable {p d : ℕ}

/-- Rank-one klt completion coefficients cannot approach one from below.
The induction hypothesis is imposed only on completions of lower dimension. -/
theorem noUnitLimitOfThrough (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hd : DCC I) (v : ℕ → ℚ)
    (hv : ∀ i, AbsoluteValueAtRankOne.{u} p (d+1) I (v i)) :
    ¬ Tendsto v atTop (𝓝 1) := by
  intro ht
  obtain ⟨a,ha,hpair⟩ := Marked.twoMargin hd (uniformPair hp hr pr ih)
  have ha' : (a:ℝ) < 1 := by exact_mod_cast ha
  let ε : ℝ := min 1 (1-(a:ℝ))
  have hε : 0 < ε := lt_min zero_lt_one (sub_pos.mpr ha')
  obtain ⟨M,hM⟩ := boundedIndexStep.{u} hp hr pr ih I hd ε hε
  have hfin := (Finset.range (M+1)).finite_toSet.biUnion (fun q _ =>
    finiteWeightedTerms I hd (q : ℚ))
  have hclosed := (hfin.inter_of_left (Set.Iio 1)).isClosed
  have he := hclosed.mem_of_tendsto ht
  apply (show (1:ℚ) ∉ Set.Iio 1 by simp)
  refine (he ?_).2
  filter_upwards [ht.eventually (lt_mem_nhds ha)] with i hi
  obtain ⟨k,hk,halg,hchar,X,Z,π,K,B,P,hX,h,hpos,hP⟩ := hv i
  have hlt : v i < 1 := by
    have hlt' := Marked.kltCoeff h.2.2.2.2.2.1 P
    rw [hP] at hlt'
    exact_mod_cast hlt'
  obtain ⟨w,hw,hw'⟩ := primitiveExists hp h
  have hbound : w (-K) ≤ M := by
    refine hM k X Z π K B w hX h ?_ hw
    intro T hT b E r hE
    by_contra! hn
    have hr' : InRange p X := ⟨(max_lt_iff.mp hr).1,by rw [hX];exact_mod_cast (max_lt_iff.mp hr).2⟩
    obtain ⟨y,hy,hpair'⟩ := Marked.pairFromDiscrepancy hp hr' pr hX h hpos hP hT b E hE
      (lt_min_iff.mp hn).1
    have hy' := hpair _ _ hpair' hi
    exact (show (a:ℝ) < y by linarith [(lt_min_iff.mp hn).2]).not_ge
      (Rat.cast_le.mpr hy')
  obtain ⟨q,hq,hm⟩ := indexedWeights h hw hw' hbound hpos hP
  exact ⟨Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hm,hlt⟩

end

private theorem bareBound {p d : ℕ} (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    (I : Set ℚ) (hi : DCC I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
      (X Z : Variety k) (π : X.S ⟶ Z.S) (K B : Divisor X),
      topologicalKrullDim X.S = ↑(d+1 : ℕ) → RankOneCompletion π K B I →
        ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
          (r : ℝ), LogDiscrepancy a K 0 E r → ε ≤ r := by
  by_contra! hn
  let S := {q : ℚ | 0 < q ∧ q < 1 ∧ HorizontalValue.{u} p (d+1) (insert q I) q}
  have hS (x : ℚ) (hx : x < 1) : ∃ q ∈ S, x < q := by
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx
    obtain ⟨k,hk,ha,hp',X,Z,π,K,B,hd,h,T,ht,a,E,r,he,hr'⟩ := hn (min 1 (1-x : ℝ))
      (lt_min zero_lt_one (sub_pos.mpr hx'))
    obtain ⟨q,hq,hq',hq'',hQ⟩ := marginCoefficient hp hr pr hd h ht a E he (lt_min_iff.mp hr').1
    exact ⟨q,⟨hq,hq',hQ⟩,by exact_mod_cast (show (x : ℝ) < q by linarith [(lt_min_iff.mp hr').2])⟩
  have hl : IsLUB S 1 := by
    refine ⟨fun q hq => hq.2.1.le,fun x hx => le_of_not_gt fun h => ?_⟩
    obtain ⟨q,hq,hq'⟩ := hS x h
    exact hq'.not_ge (hx hq)
  obtain ⟨q,hq,_⟩ := hS 0 zero_lt_one
  obtain ⟨v,hv,_,ht,hmem⟩ := hl.exists_seq_strictMono_tendsto_of_notMem
    (fun h => lt_irrefl _ h.2.1) ⟨q,hq⟩
  let J := I ∪ Set.range v
  have hj : DCC J := by
    have hh : (Set.range v).IsPWO := by
      simpa using (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hv.monotone
    refine ⟨?_, fun f hf ha => Set.isWF_iff_no_descending_seq.mp (hi.isPWO.union hh).isWF f ha hf⟩
    rintro t (h|⟨i,rfl⟩)
    · exact hi.1 h
    exact ⟨(hmem i).1.le,(hmem i).2.1.le⟩
  obtain ⟨a,ha,h⟩ := reduceToRankOneOfThrough hp hr pr ih J hj v hv (fun i =>
    horizEnlarge (hmem i).2.2 (Set.insert_subset (Or.inr ⟨i,rfl⟩) Set.subset_union_left))
  exact noUnitLimitOfThrough hp hr pr ih J hj (fun i => v (a i)) h (ht.comp ha.tendsto_atTop)

theorem finiteHorizontalOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (I : Set ℚ) (hi : DCC I) : Set.Finite {v | HorizontalValue.{u} p d I v} := by
  induction d generalizing I with
  | zero =>
    apply Set.finite_empty.subset
    rintro t ⟨k,_,_,_,X,Z,π,K,B,P,hd,_⟩
    have h := Order.coheight_le_krullDim P.val
    rw [P.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S))] at h
    have hh : (1 : WithBot ℕ∞) ≤ 0 := by simpa using h.trans hd
    exact False.elim (by norm_num at hh)
  | succ d ih =>
    have hrl : max 5 d < p := (max_le_max le_rfl (Nat.le_succ _)).trans_lt hr
    have ih' := ih hrl (upTo pr (Nat.le_succ d))
    obtain ⟨ε,hε,hbare⟩ := bareBound hp hr pr ih' I hi
    obtain ⟨M,hM⟩ := boundedIndexStep.{u} hp hr pr ih' I hi ε hε
    have hfin := (Finset.range (M+1)).finite_toSet.biUnion (fun q _ =>
      finiteWeightedTerms I hi (q : ℚ))
    by_contra hn
    let S := {t | HorizontalValue.{u} p (d+1) I t}
    let f := Set.Infinite.natEmbedding S hn
    let v := fun i => (f i).val
    obtain ⟨g,hg⟩ := hi.isPWO.exists_monotone_subseq (f := v) (fun i => horizMem (f i).property)
    have hstrict : StrictMono (v ∘ g) := hg.strictMono_of_injective
      ((Subtype.val_injective.comp f.injective).comp g.injective)
    obtain ⟨a,ha,h⟩ := reduceToRankOneOfThrough hp hr pr ih' I hi _ hstrict (fun i => (f (g i)).property)
    apply (show (∃ i j, i < j ∧ (v ∘ g) (a i) = (v ∘ g) (a j)) → False from by
      rintro ⟨i,j,hij,e⟩
      exact (hstrict (ha hij)).ne e)
    refine hfin.exists_lt_map_eq_of_forall_mem (f := fun i => (v ∘ g) (a i)) ?_
    intro i
    · obtain ⟨k,hk,ha,hp',X,Z,π,K,B,P,hd,hx,ht,he⟩ := h i
      obtain ⟨w,hw,hw'⟩ := primitiveExists hp hx
      obtain ⟨q,hq,hm⟩ := indexedWeights hx hw hw' (hM k X Z π K B w hd hx
        (hbare k X Z π K B hd hx) hw) ht he
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hm

/-- At fixed characteristic and dimension the positive primitive Weil degree of
the anticanonical divisor is uniformly bounded for rank one Fanos with a bare
discrepancy margin and a klt completion in the given rational DCC set. -/
theorem boundedIndexOfThrough (p j : ℕ) (hp : p.Prime) (hr : max 5 j < p) (pr : Through.{u} p j)
    (I : Set ℚ) (hI : DCC I) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
      (π : X.S ⟶ Z.S) (K B : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ),
      topologicalKrullDim X.S = j → RankOneCompletion π K B I →
      (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) →
      PrimitiveDegree π w → w (-K) ≤ M := by
  cases j with
  | zero =>
    refine ⟨0,?_⟩
    intro k hk ha hc X Z π K B w hd _ _ _
    have he : -K = 0 := by
      apply Finsupp.ext
      intro P
      have h := Order.coheight_le_krullDim P.val
      rw [P.property,← Order.krullDim_eq_of_orderIso
        (irreducibleSetEquivPoints (α := X.S))] at h
      have hh : (1 : WithBot ℕ∞) ≤ 0 := by simpa using h.trans hd.le
      exact False.elim (by norm_num at hh)
    simp [he]
  | succ d =>
    have hrl : max 5 d < p := (max_le_max le_rfl (Nat.le_succ _)).trans_lt hr
    exact boundedIndexStep hp hr pr (finiteHorizontalOfThrough.{u} p d hp hrl (upTo pr (Nat.le_succ d))) I hI ε hε

/-- Rank one Fanos with a bare discrepancy margin and klt completions in a fixed rational DCC set have a
uniform positive lc margin for every effective rational anticanonical representative. -/
theorem uniformAlphaOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (I : Set ℚ) (hI : DCC I) (ε : ℝ) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K B D : Divisor X), topologicalKrullDim X.S ≤ d →
        RankOneCompletion π K B I →
        (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
          (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) → 0 ≤ D → RationalDiv D → QRel π D (-K) →
        LC K (α • D) := by
  cases d with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro k hk ha hc X Z π K B D hd h _ _ _ _
    have he (A : Divisor X) : A = 0 := by
      apply Finsupp.ext
      intro P
      have h := Order.coheight_le_krullDim P.val
      rw [P.property,← Order.krullDim_eq_of_orderIso
        (irreducibleSetEquivPoints (α := X.S))] at h
      have hh : (1 : WithBot ℕ∞) ≤ 0 := by simpa using h.trans hd
      exact False.elim (by norm_num at hh)
    rw [one_smul,he D,← he B]
    exact kltSubLC h.2.2.2.2.2.1
  | succ d =>
    have hrl : max 5 d < p := (max_le_max le_rfl (Nat.le_succ _)).trans_lt hr
    obtain ⟨x,hx,h⟩ := Alpha.uniformAlphaStep hp hr pr
      (finiteHorizontalOfThrough.{u} p d hp hrl (upTo pr (Nat.le_succ d))) differentDCC I hI
    refine ⟨x,hx,?_⟩
    intro k hk ha hc X Z π K B D hd ht _
    exact h k X Z π K B D hd ht

/-- At a fixed prime, lc rationally trivial completions in bounded dimension have only
finitely many horizontal coefficients in a given rational DCC set. -/
theorem horizontalCoefficientsOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (I : Set ℚ) (hI : DCC I) :
    ∃ J : Set ℚ, J.Finite ∧ J ⊆ I ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
        (π : X.S ⟶ Z.S) (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        Contraction π → Completion π K B → Coefficients B I →
        ∀ P : Prime X, Horizontal π P → B P ≠ 0 → ∃ b ∈ J, B P = (b : ℝ) := by
  refine ⟨_, finiteHorizontalOfThrough.{u} p d hp hr pr I hI, fun _ h => horizMem h, ?_⟩
  intro k hk ha hp' X Z π K B hd hc h hB P hh hn
  obtain ⟨v,_,he⟩ := hB P hn
  have hv : 0 < v := Rat.cast_pos.mp (by rw [← he]; exact lt_of_le_of_ne (h.2.1.1 P) (Ne.symm hn))
  exact ⟨v,⟨k,hk,ha,hp',X,Z,π,K,B,P,hd,hc,h,hB,hh,hv,he⟩,he⟩

/-- The gap from one for lc thresholds of DCC boundaries is uniform on
rationally factorial klt varieties in the dimension range of the coefficient theorem. -/
theorem localGapOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (I : Set ℚ) (hI : DCC I) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
        (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        QFactorial X → KltPair K 0 → Coefficients B I →
        LC K ((1 - g) • B) → LC K B := by
  exact Gap.ofLower hp hr pr (fun _ => finiteHorizontalOfThrough.{u} p (d-1) hp
    ((max_le_max le_rfl (Nat.sub_le d 1)).trans_lt hr) (upTo pr (Nat.sub_le d 1))) differentDCC hI

/-! ## Rational marks and triangular arrays -/

/-- The curve case of horizontal finiteness uses only the weighted
degree formula. In particular it needs no rank-one reduction. -/
theorem finiteCurveHorizontal (p : ℕ) (I : Set ℚ) (hi : DCC I) :
    Set.Finite {v | HorizontalValue.{u} p 1 I v} := by
  apply (finiteWeightedTerms I hi 2).subset
  rintro t ⟨k,hk,ha,hp,X,Z,π,K,B,P,hd,hπ,h,hI,hP,ht,he⟩
  have hlow := Order.coheight_le_krullDim P.val
  rw [P.property,← Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := X.S))] at hlow
  have hdim : topologicalKrullDim X.S = 1 := le_antisymm (by simpa using hd) (by simpa [topologicalKrullDim] using hlow)
  have hd' : Order.KrullDimLE 1 X.S := by
    rw [Order.krullDimLE_iff, ← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S)), Nat.cast_one]
    exact hdim.le
  have hmin := Order.isMin_of_le_coheight_of_krullDimLE (n := 1) (x := P.val)
    (by rw [Nat.cast_one, P.property])
  have hc : IsClosed ({P.val} : Set X.S) := by
    apply isClosed_of_closure_subset
    intro y hy
    have h' : P.val ⤳ y := specializes_iff_mem_closure.mpr hy
    exact (Specializes.antisymm (show y ⤳ P.val from hmin h') h').eq
  have := isProper_of_isProjectiveMorphism _ hπ.1.1
  have hz := π.isClosedMap _ hc
  rw [Set.image_singleton,show π P.val = genericPoint Z.S from hP] at hz
  have hz' (x : Z.S) : x = genericPoint Z.S :=
    hz.closure_subset (specializes_iff_mem_closure.mp (genericPoint_specializes x))
  have : Subsingleton Z.S := ⟨fun x y => (hz' x).trans (hz' y).symm⟩
  have hdZ : topologicalKrullDim Z.S = 0 := by
    refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
    obtain ⟨e,he⟩ := Session4.dimensionNatural Z
    rw [he]
    exact Nat.cast_nonneg _
  obtain ⟨w,hw,hs⟩ := curveWeights π hπ (by rw [hdim,hdZ,zero_add]) K B h P hP
    (by rw [he]; exact Rat.cast_pos.mpr ht)
  let e := B.support.equivFin
  choose b hb hb' using fun R : B.support => hI R.val (Finsupp.mem_support_iff.mp R.property)
  refine ⟨_,fun i => b (e.symm i),fun i => w (e.symm i).val,fun i =>
    ⟨hb _,?_,(hw _ (e.symm i).property).mpr (hz' _)⟩,?_,?_⟩
  · apply Rat.cast_pos (K := ℝ) |>.mp
    rw [← hb']
    exact lt_of_le_of_ne (h.2.1.1 _) (Ne.symm (Finsupp.mem_support_iff.mp (e.symm i).property))
  · have hsum : (∑ i, (w (e.symm i).val : ℝ) * b (e.symm i)) = 2 := by
      rw [Equiv.sum_comp e.symm (fun i => (w i.val : ℝ) * b i)]
      simp_rw [← hb']
      rw [Finset.sum_coe_sort B.support (fun R => (w R : ℝ) * B R)]
      exact hs
    exact_mod_cast hsum
  · let R : B.support := ⟨P,Finsupp.mem_support_iff.mpr (by rw [he]; exact (Rat.cast_pos.mpr ht).ne')⟩
    refine ⟨e R,?_⟩
    change b (e.symm (e R)) = t
    rw [e.symm_apply_apply]
    exact Rat.cast_injective ((hb' R).symm.trans he)

/-- In dimension one the marked denominator bound follows directly
from degrees and the horizontal coefficient theorem. -/
theorem curveDenominators (p : ℕ)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (htri : Triangular ls e)
    (h : ∀ n, ∃ m ≥ n, DivisorRows.{u} p 1 m ls e) : CommonDenominator ls :=
  Marked.curveDenominator htri (finiteCurveHorizontal.{u} p) h

private theorem completedIndex (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (I : Set ℚ) (hi : DCC I) :
    ∃ N : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
      (π : X.S ⟶ Z.S) (K C : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ),
      topologicalKrullDim X.S ≤ d → RankOneCompletion π K C I →
      PrimitiveDegree π w → w (-K) ≤ N := by
  induction d with
  | zero =>
    refine ⟨0,fun k _ _ _ X Z π K C w hd hc hw => ?_⟩
    obtain ⟨D,_,hD⟩ := hw.2.1
    obtain ⟨P,_⟩ := Finsupp.support_nonempty_iff.mpr (show D ≠ 0 from
      fun e => by simp [e] at hD)
    have h := Order.coheight_le_krullDim P.val
    rw [P.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S))] at h
    have hh : (1 : WithBot ℕ∞) ≤ 0 := by simpa using h.trans hd
    exact False.elim (by norm_num at hh)
  | succ d ih =>
    have hrl : max 5 d < p := (max_le_max le_rfl (Nat.le_succ _)).trans_lt hr
    obtain ⟨N,hN⟩ := ih hrl (upTo pr (Nat.le_succ d))
    obtain ⟨ε,hε,hbare⟩ := bareBound hp hr pr (finiteHorizontalOfThrough.{u} p d hp hrl (upTo pr (Nat.le_succ d))) I hi
    obtain ⟨M,hM⟩ := boundedIndexOfThrough.{u} p (d+1) hp hr pr I hi ε hε
    refine ⟨max M N,fun k _ _ _ X Z π K C w hd hc hw => ?_⟩
    obtain ⟨j,hj⟩ := Session4.dimensionNatural X
    have hle : j ≤ d+1 := by exact_mod_cast hj.symm.le.trans hd
    rcases hle.eq_or_lt with he | hlt
    · rw [he] at hj
      exact (hM k X Z π K C w hj hc (hbare k X Z π K C hj hc) hw).trans
        (Nat.cast_le.mpr (le_max_left _ _))
    have hle' : topologicalKrullDim X.S ≤ d := by
      rw [hj]
      exact_mod_cast Nat.le_of_lt_succ hlt
    exact (hN k X Z π K C w hle' hc hw).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- For arbitrary mixtures of curve fibres and absolute rank one klt
outputs, the denominator problem either has a solution or descends one
dimension without changing a single row. -/
theorem terminalDivisorReductionOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 < ls i)
    (ht : Triangular ls e)
    (h : ∀ n, ∃ m ≥ n, Marked.TerminalRows.{u} p (d+1) m ls e) :
    CommonDenominator ls ∨ ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e :=
  Marked.terminalReduction hp hr pr ht hpos (finiteHorizontalOfThrough.{u} p (d+1) hp hr pr)
    (completedIndex.{u} p (d+1) hp hr pr) h

/-- Suppose arbitrarily long prefixes of one normalized triangular rational array are
realized on lc contractions by rational Cartier marks, with a positive representative
on the generic fibre and all simultaneous fractional bounds. The positive column
values then have a single common denominator. -/
theorem divisorDenominatorsOfThrough (p d : ℕ) (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 < ls i)
    (htri : Triangular ls e) (h : ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e) :
    CommonDenominator ls := by
  induction d generalizing e with
  | zero =>
    obtain ⟨m,_,k,_,_,_,X,Z,π,K,B,L,R,hd,hlt,_⟩ := h 1
    obtain ⟨b,hb⟩ := Session4.dimensionNatural Z
    rw [hb] at hlt
    exact ((Nat.cast_nonneg b).not_gt (by simpa using hlt.trans_le hd)).elim
  | succ d ih =>
    have hr' : max 5 d < p := (max_le_max le_rfl (Nat.le_succ _)).trans_lt hr
    by_cases ht : ∀ n, ∃ m ≥ n, Marked.TerminalRows.{u} p (d+1) m ls e
    · rcases terminalDivisorReductionOfThrough p d hp hr pr ls e hpos htri ht with hc|hl
      · exact hc
      exact ih hr' (upTo pr (Nat.le_succ d)) e htri hl
    by_cases hl : ∀ n, ∃ m ≥ n, DivisorRows.{u} p d m ls e
    · exact ih hr' (upTo pr (Nat.le_succ d)) e htri hl
    push Not at ht hl
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hl
    obtain ⟨g,hg⟩ := Marked.chooseGaps (localGapOfThrough.{u} p (d+1) hp hr pr)
    refine ih hr' (upTo pr (Nat.le_succ d)) (Marked.blend g e) (Marked.triangularBlend hg.1 htri) (fun n => ?_)
    obtain ⟨m,hm,h⟩ := h (n+a+b+1)
    have hm' : 0 < m := by omega
    obtain ⟨k,hk,halg,hch,X,Z,π,K,B,R,hd,hposZ,hrel,hq,hK,hRk,hamp,hrows⟩ :=
      ((Marked.analyzeMori hp hr pr htri hpos hm' h).resolve_left (ha m (by omega))).resolve_left
        (hb m (by omega))
    have hrX : InRange p X := ⟨(max_lt_iff.mp hr).1,
      hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
    have hlt := lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hrel
    refine ⟨m,by omega,Marked.specializeRows hp hr htri hpos hm' hg hrows hd hlt hK hamp
      (singleVerticalPrimeOfThrough hp π K _ hrX pr hd hposZ hlt hrows.1 hq ⟨K,B,hK,hrows.2.1,hamp⟩ ?_)⟩
    exact Marked.completion (Marked.triangularBlend hg.1 htri) hrows.2.1
      (fun r => ⟨(hrows.2.2.1 r).2.1,(hrows.2.2.1 r).2.2.1⟩) _
      (Marked.blendLC hg.1 (fun r => (hrows.2.2.1 r).2.2.2) _)

-- @proof coeff:restriction | 2312 | research
/-- Fractional bounds for all simultaneous shifts descend by normalized adjunction
to a unit prime avoided by the marks, even when the prime itself is nonnormal. -/
theorem restrictFractions [IsAlgClosed k] {p m : ℕ} [CharP k p] (hp : p.Prime)
    (P : Prime X) (N : PrimeNormalization P) (K B : Divisor X) (L Θ : Divisor N.T)
    (R : Fin m → Divisor X) (S : Fin m → Divisor N.T)
    (h : LC K B) (hB : RationalDiv B) (hK : QCartier (K + B)) (hP : B P = 1)
    (hd : IsDifferent N K (B - P.divisor) L Θ)
    (hr : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ R i P = 0 ∧ ProperRestriction N.ν (R i) (S i))
    (hf : Fractions B (K + B) R) : Fractions Θ (L + Θ) S := by
  exact Branch.simultaneous hp N h hK hP hd hr hf

/-! ## Finite systems -/

/-- In dimension l, finite systems satisfying the fractional bounds on rational
klt pairs have ACC for finite thresholds against nondecreasing positive background
weights, provided each background is klt. -/
theorem systemThresholdACCOfThrough (p l n : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p) (pr : Through.{u} p l)
    (w : ℕ → Fin n → ℝ) (hw : ∀ j i, 0 < w j i)
    (hm : ∀ i, Monotone (fun j => w j i)) (t : ℕ → ℝ)
    (ht : ∀ j, SystemThreshold.{u} p l (w j) (t j)) : ¬StrictMono t := by
  intro hs
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, s, ha, ha', hgap, hth⟩ := rationalThresholdSequence hr w hw hm t hs ht
  have hmono : StrictMono s := by
    exact strictMono_nat_of_lt_succ fun i => Rat.cast_lt.mp
      ((hgap i).2.trans_le (hgap (i+1)).1)
  have hs0 : 0 ≤ s 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h0⟩ := hth 0
    exact Rat.cast_nonneg.mp h0.1.1
  let N := l*(l+1)*(2*l+1)+1
  have hn : l*(l+1)*(2*l+1) < N := Nat.lt_succ_self _
  have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  let b := fun j => a (j+1)
  let x := fun j => s (j+1)
  let c := fun j => capScale l N (x j) (b j)
  have hx (j) : 0 < x j := hs0.trans_lt (hmono (Nat.succ_pos j))
  have hc (j i) : 0 ≤ c j i := by
    unfold c capScale
    apply div_nonneg _ hN.le
    cases i using Fin.cases
    · simpa using (hx j).le
    · rename_i i
      simpa [b] using le_min (ha (j+1) i).1.le
        (show (0 : ℚ) ≤ 2*l+1 by positivity)
  have hcm : Monotone c := by
    intro i j hij r
    unfold c capScale
    apply div_le_div_of_nonneg_right _ hN.le
    cases r using Fin.cases
    · simpa [x] using hmono.monotone (Nat.succ_le_succ hij)
    · rename_i r
      simp only [Fin.cons_succ]
      exact min_le_min_right _ (ha' r (Nat.succ_le_succ hij))
  have hcs : StrictMono fun j => c j 0 := by
    intro i j hij
    simpa [c, capScale, x] using
      div_lt_div_of_pos_right (hmono (Nat.succ_lt_succ hij)) hN
  obtain ⟨J, hJ, _, hfin⟩ := horizontalCoefficientsOfThrough.{u} p l hp hr pr (codes c) (codesDCC hc hcm)
  apply noFiniteCodes hc hcm hcs (hJ.insert 1)
  intro j
  obtain ⟨r, m, hpos, hm, hsum, he⟩ := thresholdCode hp hl hr pr N hn (w := b) (t := x)
    j (hx j) (fun i => (ha _ i).1) (hth (j+1))
  refine ⟨r, m, hpos, hm, hsum, ?_⟩
  rcases he with h | ⟨k, _, _, _, X, Z, π, K, B, P, hd, hπ, hC, hcoef, hP, hq, he⟩
  · exact Or.inl h
  · obtain ⟨v, hv, he'⟩ := hfin k X Z π K B hd hπ hC hcoef P hP
      (by rw [he]; exact (Rat.cast_pos.mpr hq).ne')
    exact Or.inr (Rat.cast_injective (he.symm.trans he') ▸ hv : code (c j) r m ∈ J)

-- @proof sys:bound | 2547 | hard
/-- A finite system threshold as above is at most the dimension and is rational
whenever the background weights are rational. -/
theorem systemThresholdBound (p l n : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) (ht : SystemThreshold.{u} p l w t) :
    t ≤ l ∧ ((∀ i, ∃ q : ℚ, w i = (q : ℝ)) → ∃ q : ℚ, t = (q : ℝ)) := by
  obtain ⟨k, _, _, _, X, K, B, M, hd, h, hf, h0, ht⟩ := ht
  have ht0 := ht.1.1
  have hfail : ¬ TestSystems K B M (Fin.cons (t+1) w) false :=
    fun hnext => (lt_add_one t).not_ge (ht.2 ⟨by positivity, hnext⟩)
  constructor
  · have htw : ∀ i : Fin (n+1), 0 ≤ (Fin.cons t w : Fin (n+1) → ℝ) i := by
      intro i
      cases i using Fin.cases
      · simpa using ht0
      · rename_i i
        simpa using hw i
    suffices hact : ∃ (Y : Variety k) (_ : IsNormal Y.S) (b : Modification Y X)
        (F : Prime Y) (v : ℝ), MarkOrder b F (M 0) v ∧ 0 < v by
      simpa using activeWeightBound hp hl hd h hf htw ht.1.2 0 hact
    by_contra hneg
    apply hfail
    intro Y hY b F
    obtain ⟨d, v, hδ, hv, hle⟩ := ht.1.2 Y hY b F
    have hz : v 0 = 0 := ((hv 0).nonneg h.1.1.1 hY).antisymm'
      (le_of_not_gt fun hpos => hneg ⟨Y, hY, b, F, v 0, hv 0, hpos⟩)
    exact ⟨d, v, hδ, hv, by simpa [Fin.sum_univ_succ, hz] using hle⟩
  · intro hrat
    choose a ha using hrat
    obtain ⟨ι, _, d, v, hv, htest⟩ := thresholdEquations hp h h0
    have he := (htest w hw t ht0).mp ht.1.2
    rw [htest _ hw _ (by positivity)] at hfail
    obtain ⟨i, hi⟩ := not_forall.mp hfail
    have hr := lt_of_not_ge hi
    simp_rw [ha] at he hr
    obtain ⟨q, hq, _, hmax⟩ := rationalEndpoint d v hv a t ht0 he (t+1) ⟨i, hr⟩
    refine ⟨q, le_antisymm hq (ht.2 ⟨hmax.1.1, (htest w hw _ hmax.1.1).mpr ?_⟩)⟩
    simp_rw [ha]
    exact hmax.1.2

private theorem projectSystemRows {p l m n : ℕ} {ls : ℕ → ℚ} {e : ℕ → ℕ → ℚ}
    (ht : Triangular ls e) (h : SystemRows.{u} p l m ls e)
    {a : ℕ → ℕ} (ha : StrictMono a) (hm : a n ≤ m) :
    SystemRows.{u} p l n (ls ∘ a) (fun i j => e (a i) (a j)) := by
  obtain ⟨k, _, _, _, X, K, B, M, hd, hp, hf, htest, Y, b, E, d, hw, hdisc, hval⟩ := h
  let f : Fin n → Fin m := fun i => ⟨a i.val, lt_of_lt_of_le (ha i.isLt) hm⟩
  have hf' : StrictMono f := fun _ _ hij => ha hij
  refine ⟨k, inferInstance, inferInstance, inferInstance, X, K, B, M ∘ f, hd, hp,
    ?_, ?_, Y, b, E, d, hw, hdisc, fun i => hval (f i)⟩
  · intro q z P
    let w := Function.extend f z (fun _ => 0)
    have hsum : ∑ j, w j • (M j).G = ∑ i, z i • (M (f i)).G := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (f := fun j => w j • (M j).G)
        (fun j _ hj => by
          have hn : ¬∃ i, f i = j := by simpa using hj
          simp [w, Function.extend_apply' _ _ _ hn]), Finset.sum_image hf'.injective.injOn]
      simp [w, hf'.injective.extend_apply]
    simpa only [hsum, Function.comp_apply] using hf q w P
  · intro i T hT g F
    obtain ⟨δ, v, hδ, hv, hle⟩ := htest (f i) T hT g F
    refine ⟨δ, v ∘ f, hδ, fun j => hv (f j), ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
    refine le_trans (Finset.sum_le_sum_of_injOn f hf'.injective.injOn
      (Finset.subset_univ _) ?_ ?_) hle
    · intro j _
      simp [rowWeights, hf'.le_iff_le, f]
    · intro j _ _
      refine mul_nonneg ?_ ((hv j).nonneg hp.1.1.1 hT)
      unfold rowWeights
      split
      · exact Rat.cast_nonneg.mpr (ht.1 _ _)
      · exact le_rfl

private theorem positiveSystemDenominators (p l : ℕ) (hp : p.Prime) (hl : 0 < l)
    (hr : max 5 l < p) (pr : Through.{u} p l) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 < ls i)
    (ht : Triangular ls e) (h : ∀ n, ∃ m ≥ n, SystemRows.{u} p l m ls e) :
    CommonDenominator ls := by
  by_cases hZ : ∀ i, ∃ z : ℤ, ls i = z
  · exact ⟨1, one_pos, fun i => by simpa using hZ i⟩
  obtain ⟨i, hi⟩ := not_forall.mp hZ
  let N := l*(l+1)*(2*l+1)+1
  have hn : l*(l+1)*(2*l+1) < N := Nat.lt_succ_self _
  have hN : 0 < N := Nat.zero_lt_succ _
  have hN' : 0 < (N : ℚ) := by exact_mod_cast hN
  have htri : Triangular (fun j => N*ls j) (fun j k => e j k / N) := by
    refine ⟨fun j k => div_nonneg (ht.1 j k) hN'.le, fun j => div_pos (ht.2.1 j) hN', fun j => ?_⟩
    simp only [← mul_assoc, div_mul_cancel₀ _ hN'.ne']
    exact ht.2.2 j
  apply clearScaled ls N hN
  apply divisorDenominatorsOfThrough.{u} p l hp hr pr _ _ (fun i => mul_pos hN' (hpos i)) htri
  intro n
  obtain ⟨m, hm, hh⟩ := h (max n (i+1))
  obtain ⟨hnm, hi'⟩ := max_le_iff.mp hm
  exact ⟨m, hnm, ordinaryPrefixOfThrough hp hr pr hl ls e ht hpos hh ⟨i, hi', hi⟩ N hn⟩

/-- When arbitrarily long prefixes of one normalized triangular rational array
are realized by lc system rows with a simultaneous prime, all normalized orders
have one common denominator. Zero orders are allowed by deleting their columns. -/
theorem systemDenominatorsOfThrough (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p) (pr : Through.{u} p l)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (hpos : ∀ i, 0 ≤ ls i)
    (htri : Triangular ls e) (h : ∀ n, ∃ m ≥ n, SystemRows.{u} p l m ls e) :
    CommonDenominator ls := by
  rcases Set.finite_or_infinite {i | 0 < ls i} with hf | hi
  · let _ := hf.fintype
    obtain ⟨N, hn, r, he⟩ := finiteDenominator (fun i : {i | 0 < ls i} => ls i.val)
    refine ⟨N, hn, fun i => ?_⟩
    rcases (hpos i).eq_or_lt with h0 | hgt
    · exact ⟨0, by simp [← h0]⟩
    · exact ⟨_, he ⟨i, hgt⟩⟩
  · let a := Nat.nth (fun i => 0 < ls i)
    have ha : StrictMono a := Nat.nth_strictMono hi
    have hrange : Set.range a = {i | 0 < ls i} := Nat.range_nth_of_infinite hi
    obtain ⟨hta, hden⟩ := retainPositive ls e htri hpos a ha hrange
    apply hden
    apply positiveSystemDenominators.{u} p l hp hl hr pr _ _ (fun i => Nat.nth_mem_of_infinite hi i) hta
    intro n
    obtain ⟨m, hm, hh⟩ := h (a n)
    exact ⟨n, le_rfl, projectSystemRows htri hh ha hm⟩

/-- In the current definition the proposed incidence comparison would
force the original boundary (and hence K) to be real Cartier, even when
only the adjoint is assumed to be rational Cartier. -/
theorem incidenceRequiresCartier {Y : Variety k} {π : Y.S ⟶ X.S}
    {K B : Divisor X} {Θ : Divisor Y} (h : LC K B)
    (hr : ProperRestriction π B Θ) : RCartier B ∧ RCartier K := by
  obtain ⟨r, c, A, hA, he, _⟩ := hr
  have hb : RCartier B := ⟨r, c, A, hA, he⟩
  exact ⟨hb, by simpa using Session1.realSub h.2.1.2.2 hb⟩

-- @proof sys:average | 2697 | research
/-- For a generated system on a smooth variety with reduced SNC boundary,
the total vanishing of general sections is bounded by a fixed multiple of
log discrepancy. The multiplier is independent of the length of the list. -/
theorem generalAverage [IsAlgClosed k] {p l r : ℕ} [CharP k p] (hp : p.Prime)
    (hr : max 5 l < p) (hd : topologicalKrullDim X.S ≤ l) (hx : Smooth X.toSpec)
    (K D G : Divisor X) (hk : IsCanonical K) (hs : ∀ x, SNCAt D x)
    (hD : ∀ P, D P = 0 ∨ D P = 1) (hg : Cartier G)
    (s : Fin r → X.F) (hsec : ∀ i, IsSection G ⊤ 1 (s i))
    (hgen : ∀ x, ∃ i, GeneratesAt G 1 (s i) x) :
    ∃ b : ℕ, 0 < b ∧ ∀ n : ℕ, ∃ F : MvPolynomial (Fin n × Fin r) k,
      F ≠ 0 ∧ ∀ t : Fin n × Fin r → k, MvPolynomial.eval t F ≠ 0 →
      let f := fun j : Fin n => ∑ i, t (j,i) • s i
      (∀ j, f j ≠ 0) ∧ ∀ T : Variety k, IsNormal T.S → ∀ (a : Modification T X)
        (E : Prime T) (d v : ℝ), LogDiscrepancy a K D E d → PullbackCoeff a G E v →
          ∑ j, (v + (ord E (a.pull (f j)) : ℝ)) ≤ (b : ℝ) * d := by
  exact uniformGeneral hp hx K D G hk hs hD hg s hsec hgen

/-! ## Leading sections on a chart -/

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

/-- The affine bounds with unbounded slope parameter cannot all come
from a finite family of vertices with slopes strictly below one. -/
private theorem chartFullRatio [IsAlgClosed k] {p n : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : RationalPair K B) {C : LeadingChart K B A} (T : ChartList C n) :
    ∃ (P : EqualityPlace T) (r : ℝ), 1 ≤ r ∧ MinimumRatio T P r := by
  obtain ⟨g, hg, hlarge⟩ := largePowerBound hp h T
  obtain ⟨S, hS⟩ := ratioVertices hp h T g hg
  by_contra! hall
  have cutoff (P : EqualityPlace T) : ∃ N : ℕ, ∀ (b s : ℝ),
      P.order g b → MinimumRatio T P s → ∀ m : ℕ, N < m → b + m*s < m := by
    by_cases hex : ∃ b s, P.order g b ∧ MinimumRatio T P s
    · obtain ⟨b, s, hb, hs⟩ := hex
      have hpos : 0 < 1 - s := sub_pos.mpr (lt_of_not_ge fun hge => hall P s hge hs)
      obtain ⟨N, hN⟩ := exists_nat_gt (b/(1-s))
      refine ⟨N, fun c t hc ht m hm => ?_⟩
      obtain rfl := hs.unique ht
      have heq := (pullbackCoeffUnique h.1.1.1 P.normal P.a P.E _
        (qCartierReal (C.shifts _ hg).2)).unique hb hc
      obtain rfl := mul_left_cancel₀ P.positive.ne' heq
      have hlt := (div_lt_iff₀ hpos).mp (hN.trans (Nat.cast_lt.mpr hm))
      linarith
    · exact ⟨0, fun b s hb hs => False.elim (hex ⟨b, s, hb, hs⟩)⟩
  choose N hN using cutoff
  obtain ⟨m, P, b, r, hm, hb, hr, hle⟩ := hlarge (S.sup N)
  obtain ⟨Q, hQ, c, s, hc, hs, hcs⟩ := hS P b r m hb hr (by positivity)
  exact (hN Q c s hc hs m (lt_of_le_of_lt (Finset.le_sup hQ) hm)).not_ge (hle.trans hcs)

-- @proof sys:chart | 2944 | frontier
/-- On a leading chart with the support inequality and eventual realization of
ideal sections, normalized lc rows and a strict last order inequality give a
single divisorial place realizing all normalized values, including zeros. -/
theorem chartPlace [IsAlgClosed k] {p l m : ℕ} [CharP k p] (hp : p.Prime)
    (hl : 0 < l) (hr : max 5 l < p) (hd : topologicalKrullDim X.S = l)
    (K B : Divisor X) (h : RationalPair K B) (C : LeadingChart K B A)
    (M : Fin (m+1) → Mark X) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (htri : Triangular ls e)
    (hc : LeadingRows C M ls e) : CommonPlace K B M ls := by
  obtain ⟨n, T, j, hval, hgen⟩ := generatingList hp h C M ls e htri hc
  obtain ⟨P, r, hr', hmin⟩ := chartFullRatio hp h T
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, ∀ i, PullbackCoeff P.a (C.G (T.f i)) P.E (z i) :=
    Classical.axiomOfChoice fun i => (pullbackCoeffUnique h.1.1.1 P.normal P.a P.E _
      (qCartierReal (C.shifts _ (T.nonzero i)).2)).exists
  let y := fun i => z i / P.δ
  have hy (i) : P.order (T.f i) (y i) := by
    unfold EqualityPlace.order y
    rw [mul_div_cancel₀ _ P.positive.ne']
    exact hz i
  have hpos (i) : 0 ≤ y i :=
    div_nonneg (coeffNonneg h.1.1.1 P.normal (qCartierReal (C.shifts _ (T.nonzero i)).2)
      (C.shifts _ (T.nonzero i)).1 (hz i)) P.positive.le
  have hle (i) (hi : (0 : ℝ) < T.value i) : (T.value i : ℝ) ≤ y i := by
    have he : P.order (T.f i) ((y i / (T.value i : ℝ)) * T.value i) := by
      rw [div_mul_cancel₀ _ hi.ne']
      exact hy i
    exact (one_le_div hi).mp (hr'.trans (hmin.2 ⟨i, Rat.cast_pos.mp hi, he⟩))
  have hsum : ∑ i, (T.weight i : ℝ) * y i = 1 := by
    have hD : PullbackCoeff P.a T.D P.E (∑ i, (T.weight i : ℝ) * z i) :=
      coeffSum _ (fun i => coeffSmul (hz i) _)
    have he := discUnique T.lc.2.1 P.normal (discSub P.discrepancy hD) P.zero
    simp_rw [y, ← mul_div_assoc, ← Finset.sum_div]
    exact (div_eq_iff P.positive.ne').mpr ((sub_eq_zero.mp he).symm.trans (one_mul _).symm)
  have he : (fun i => (T.value i : ℝ)) = y := by
    apply recoverAllOrders _ _ (fun i => (T.weight i : ℝ))
      (fun i => Rat.cast_pos.mpr (T.pos i)) hpos hle
    rw [hsum]
    exact_mod_cast T.total
  obtain ⟨_, _, hlc, _⟩ := hc
  obtain ⟨_, v, _, hv, _⟩ := hlc 0 P.Y P.normal P.a P.E
  refine ⟨P.Y, P.a, P.E, P.δ, P.normal, P.discrepancy, fun i => ?_⟩
  obtain ⟨s, hsj, hcoeff⟩ := ((hgen _ P.normal P.a P.E i _).mp (hv i)).1
  have hs : v i = (ls i.val : ℝ) * P.δ := by
    have hs' := (pullbackCoeffUnique h.1.1.1 P.normal P.a P.E _
      (qCartierReal (C.shifts _ (T.nonzero s)).2)).unique hcoeff (hy s)
    rw [hs', ← he]
    dsimp only
    rw [hval, hsj, mul_comm]
  exact hs ▸ hv i

/-- A normalized triangular array admitting leading charts of unbounded prefix
length has a common denominator, even if the charts and ideals vary. -/
theorem chartDenominatorsOfThrough (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p) (pr : Through.{u} p l)
    (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) (htri : Triangular ls e)
    (h : ∀ n, ∃ m ≥ n, ChartPrefix.{u} p l m ls e) : CommonDenominator ls := by
  have hpos : ∀ i, 0 ≤ ls i := by
    intro i
    obtain ⟨m, hm, k, _, _, _, X, K, B, A, _, _, _, C, M, _, _, d, hc, _⟩ := h i
    let j : Fin (m+1) := ⟨i, Nat.lt_succ_of_le hm⟩
    obtain ⟨_, _, _, _, _, ⟨⟨f, _, hf, he⟩, _⟩, _⟩ := hc j
    exact Rat.cast_nonneg.mp (he ▸ C.nonneg f hf : (0 : ℝ) ≤ ls j.val)
  apply systemDenominatorsOfThrough.{u} p l hp hl hr pr ls e hpos htri
  intro n
  obtain ⟨m, hm, k, _, _, _, X, K, B, A, _, _, _, C, M, hd, hb, hc⟩ := h n
  refine ⟨m+1, Nat.le_succ_of_le hm, k, inferInstance, inferInstance, inferInstance, X, K, B, M,
    hd, hb, ?_, ?_, chartPlace hp hl hr hd K B hb C M ls e htri hc⟩
  · obtain ⟨d, hcol, _⟩ := hc
    have hex (i) : ∃ f : A, f ≠ 0 ∧ IntegralDiv (C.G f - (M i).G) := by
      obtain ⟨V, L, _, _, ⟨⟨f, hf, hf0, he⟩, _⟩, _, hgen⟩ := hcol i
      exact ⟨f, hf0, fun P => ⟨_, ((hgen _ hf hf0).2 he).2 P⟩⟩
    choose f hf hdiff using hex
    intro b z P
    choose t ht using fun i => hdiff i P
    have heq : (b • (K+B) + ∑ i, z i • C.G (f i)) P =
        (b • (K+B) + ∑ i, z i • (M i).G) P + ((∑ i, z i * t i : ℤ) : ℝ) := by
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, zsmul_eq_mul,
        Int.cast_sum, Int.cast_mul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← ht, Finsupp.sub_apply, add_sub_cancel]
    have hfrac := C.frac _ f hf b z P
    simp only [Function.comp_apply] at hfrac
    rw [heq, Int.fract_add_intCast] at hfrac
    exact hfrac
  · obtain ⟨_, _, htest, _⟩ := hc
    exact htest

/-- In the point ideal specialization the first value is the reciprocal of
the initial threshold. Normalized rows with fixed positive weights on the
individual functions force a common denominator for their values. -/
theorem pointDenominatorsOfThrough (p l : ℕ) (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p) (pr : Through.{u} p l)
    (c e v : ℕ → ℚ) (hc : ∀ i, 0 < c i) (he : ∀ j, 0 < e j)
    (hn : ∀ i, c i / c 0 + ∑ j ∈ Finset.range i, e j * v j = 1)
    (h : ∀ n, ∃ m ≥ n, ChartPrefix.{u} p l m
      (fun j => if j = 0 then (c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then c i else e (j-1))) :
    CommonDenominator v := by
  have htri : Triangular (fun j => if j = 0 then (c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then c i else e (j-1)) := by
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · dsimp only
      split
      · exact (hc i).le
      · exact (he _).le
    · dsimp only
      split
      · exact hc _
      · exact he _
    · rw [Finset.sum_range_succ']
      simpa [div_eq_mul_inv, add_comm] using hn i
  obtain ⟨N, hN, hs⟩ := chartDenominatorsOfThrough.{u} p l hp hl hr pr _ _ htri h
  exact ⟨N, hN, fun i => by simpa using hs (i+1)⟩

end BCHM.Bounded
end
end
