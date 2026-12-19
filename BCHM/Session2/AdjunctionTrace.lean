module
public import BCHM.Session2.AdjunctionConductor
public import BCHM.Session2.TraceOperator
public import BCHM.Session2.TraceParameters
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous sharp trace preimages at finitely many prime divisors.
Separate the points in an affine chart of the normalization. Weight the
individual preimages by Frobenius powers of a partition of unity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p n : ℕ}

theorem orderSum (hn : IsNormal X.S) (Q : Prime X) {I : Type*}
    (s : Finset I) (v : I → X.F) (a : ℝ)
    (h : ∀ i ∈ s, v i ≠ 0 → a ≤ (ord Q (v i) : ℝ))
    (hv : ∑ i ∈ s, v i ≠ 0) :
    a ≤ (ord Q (∑ i ∈ s, v i) : ℝ) := by
  have := primeStalkDVR hn Q
  induction s using Finset.induction_on with
  | empty => simp at hv
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hv ⊢
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    by_cases hz : v i = 0
    · rw [hz,zero_add] at hv ⊢
      exact h₂ hv
    by_cases ht : ∑ j ∈ t, v j = 0
    · rw [ht,add_zero]
      exact h₁ hz
    refine (le_min (h₁ hz) (h₂ ht)).trans ?_
    exact_mod_cast Scheme.ord_add (x := Q.val) hv

theorem oneLowest (hn : IsNormal X.S) (Q : Prime X) {I : Type*}
    (s : Finset I) (v : I → X.F) (i : I) (hi : i ∈ s)
    (hv : v i ≠ 0) (ho : ord Q (v i) = 0)
    (h : ∀ j ∈ s, j ≠ i → 0 < ord Q (v j)) :
    ∑ j ∈ s, v j ≠ 0 ∧ ord Q (∑ j ∈ s, v j) = 0 := by
  have := primeStalkDVR hn Q
  let t := ∑ j ∈ s.erase i, v j
  have ht : t + v i = ∑ j ∈ s, v j := Finset.sum_erase_add _ _ hi
  rw [← ht]
  by_cases hz : t = 0
  · simp [hz,hv,ho]
  have hpos : 1 ≤ ord Q t := by
    have he : (1 : ℝ) ≤ (ord Q t : ℝ) :=
      orderSum hn Q _ _ 1 (fun j hj _ => by
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
        exact_mod_cast (show 1 ≤ ord Q (v j) from h j hm hne)) hz
    exact_mod_cast he
  have hneg : ord Q (-t) = ord Q t := Scheme.ord_neg _ _
  have hne : t + v i ≠ 0 := fun he =>
    hpos.not_gt (by rw [← hneg,← eq_neg_of_add_eq_zero_right he,ho];norm_num)
  have hlow : min (ord Q t) (ord Q (v i)) ≤ ord Q (t + v i) := Scheme.ord_add hne
  have hhigh : min (ord Q (-t)) (ord Q (t+v i)) ≤ ord Q (-t+(t+v i)) :=
    Scheme.ord_add (by simpa using hv)
  rw [neg_add_cancel_left,hneg] at hhigh
  exact ⟨hne,by omega⟩

theorem separate (hn : IsNormal Y.S) (U : Y.S.Opens) (ha : IsAffineOpen U)
    (s : Finset (Prime Y)) (hu : ∀ Q ∈ s, Q.val ∈ U) (Q : Prime Y) (hq : Q ∈ s) :
    ∃ t : Y.F, t ≠ 0 ∧ ord Q t = 0 ∧ ∀ R ∈ s, R ≠ Q → 0 < ord R t := by
  let S := ⋃ R ∈ s.erase Q, R.locus
  have hc : IsClosed S := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hS : Q.val ∉ S := by
    intro he
    obtain ⟨R,hR,hr⟩ := Set.mem_iUnion₂.mp he
    exact (Finset.mem_erase.mp hR).1 (samePrime (specializes_iff_mem_closure.mpr hr))
  obtain ⟨q,hq',hxq⟩ := ha.exists_basicOpen_le (V := ⟨_,hc.isOpen_compl⟩) ⟨Q.val,hS⟩ (hu Q hq)
  obtain ⟨g,hg,hz,hp⟩ := Session1.basic_boundary hn q Q.val hxq
  refine ⟨g,hg,hz Q hxq,fun R hR hne => hp R (hu R hR) (fun hr => ?_)⟩
  exact (show R.val ∉ S from hq' hr) (Set.mem_iUnion₂.mpr
    ⟨R,Finset.mem_erase.mpr ⟨hne,hR⟩,subset_closure rfl⟩)

private theorem weights (hn : IsNormal Y.S) (U : Y.S.Opens) (ha : IsAffineOpen U)
    (s : Finset (Prime Y)) (hu : ∀ Q ∈ s, Q.val ∈ U) (hs : s.Nonempty) (m : ℕ) :
    ∃ t : s → Y.F, (∑ i, t i) = 1 ∧ ∀ i, t i ≠ 0 ∧ ord i.val (t i) = 0 ∧
      ∀ j : s, j ≠ i → (m : ℤ) ≤ ord j.val (t i) := by
  choose v hv ho hp using fun Q : s => separate hn U ha s hu Q.val Q.property
  let z (i : s) := (v i)^(m+1)
  let V := ∑ i, z i
  have hz (i : s) : z i ≠ 0 := pow_ne_zero _ (hv i)
  have h0 (i : s) : ord i.val (z i) = 0 := by
    have h := ho i
    unfold ord at *
    unfold z
    rw [Scheme.ord_pow,h,mul_zero]
  have hpos (i j : s) (h : j ≠ i) : (m : ℤ) + 1 ≤ ord j.val (z i) := by
    have h' := hp i j.val j.property (fun he => h (Subtype.ext he))
    unfold ord at *
    unfold z
    rw [Scheme.ord_pow,Int.natCast_add,Int.natCast_one]
    exact le_mul_of_one_le_right (by positivity) h'
  have he (i : s) : V ≠ 0 ∧ ord i.val V = 0 :=
    oneLowest hn i.val _ z i (Finset.mem_univ _) (hz i) (h0 i)
      (fun j _ hj => lt_of_lt_of_le (by positivity) (hpos j i (Ne.symm hj)))
  obtain ⟨Q,hQ⟩ := hs
  have hV := (he ⟨Q,hQ⟩).1
  refine ⟨fun i => z i / V,by rw [← Finset.sum_div];exact div_self hV,
    fun i => ⟨div_ne_zero (hz i) hV,?_,fun j hj => ?_⟩⟩
  · simp only [ord,Scheme.ord_div _ (hz i) hV]
    exact sub_eq_zero.mpr ((h0 i).trans (he i).2.symm)
  · rw [ord,Scheme.ord_div _ (hz i) hV,show Scheme.ord V j.val.val = 0 from (he j).2,sub_zero]
    exact (Int.le_add_one le_rfl).trans (hpos i j hj)

variable [IsAlgClosed k] [CharP k p] [Fact p.Prime]

theorem sharpTrace (hn : IsNormal Y.S) (K : Frame Y n) (Q : Prime Y) (e : ℕ) :
    ∃ f : Y.F, operator K p e f = 1 ∧ f ≠ 0 ∧
      ((p^e : ℕ) - 1 : ℝ) * (1 + K.K Q) ≤ (ord Q f : ℝ) := by
  have := primeStalkDVR hn Q
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk Q.val)
  have hu' : Ideal.span (Set.range fun _ : Fin 1 => u) = IsLocalRing.maximalIdeal _ := by
    rw [Set.range_const,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hu]
  have hd : ringKrullDim (Y.S.presheaf.stalk Q.val) = ((1 : ℕ) : WithBot ℕ∞) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one (Y.S.presheaf.stalk Q.val)
  have h (R : Prime Y) (hr : R.val ⤳ Q.val) : Q.divisor R ≤ 1 := by
    obtain rfl := samePrime (P := R) (E := Q) hr
    simp [Prime.divisor]
  obtain ⟨f,hf,ht⟩ := parameterTrace hn K Q.val _ hd hu' Q.divisor h
    (fun R hr _ => by
      obtain rfl := samePrime (P := R) (E := Q) hr
      exact ⟨0,Scheme.ord_algebraMap_irreducible hu⟩)
    (p^e) (pow_pos (Fact.out : p.Prime).pos e)
  have he := (trace_iff K p e _ _).mp ht
  have h0 : f ≠ 0 := by intro hz; simp [hz] at he
  refine ⟨f,he,h0,?_⟩
  have := hf.resolve_left h0 Q (specializes_refl _)
  simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,Prime.divisor,Finsupp.single_eq_same] at this
  linarith only [this]

theorem simultaneousTrace (hn : IsNormal Y.S) (K : Frame Y n) (e : ℕ)
    (U : Y.S.Opens) (ha : IsAffineOpen U) (s : Finset (Prime Y))
    (hu : ∀ Q ∈ s, Q.val ∈ U) (hs : s.Nonempty) :
    ∃ f : Y.F, operator K p e f = 1 ∧ f ≠ 0 ∧
      ∀ Q ∈ s, ((p^e : ℕ) - 1 : ℝ) * (1 + K.K Q) ≤ (ord Q f : ℝ) := by
  choose f hf hz ho using fun Q : s => sharpTrace (p := p) hn K Q.val e
  let c (Q : Prime Y) := ((p^e : ℕ) - 1 : ℝ) * (1 + K.K Q)
  obtain ⟨m,hm⟩ := exists_nat_gt
    (∑ i : s, ∑ Q : s, |c Q.val - (ord Q.val (f i) : ℝ)|)
  obtain ⟨t,ht,hv⟩ := weights hn U ha s hu hs m
  let w (i : s) := t i ^ (p^e) * f i
  have hw : operator K p e (∑ i, w i) = 1 := by
    simp only [map_sum,w,operator_mul,hf,mul_one,ht]
  have hw0 : ∑ i, w i ≠ 0 := by intro h; rw [h,map_zero] at hw; exact zero_ne_one hw
  refine ⟨_,hw,hw0,fun Q hQ => orderSum hn Q _ w _ ?_ hw0⟩
  intro i _ _
  have hq : 1 ≤ ((p^e : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  change c Q ≤ (ord Q (w i) : ℝ)
  unfold w
  rw [ord,Scheme.ord_mul (pow_ne_zero _ (hv i).1) (hz i),Scheme.ord_pow,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  by_cases he : Q = i.val
  · subst Q
    rw [show Scheme.ord (t i) i.val.val = 0 from (hv i).2.1,Int.cast_zero,mul_zero,zero_add]
    exact ho i
  have hle : c Q - (ord Q (f i) : ℝ) ≤ m := by
    refine (le_abs_self _).trans (le_trans ?_ hm.le)
    exact (Finset.single_le_sum (f := fun R : s => |c R.val - (ord R.val (f i) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨Q,hQ⟩ : s))).trans
      (Finset.single_le_sum (f := fun i : s => ∑ R : s, |c R.val - (ord R.val (f i) : ℝ)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (Finset.mem_univ i))
  have htQ : (m : ℝ) ≤ (ord Q (t i) : ℝ) := by
    exact_mod_cast (hv i).2.2 (⟨Q,hQ⟩ : s) (fun h => he (congrArg Subtype.val h))
  exact sub_le_iff_le_add.mp (hle.trans (htQ.trans
    (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans htQ) hq)))

end BCHM.Adjunction
end
