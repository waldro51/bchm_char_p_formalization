module

public import BCHM.Session5.MovProducts
public import BCHM.Session5.MovVariation
public import BCHM.Session1.HilbertDegree
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session5.Endpoint
public import BCHM.Types.Quotient
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

/-! Applying packing and polynomial growth to complete section spaces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.Growth
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

def PackedSections (X : Variety k) (n : ℕ) : Prop :=
  ∃ T : Divisor X, ∀ D : Divisor X, ∀ q : ℕ, 0 < q →
    (q : ℝ)^n * hZero D ≤ (hZero (q • (D + T)) : ℝ)

private theorem prodSections (hx : IsNormal X.S) (D : Divisor X)
    {ι : Type*} (x : ι → X.F) (hx' : ∀ i, x i ∈ sectionSpace hx D)
    (s : Finset ι) : ∏ i ∈ s, x i ∈ sectionSpace hx (s.card • D) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty,zero_smul]
    exact Or.inr fun _ _ => by simp [ord]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    by_cases hz : x i = 0
    · exact Or.inl (by rw [hz,zero_mul])
    by_cases hz' : ∏ j ∈ s, x j = 0
    · exact Or.inl (by rw [hz',mul_zero])
    apply (sectionTest hx (mul_ne_zero hz hz')).mpr
    intro P
    have h₁ := (sectionTest hx (D := D) hz).mp (hx' i) P
    have h₂ := (sectionTest hx (D := s.card • D) hz').mp ih P
    rw [succ_nsmul,Finsupp.add_apply,ord,Scheme.ord_mul hz hz',Int.cast_add]
    unfold ord at *
    linarith

theorem packSections (hx : IsNormal X.S) (hf : FiniteSections hx)
    (hd : topologicalKrullDim X.S = n) : PackedSections X n := by
  have := NR.functionFieldFinite X
  obtain ⟨U,hu,h⟩ := Products.full k X.F n (by rw [dimension_trdeg hd,map_natCast])
  have ht (s : X.F) : ∃ D : Divisor X, 0 ≤ D ∧ s ∈ sectionSpace hx D := by
    by_cases hs : s = 0
    · exact ⟨0,le_rfl,Or.inl hs⟩
    obtain ⟨E,hE,_⟩ := principalExists s hs
    refine ⟨(-E) ⊔ 0,le_sup_right,(sectionTest hx hs).mpr fun P => ?_⟩
    have he : -E ≤ (-E) ⊔ 0 := le_sup_left
    have hh := he P
    rw [Finsupp.neg_apply,hE.2] at hh
    exact neg_le_iff_add_nonneg'.mp hh
  choose E he he' using ht
  let T := ∑ s ∈ hu.toFinset, E s
  have hc (s : X.F) (hs : s ∈ U) : s ∈ sectionSpace hx T := by
    by_cases hz : s = 0
    · exact Or.inl hz
    have hl : E s ≤ T := Finset.single_le_sum (f := E) (fun i _ => he i) (hu.mem_toFinset.mpr hs)
    exact (sectionTest hx hz).mpr fun P =>
      ((sectionTest hx (D := E s) hz).mp (he' s) P).trans (add_le_add_right (hl P) _)
  refine ⟨T,fun D q hq => ?_⟩
  have hh : Products.Holds (sectionSpace hx D) (sectionSpace hx (q • (D+T))) U q := by
    intro x hx' t ht
    rw [← Finset.prod_mul_distrib]
    have hxt (i) : x i * t i ∈ sectionSpace hx (D+T) := by
      by_cases hz : x i = 0
      · exact Or.inl (by rw [hz,zero_mul])
      by_cases hz' : t i = 0
      · exact Or.inl (by rw [hz',mul_zero])
      apply (sectionTest hx (mul_ne_zero hz hz')).mpr
      intro P
      have h₁ := (sectionTest hx (D := D) hz).mp (hx' i) P
      have h₂ := (sectionTest hx (D := T) hz').mp (hc _ (ht i)) P
      rw [Finsupp.add_apply,ord,Scheme.ord_mul hz hz',Int.cast_add]
      unfold ord at *
      linarith
    have hj := prodSections hx (D+T) (fun i => x i*t i) hxt Finset.univ
    rwa [Finset.card_univ,Fintype.card_fin] at hj
  rw [dim_eq hx,dim_eq hx]
  exact_mod_cast h _ _ (hf _) (hf _) q hq hh

theorem geometricInput (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) : FiniteSections hx ∧ PackedSections X n ∧ Control X n := by
  let U : Variety k := ⟨Spec (.of k),𝟙 _,IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩⟩
  let π : X.S ⟶ U.S := X.toSpec
  have hi : IsIso U.toSpec := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hπ : ProjectiveOver π := ⟨hp,Category.comp_id _⟩
  have hf : FiniteSections hx := by
    intro D
    apply Module.Finite.iff_fg.mpr
    have ht := sections_finite hx hi hπ D 1
    unfold sections at ht
    rwa [show {t : X.F | IsSection D ⊤ 1 t} = (sectionSpace hx D : Set X.F) from rfl,
      Submodule.span_eq] at ht
  obtain ⟨A,ha,-⟩ := effectiveAmple hx hπ
  obtain ⟨a,ha',hA⟩ := affinePower hi ha
  have ham : Ample π (a • A) :=
    ⟨0,fun _ => 1,fun _ => a • A,fun _ => ⟨one_pos,Session5.natAmpleCartier ha ha'⟩,
      by simp⟩
  obtain ⟨P,hP,hp',h⟩ := sections_hilbert hx hi hπ hA.1 ham hd
  refine ⟨hf,packSections hx hf hd,control hx hf hA (polynomialLimit hP hp' ?_)⟩
  filter_upwards [h] with m hm
  have heq : {t : X.F | IsSection (m • (a • A)) ⊤ 1 t} = {t | IsSection (a • A) ⊤ m t} := by
    ext t
    change IsSection (m • (a • A)) ⊤ 1 t ↔ IsSection (a • A) ⊤ m t
    simp only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]
  unfold hZero
  rw [heq]
  exact hm

end BCHM.NV.Growth
end

/-! The product estimate supplies arbitrarily good lower bounds for
the limit inferior, with an error uniform on a finite list of primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical Topology
universe u
namespace BCHM.NV.Growth
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
variable {D E : Divisor X} {S : Finset (Prime X)} {M : ℝ}

def vol (n : ℕ) (D : Divisor X) : ℝ := liminf (fun m => rate n m (m • D)) atTop

theorem interior (S : Finset (Prime X)) (D : Divisor X) :
    ∃ M : ℝ, 0 < M ∧ Inside S M D := by
  obtain ⟨b,hb⟩ := (S.finite_toSet.image fun P => |D P|).bddAbove
  exact ⟨max 0 b + 1,by positivity,fun P hP =>
    lt_of_le_of_lt ((hb (Set.mem_image_of_mem _ hP)).trans (le_max_right _ _))
      (by linarith)⟩

theorem approaches (h : ∀ P, P ∉ S → D P = 0) :
    Approaches S (fun m : ℕ => m • D) D := by
  refine ⟨fun m P hp => by rw [Finsupp.smul_apply,h P hp,smul_zero],fun P _ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Finsupp.smul_apply,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity : (m : ℝ) ≠ 0)]

theorem approachesScaled {t : ℝ} (ht : 0 ≤ t) (h : ∀ P, P ∉ S → D P = 0) :
    Approaches S (fun m : ℕ => ⌊t*m⌋₊ • D) (t • D) := by
  refine ⟨fun m P hp => by rw [Finsupp.smul_apply,h P hp,smul_zero],fun P _ => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul]
  have ht' := ((tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (D P)
  apply ht'.congr
  intro m
  rw [Function.comp_apply,Finsupp.smul_apply,nsmul_eq_mul,div_mul_eq_mul_div]

theorem boundedRate (h : Control X n) (D : Divisor X) :
    IsCoboundedUnder (· ≥ ·) atTop (fun m => rate n m (m • D)) := by
  obtain ⟨M,hM,hd⟩ := interior D.support D
  obtain ⟨c,-,-,hc⟩ := h D.support M hM
  have hh := hc M hM D 0 hd (fun P _ => by simpa using hM)
    (fun P hP => by simpa using (abs_lt.mp (hd _ hP)).2) _ _
    (approaches fun _ hp => Finsupp.notMem_support_iff.mp hp)
    (approaches fun _ _ => rfl) 1 one_pos
  apply isCoboundedUnder_ge_of_eventually_le atTop (x := (hZero (0 : Divisor X) : ℝ) + c M + 1)
  filter_upwards [hh,eventually_ge_atTop 1] with m hm hm'
  rw [smul_zero] at hm
  have hj : rate n m (0 : Divisor X) ≤ hZero (0 : Divisor X) :=
    div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hm'))
  linarith

theorem liminfEstimate (h : Control X n) {f : ℕ → Divisor X} {c b : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      rate n m (f m) ≤ rate n m (m • D) + c + ε)
    {a : ℕ → ℝ} (hb : Tendsto a atTop (𝓝 b))
    (hle : ∀ᶠ m in atTop, a m ≤ rate n m (f m)) :
    b ≤ vol n D + c := by
  by_contra! hne
  let ε := (b - (vol n D + c)) / 3
  have hε : 0 < ε := by unfold ε;linarith
  have hkb : b - c - 2*ε ≤ vol n D := by
    apply le_liminf_of_le (boundedRate h D)
    filter_upwards [ha ε hε,hb.eventually (lt_mem_nhds (show b - ε < b by linarith)),hle]
      with m hm hm' hm''
    linarith
  unfold ε at hkb
  linarith

theorem smallGap {c : ℝ → ℝ} (hc : Continuous c) (h0 : c 0 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, c δ < ε := by
  have hh : ∀ᶠ x in 𝓝[>] (0 : ℝ), c x < ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (h0.trans_lt hε))
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact (hp.and hh).exists

theorem converges (h : Control X n) (hp : PackedSections X n) (D : Divisor X) :
    Tendsto (fun m => rate n m (m • D)) atTop (𝓝 (vol n D)) := by
  apply tendsto_order.2
  refine ⟨fun b hb => eventually_lt_of_lt_liminf hb
    ⟨0,eventually_map.mpr (Eventually.of_forall fun m => by
      change 0 ≤ rate n m (m • D)
      unfold rate;positivity)⟩,fun b hb => ?_⟩
  obtain ⟨T,ht⟩ := hp
  let S := D.support ∪ T.support
  obtain ⟨M,hM,hd⟩ := interior S D
  obtain ⟨c,hc,h0,hc'⟩ := h S M hM
  obtain ⟨δ,hδ,he⟩ := smallGap hc h0 (sub_pos.mpr hb)
  let B (l : ℕ) := l • D + T
  let r (l : ℕ) : ℝ := (l : ℝ)⁻¹
  let E (l : ℕ) := r l • B l
  have hlim (P) : Tendsto (fun l => E l P) atTop (𝓝 (D P)) := by
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (T P)
    have hd' := ht.const_add (D P)
    rw [zero_mul,add_zero] at hd'
    apply hd'.congr'
    filter_upwards [eventually_gt_atTop 0] with l hl
    simp only [r,E,B,Finsupp.smul_apply,Finsupp.add_apply,nsmul_eq_mul,smul_eq_mul,
      Function.comp_apply,mul_add,inv_mul_cancel_left₀ (by positivity : (l : ℝ) ≠ 0)]
  have hgood : ∀ᶠ l in atTop, ∀ P ∈ S, |E l P| < M ∧ E l P < D P + δ :=
    S.finite_toSet.eventually_all.mpr fun P hP =>
      ((hlim P).abs.eventually (gt_mem_nhds (hd P hP))).and
        ((hlim P).eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hgood,eventually_gt_atTop 0] with l hl hl'
  have hr : 0 < r l := by unfold r;positivity
  let q : ℕ → ℕ := fun m => ⌊r l*m⌋₊
  have hb' : Approaches S (fun m => q m • B l) (E l) := approachesScaled hr.le fun P hp => by
    simp only [S,Finset.mem_union,not_or] at hp
    simp [B,Finsupp.notMem_support_iff.mp hp.1,Finsupp.notMem_support_iff.mp hp.2]
  have hd' : Approaches S (fun m : ℕ => m • D) D := approaches fun P hP =>
    Finsupp.notMem_support_iff.mp (fun h => hP (Finset.mem_union_left _ h))
  have hlb : Tendsto (fun m => ((q m : ℝ) / m)^n * hZero (l • D)) atTop
      (𝓝 (rate n l (l • D))) := by
    have hh := (((tendsto_nat_floor_mul_div_atTop hr.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).pow n).mul_const (hZero (l • D) : ℝ)
    simpa only [q,Function.comp_apply,r,rate,inv_pow,div_eq_inv_mul] using hh
  refine lt_of_le_of_lt (liminfEstimate h
    (hc' δ hδ (E l) D (fun P hP => (hl _ hP).1) hd (fun P hP => (hl _ hP).2)
      _ _ hb' hd') hlb ?_) (by linarith)
  have hq : Tendsto q atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with m hm
  rw [div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (ht _ _ hm) (by positivity)

end BCHM.NV.Growth
end

/-! Uniqueness and continuity from coefficientwise approximation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical Topology
universe u
namespace BCHM.NV.Growth
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
variable {D E : Divisor X} {S : Finset (Prime X)} {M a b : ℝ} {f g : ℕ → Divisor X}

theorem compare {c : ℝ} (hf : Tendsto (fun m => rate n m (f m)) atTop (𝓝 a))
    (hg : Tendsto (fun m => rate n m (g m)) atTop (𝓝 b))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      rate n m (f m) ≤ rate n m (g m) + c + ε) :
    a ≤ b + c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto_of_tendsto hf ((hg.add_const c).add_const ε) (h ε hε)

theorem compareSame (h : Control X n) (hf : Tendsto (fun m => rate n m (f m)) atTop (𝓝 a))
    (hg : Tendsto (fun m => rate n m (g m)) atTop (𝓝 b))
    (hf' : Approaches S f D) (hg' : Approaches S g D) : a ≤ b := by
  obtain ⟨M,hM,hi⟩ := interior S D
  obtain ⟨c,hc,h0,h⟩ := h S M hM
  by_contra! hab
  obtain ⟨δ,hδ,hc'⟩ := smallGap hc h0 (sub_pos.mpr hab)
  have he := compare hf hg (h δ hδ D D hi hi (fun _ _ => by linarith) f g hf' hg')
  linarith

theorem homogeneous (hn : 0 < n) (h : Control X n) (hp : PackedSections X n)
    (D : Divisor X) {t : ℝ} (ht : 0 ≤ t) : vol n (t • D) = t^n * vol n D := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [zero_smul,zero_pow hn.ne',zero_mul]
    have ht := converges h hp (0 : Divisor X)
    have hu : Tendsto (fun m => rate n m (m • (0 : Divisor X))) atTop (𝓝 0) := by
      simp only [smul_zero,rate]
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn.ne').comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact tendsto_nhds_unique ht hu
  have hf := converges h hp (t • D)
  have hg := alongScale (converges h hp D) (fun m => ⌊t*m⌋₊) ht
    ((tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop)
  have hf' : Approaches D.support (fun m : ℕ => m • (t • D)) (t • D) :=
    approaches fun P hP => by rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp hP,smul_zero]
  have hg' := approachesScaled (D := D) (S := D.support) ht.le fun _ hP =>
    Finsupp.notMem_support_iff.mp hP
  exact (compareSame h hf hg hf' hg').antisymm (compareSame h hg hf hg' hf')

theorem continuousSpan (h : Control X n) (hp : PackedSections X n)
    {r : ℕ} (A : Fin r → Divisor X) :
    Continuous fun z : Fin r → ℝ => vol n (∑ i, z i • A i) := by
  let S := Finset.univ.biUnion fun i => (A i).support
  let D := fun z : Fin r → ℝ => ∑ i, z i • A i
  have hd (z) : Approaches S (fun m : ℕ => m • D z) (D z) := by
    refine approaches fun P hP => ?_
    unfold D
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finsupp.smul_apply,Finsupp.notMem_support_iff.mp
      (show P ∉ (A i).support from fun h => hP (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)),smul_zero]
  have he (P) : Continuous (fun z => D z P) := by
    simp only [D,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    fun_prop
  apply continuous_iff_continuousAt.2
  intro z
  obtain ⟨M,hM,hi⟩ := interior S (D z)
  obtain ⟨c,hc,h0,hh⟩ := h S M hM
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hc'⟩ := smallGap hc h0 hε
  have hx : ∀ᶠ y in 𝓝 z, ∀ P ∈ S, |D y P| < M ∧ D y P < D z P + δ ∧ D z P < D y P + δ := by
    refine S.finite_toSet.eventually_all.mpr fun P hP => ?_
    exact ((he P).abs.continuousAt.eventually (gt_mem_nhds (hi _ hP))).and
      (((he P).continuousAt.eventually (gt_mem_nhds (by linarith))).and
        (((he P).add continuous_const).continuousAt.eventually (lt_mem_nhds (show D z P < D z P + δ by linarith))))
  filter_upwards [hx] with y hy
  have hi' : Inside S M (D y) := fun P hP => (hy _ hP).1
  have h₁ := compare (converges h hp _) (converges h hp _)
    (hh δ hδ _ _ hi' hi (fun P hP => (hy _ hP).2.1) _ _ (hd y) (hd z))
  have h₂ := compare (converges h hp _) (converges h hp _)
    (hh δ hδ _ _ hi hi' (fun P hP => (hy _ hP).2.2) _ _ (hd z) (hd y))
  change dist (vol n (D y)) (vol n (D z)) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

open Stacks.HProjective in
theorem volumeSpec (hn : 0 < n) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) : IsVolume X n (fun D => (n.factorial : ℝ) * vol n D) := by
  obtain ⟨_,hp,h⟩ := geometricInput hx hp hd
  refine ⟨fun D _ => ?_,fun D _ t ht => ?_,
    fun m A _ => ?_⟩
  · simpa only [rate,mul_div_assoc] using
      (converges h hp D).const_mul (n.factorial : ℝ)
  · exact (congrArg ((n.factorial : ℝ) * ·) (homogeneous hn h hp D ht)).trans (mul_left_comm _ _ _)
  exact continuous_const.mul (continuousSpan h hp A)

open Stacks.HProjective in
theorem mono (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = n) {D E : Divisor X} (h : D ≤ E) : vol n D ≤ vol n E := by
  obtain ⟨hf,hp,hc⟩ := geometricInput hx hp hd
  apply le_of_tendsto_of_tendsto (converges hc hp D) (converges hc hp E)
  refine Eventually.of_forall fun m => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [dim_eq hx,dim_eq hx]
  have := hf (m • E)
  apply Submodule.finrank_mono
  intro x hx'
  by_cases h0 : x = 0
  · exact Or.inl h0
  apply (sectionTest hx h0).mpr
  intro P
  apply ((sectionTest hx h0).mp hx' P).trans
  rw [Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h P) (Nat.cast_nonneg _)) _

end BCHM.NV.Growth
end
