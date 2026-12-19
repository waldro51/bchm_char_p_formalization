module

public import BCHM.Session1.CriticalAdjunction
public import BCHM.Graphs
public import BCHM.Session3.GStepsChartSNC
import all BCHM.Graphs
import BCHM.Session3.GStepsTower
import BCHM.Session3.GStepsBalanced
import BCHM.Session3.GStepsSupportRay
import BCHM.Session3.ValSaturation
import BCHM.Session3.ValRegular
import BCHM.Session3.ValDiscrete
import BCHM.Session3.GMainGraph
import BCHM.Session3.GMainResidual
import BCHM.Session4.DirDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session1.Restriction
import BCHM.Session1.FrameRelations
import BCHM.Session1.SystemsOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Interpolation, the length estimate, and discreteness in dimension
at most p. The second argument of LcNearInput is a strict upper bound on
dimension. All characteristic-dependent lemmas still use p. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
theorem chart_dim_through_char (hp : p.Prime) (_hd : ThroughChar p T) (Z : Chart T) :
    topologicalKrullDim Z.Y.S = topologicalKrullDim T.S :=
  Directed.dimension_eq_of_field_equiv hp Z.ι.symm
    (Session4.dimensionNatural Z.Y) (Session4.dimensionNatural T)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
private theorem marked_lower_through_char (hp : p.Prime) (hd : ThroughChar p X) (hX : QFactorial X)
    {S : Prime X} {K F : Divisor X} (h : Plt K S.divisor) (hf : 0 ≤ F)
    {N : PrimeNormalization S} {L Θ Θ' : Divisor N.T}
    (h0 : IsDifferent N K 0 L Θ) (h1 : IsDifferent N K F L Θ') :
    0 ≤ Θ ∧ Θ ≤ Θ' := by
  have hbound (P : Prime N.T) : 0 ≤ Θ P ∧ Θ P ≤ Θ' P := by
    obtain ⟨m,l,hm,he,he',-⟩ := Bounded.Meeting.markedDifferentCritical hp K F h hX hf h1.1 N L Θ Θ' h0 h1 P
    refine ⟨?_,?_⟩
    · rw [he,sub_nonneg,div_le_iff₀ (Nat.cast_pos.mpr hm),one_mul]
      exact_mod_cast hm
    rw [he']
    exact le_add_of_nonneg_right (div_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf i)) (Nat.cast_nonneg _))
  exact ⟨fun P => (hbound P).1,fun P => (hbound P).2⟩

include alg ch in
private theorem marking_pencil_through_char (hp : p.Prime) (hd : ThroughChar p X) (hX : QFactorial X)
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
  obtain ⟨hl,hu⟩ := marked_lower_through_char hp hd hX h hf h0 hA
  have he := (marked_lower_through_char hp hd hX h hg h0 h1).2
  exact ⟨A,H,hl.trans hu,(by
    have hh : (A-D)+0 ≤ (A-D)+H := by simpa using he
    exact le_of_add_le_add_left hh),hH,
    by simp [A],different_add hA hG hgs⟩

include alg ch in
private theorem marked_along_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim X.S)) (hd : ThroughChar p X) (hX : QFactorial X)
    {S : Prime X} {K F G : Divisor X} (h : Plt K S.divisor)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hrf : RationalDiv F) (hrg : RationalDiv G)
    (hfs : F S = 0) (hgs : G S = 0) {N : PrimeNormalization S} {L Θ : Divisor N.T}
    {c : ℝ} (ha : IsDifferent N K (F+c • G) L Θ) (hk : KltPair L Θ)
    (r : ℚ) (hr : 0 < r) (hrc : (r:ℝ) < c) :
    Along K (S.divisor+(F+(r:ℝ) • G)) S.locus false := by
  obtain ⟨A,H,hA,hH,hcar,hΘ,hdiff⟩ :=
    marking_pencil_through_char hp hd hX h hf hg hrf hrg hfs hgs ha
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hK : RCartier (L + (A+(r:ℝ) • H)) := by
    have hh := Session1.realAdd hk.1.2.2 (Session1.realSmul hcar ((r:ℝ)-c))
    rwa [hΘ,add_assoc,add_assoc,← add_smul,add_sub_cancel] at hh
  have hle : (A+(r:ℝ) • H) ≤ Θ := by
    rw [hΘ]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hrc.le hH)
  exact nearby rfl hd.cap hX S K _ h (add_nonneg hf (smul_nonneg hr'.le hg))
    (Session5.ratAdd hrf (rational_scale hrg r)) (hdiff r).1 N L _ (hdiff r)
    (klt_reduce hk hK (add_nonneg hA (smul_nonneg hr'.le hH)) hle)

include alg ch in
private theorem marked_value_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim X.S)) (hd : ThroughChar p X) (hX : QFactorial X)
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
  have h' := marked_along_through_char hp nearby hd hX h hf hg hrf hrg hfs hgs ha hk r hr hrc
  have hval : Value v (S.divisor + (F + (r:ℝ) • G) - B) (b+(r:ℝ)*g) := by
    rw [← add_assoc,add_sub_right_comm]
    exact hb.plus hq.2.1.1 (hv.boundary_smul _)
  obtain ⟨y,hy,hxy⟩ := hs
  obtain ⟨hp',V,hV,hV'⟩ := h'
  have h' : Along K (S.divisor + (F + (r:ℝ) • G)) {x} false :=
    ⟨hp',V,Set.singleton_subset_iff.mpr (hxy.mem_open V.isOpen (hV hy)),hV'⟩
  exact sub_nonneg.mp (h'.pair_nonneg hp (hq.shift_factorial hX hval) hx rfl)

include alg ch in
private theorem strict_by_interpolation_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim X.S)) (hd : ThroughChar p X)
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
  obtain ⟨-,V,hV,hall⟩ := nearby rfl hd.cap hX S K _ h he' hrat (hdiff t).1 N L _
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
theorem inversion_from_near_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim X.S)) (hd : ThroughChar p X) (hX : QFactorial X)
    (S : Prime X) (K B : Divisor X) (h : Plt K S.divisor) (he : 0 ≤ B)
    (hr : RationalDiv B) (hs : B S = 0) (N : PrimeNormalization S)
    (L Θ : Divisor N.T) (ha : IsDifferent N K B L Θ) :
    (KltPair L Θ → Along K (S.divisor+B) S.locus true) ∧
    (LC L Θ → Along K (S.divisor+B) S.locus false) := by
  have h0 : RationalDiv (0 : Divisor X) := fun _ => ⟨0,by simp⟩
  have h' : IsDifferent N K (0+(1:ℝ) • B) L Θ := by simpa using ha
  obtain ⟨A,H,hA,hH,hc,heq,hvar⟩ :=
    marking_pencil_through_char hp hd hX h le_rfl he h0 hr rfl hs h'
  have hdiff (r : ℝ) : IsDifferent N K (r • B) L (A+r • H) := by simpa using hvar r
  rw [one_smul] at heq
  rw [heq]
  refine ⟨strict_by_interpolation_through_char hp nearby hd hX h he hr hH hc hdiff,?_⟩
  intro hl
  have ha0 : IsDifferent N K 0 L A := by simpa using hdiff 0
  have hk := (Bounded.Meeting.dltAdjunctionCritical hp hd K 0 (by simpa using dlt_bare hp h)
    (by simp) hX N L A ha0).2.1 (by simpa using h)
  apply along_closed hp hX h
  intro r hr0 hr1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  exact nearby rfl hd.cap hX S K _ h (smul_nonneg hr'.le he) (rational_scale hr r)
    (hdiff r).1 N L _ (hdiff r) (klt_inside hk hl hc hH hr'.le hr1)

include alg ch in
private theorem budget_length_through_char (hp : p.Prime) (len : LengthOn X) (hd : ThroughChar p X) (n : ℕ)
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

section
attribute [local instance] Variety.scalars

include alg ch in
private theorem common_order_from_length_through_char (hp : p.Prime) (len : LengthOn X) (hd : ThroughChar p X) (n : ℕ)
    (hn : topologicalKrullDim X.S = n) (a : Modification X W)
    (K B : Divisor X) (S : Prime X) (h : NegativeFloor a K S B)
    (q : ℚ) (hq : Slope K S B q) (e : ℕ) (he : 0 < e)
    {r : ℕ} (f : Fin r → W.F) (M : Fin r → Divisor X) (b : Fin r → ℝ)
    (hf : ∀ i, IsSection (0 : Divisor W) ⊤ 1 (f i) ∧ ord S (a.pull (f i)) = e ∧
      Principal (M i + e • S.divisor) (a.pull (f i)) ∧ 0 < b i)
    (hplt : Plt K (S.divisor + B + ∑ i, b i • M i))
    (hcost : (e:ℝ) * (∑ i, b i) ≤ q) : (∑ i, b i) ≤ 2*((n:ℝ)-1) := by
  obtain ⟨C,hv,hpos,hb⟩ := budget_length_through_char hp len hd n hn a K B S h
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
theorem budget_from_length_through_char (hp : p.Prime) (hd : ThroughChar p T) (n : ℕ)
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
  have hdim := chart_dim_through_char hp hd Y
  rw [← hsum]
  refine common_order_from_length_through_char hp (len Y) ⟨hd.1, hdim.trans_lt hd.2⟩ n (hdim.trans hn)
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

include alg ch in
private theorem system_row_through_char {Y Z : Chart T} (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim Y.Y.S)) (hd : ThroughChar p Y.Y)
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
  have htest := marked_value_through_char hp nearby hd Y.data.1 hplt (smul_nonneg htR.le hf) hcoeff.1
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

include alg ch in
theorem system_bound_near_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S)) (hd : ThroughChar p T)
    {Z Y : Chart T} (B : Marks Z)
    (I : Finset T.F) {c : ℝ} (hc : 0 < c) (h : FloorTest Y B I c)
    {w : T.F → ℝ} {d s : ℝ} (hq : Y.Q w d)
    (hw : ∀ x, Center Y.Y (w ∘ Y.ι.symm) x → ∃ y ∈ Y.S.locus, x ⤳ y)
    (hs : Value (w ∘ Y.ι.symm) Y.S.divisor s) :
    ((Y.q:ℝ) - B.val Y.v - c*idealOrder I Y.v) * s ≤ d - B.val w - c*idealOrder I w := by
  have hdim := chart_dim_through_char hp hd Y
  let f : ℝ → ℝ := fun t => Y.q*s + t*(B.val w - B.val Y.v*s +
    c*(idealOrder I w - idealOrder I Y.v*s))
  have hf : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
  have hle : f 1 ≤ d := rational_limit one_pos hf fun t ht ht' =>
    system_row_through_char hp (nearby.atDim hdim) ⟨hd.1,hdim.trans_lt hd.2⟩ B I hc h hq hw hs ht (by exact_mod_cast ht')
  unfold f at hle
  linarith only [hle]

include alg ch in
theorem equality_discrete_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S)) (hd : ThroughChar p T)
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
    have h' := system_bound_near_through_char hp nearby hd B I hc h (hback _ _ hP) hs (s := s) (by rwa [hw])
    change ((Y.q:ℝ) - B.val Y.v - c*idealOrder I Y.v) * s ≤
      d' + B.val w - B.val w - c*idealOrder I w at h'
    rw [he,add_sub_cancel_left,sub_self,zero_mul,add_sub_cancel_right,horder,hw] at h'
    exact sub_nonneg.mp h'
  obtain ⟨r,hrr,hdisc⟩ := discrete_at_threshold hp Y.K H hH J (hi.image _) hj hsec
    (v ∘ Y.ι.symm) (fun _ => hr _) c hp' x hx hbound
  exact ⟨r,hrr,fun f => by simpa using hdisc (Y.ι f)⟩

include alg ch in
private theorem clusterRowsAt_through_char (hp : p.Prime) (hd : ThroughChar p T)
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
theorem residual_facts_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S)) (hd : ThroughChar p T) :
    WideTower.ResidualFacts T := by
  exact ⟨fun Y => (fixedDiscrepancy hp Y).2.1,fun Y => (restoreDVR Y).2,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h,
    fun {Z} R => clusterRowsAt_through_char hp hd Z R,
    fun {_ Y} B hpos I hi hz ha c hc h he v hr {_} hq hv hh =>
      equality_discrete_through_char hp nearby hd B hpos I hi hz ha c hc h he v hr hq (centered_floor Y hv) hh,
    fun {_ _} hK hx {_} hj => smooth_prime_lc hK hx hj,
    fun {_} hx J hj => diluteKernel hp hx J hj,perturbationBound⟩

end BCHM.Graphs
end
