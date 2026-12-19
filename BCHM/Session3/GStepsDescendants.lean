module

public import BCHM.Session3.GMainFloorLemmas
import BCHM.Session3.GMainDownstream
import BCHM.Session3.GMainLower
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GStepsTower
import BCHM.Session3.GStepsMarking
import BCHM.Session4.FibreDimensions

/-!
# Estimates over all descendants

The system estimates are used in dimension at most one less than the
chart. The argument excluding a bare failure takes suprema only over
descendants with a bad character. Thus no successor at the originally
specified point is presupposed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
private theorem chart_estimates {n : ℕ} (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) {Z : Chart T} (B : Marks Z) :
    MarkedTree.Lower p n B := by
  have hdim : 3 ≤ n := by
    have h := Z.data.dim_three
    rw [chart_dim hp hd Z,hn] at h
    exact_mod_cast h
  cases n with
  | zero => omega
  | succ l =>
    exact lower_of_systems hp (default_near hp) hd hn
      (previous_program hp hd hn (by omega)) (systems_below hp) B

include alg ch in
private theorem no_unmarked_failure (hp : p.Prime) (hd : InRange p T)
    (hk : LargeConstants k) (Z : Chart T) (hf : Z.Failed) : False := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural T
  have hdim : 3 ≤ n := by
    have h := Z.data.dim_three
    rw [chart_dim hp hd Z,hn] at h
    exact_mod_cast h
  cases n with
  | zero => omega
  | succ l =>
    have hsmall : l+1 < p := by have h := hd.2; rw [hn] at h; exact_mod_cast h
    have H : LowerSystems k p l := systems_below hp
    have I := marked_inputs hp hd hn
    obtain ⟨G,hg,hs⟩ := MarkedTree.lower_inputs hp hd hn I Z
      (fun {_} B => chart_estimates hp hd hn B)
    exact hf (point_of_floor_estimates hp (default_near hp) hd hk hn I G hg
      (H.den (by omega) (max_lt hd.1 (by omega))) hs Z)

include alg ch in
-- @supports pt:comparison
-- @proof pt:floorGap | 7612 | research
/-- The ACC gap for the normalized floor is uniform over descendants.
A selected row valid inside that gap passes the floor test at the supremum. -/
theorem floorGap (hp : p.Prime) (hd : InRange p T) (Z : Chart T) (hf : Z.Failed)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    (c : ℝ) (hc : c = ceiling Z B.val) (hpos : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ → FloorTest Y B I c := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural T
  obtain ⟨ρ,hρ,hρc,h⟩ := (chart_estimates hp hd hn B).floor hp hd hn c hpos
  exact ⟨ρ,hρ,hρc,fun X Y I t hs => h X Y I t hs c hpos le_rfl⟩

include alg ch in
-- @supports pt:comparison pt:4
-- @proof pt:balanceStrict | 7670 | research
/-- For a strict order inequality, the comparison threshold gap and
conductor lifts produce arbitrarily close balanced rows. If the
supremum is irrational one can increase the system coefficient first. -/
theorem balanceStrict (hp : p.Prime) (hd : InRange p T) (Z : Chart T) (hf : Z.Failed)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    (c : ℝ) (hc : c = ceiling Z B.val) (hpos : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      CloseRows Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, CloseRows Y B I d) := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural T
  exact (chart_estimates hp hd hn B).balance hp hd hn c hpos

include alg ch in
-- @supports pt:comparison pt:4
-- @proof pt:uniformUpper | 7607 | hard
/-- Selecting one more transition bounds every point threshold, and
hence the supremum over descendants, by the uniform floor length bound. -/
theorem boundCeiling (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (n : ℕ) (hn : topologicalKrullDim T.S = n)
    (Z : Chart T) (hf : Z.Failed) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    0 < ceiling Z B.val ∧ ceiling Z B.val ≤ 2*((n:ℝ)-1) ∧
      ∀ X, Descendant Z X → threshold X B.val ≤ ceiling Z B.val := by
  exact (no_unmarked_failure hp hd hk Z hf).elim

include alg ch in
-- @supports pt:4
-- @proof pt:cofinalTower | 7710 | research
/-- Starting sufficiently near the supremum, every further descendant
admits cofinal transitions whose upper order inequalities use the
supremum over that descendant's own subtree. -/
theorem cofinalTower (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (Z : Chart T) (hf : Z.Failed)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ X : Chart T, Descendant Z X →
      ceiling Z B.val - ρ < threshold X B.val →
      Nonempty (Tower B X (ceiling X B.val)) := by
  exact (no_unmarked_failure hp hd hk Z hf).elim

include alg ch in
-- @proof pt:comparison | 7648 | frontier
/-- A coefficient in the uniform threshold gap gives a supporting
inequality for all finite-discrepancy valuations centred over the successor
point and nonnegative on its complement. The old point ideal is used. -/
theorem roundedSupport (hp : p.Prime) (hd : InRange p T) (Z : Chart T)
    (hf : Z.Failed) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    (c : ℝ) (hc : c = ceiling Z B.val) (hpos : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (X Y : Chart T), Descendant Z X → Transition X Y →
      Y.Failed → ∀ (I : Finset T.F), GeneratesIdeal X I →
      ∀ t : ℚ, c-ρ < (t:ℝ) → (t:ℝ) < threshold X B.val → MarkedPair Y B I t →
      B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q →
      FloorTest Y B I c ∧ Supports Y B.val I c ∧
        (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder I Y.v := by
  obtain ⟨r, hr, hrc, hfloor⟩ := floorGap hp hd Z hf B hb c hc hpos
  obtain ⟨s, hs, hsc, hbal⟩ := balanceStrict hp hd Z hf B hb c hc hpos
  refine ⟨min r s, lt_min hr hs, (min_le_left _ _).trans_lt hrc, ?_⟩
  intro X Y hX ha hY I hI t ht ht' hm he
  have hdesc : Descendant Z Y := Relation.ReflTransGen.tail hX ⟨ha, hY⟩
  have sel (u : ℝ) (hu : min r s ≤ u) : Selected B X Y I t c u :=
    ⟨hX, ha, hY, hI, (sub_le_sub_left hu c).trans_lt ht, ht', hm, he⟩
  have htest := hfloor X Y I t (sel _ (min_le_left _ _))
  obtain ⟨hA, -, hpri, hQ⟩ := descendant_data hX
  let BX : Marks X :=
    ⟨B.count, B.f, fun i => ⟨hA (B.regular i).1, (B.regular i).2⟩, B.e, B.effective⟩
  have hbx : Positive X BX.val X.m 0 := by
    intro v hv d hd'
    change B.val v + 0 * idealOrder X.m v < d
    simpa only [zero_mul, add_zero] using hb v (hpri v hv) d (hQ v d hd')
  have hne : I.Nonempty := by
    obtain ⟨_, _, ⟨v, d, _, _, hv, _⟩, -⟩ := computesThreshold hp X BX hbx
    by_contra hn
    have hempty : {t | ∃ f ∈ X.m, f ≠ 0 ∧ t = v f} = (∅ : Set ℝ) := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨f, hf, hf', _⟩
      obtain ⟨a, _, he'⟩ := hI.2.2 f hf
      exact hf' (by simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using he')
    rw [idealOrder, hempty, Real.sInf_empty] at hv
    exact lt_irrefl _ hv
  have hi := systemInversion hp hd X Y ha BX I hne hI.2.1 hI.1 c hpos htest
  have hy : threshold Y B.val ≤ c := by
    rw [hc, ceiling]
    apply le_csSup _ (show threshold Y B.val ∈ {s | ∃ W, Descendant Z W ∧
      s = threshold W B.val} from ⟨Y, hdesc, rfl⟩)
    by_contra hn
    rw [hc, ceiling, Real.sSup_of_not_bddAbove hn] at hpos
    exact lt_irrefl _ hpos
  have hfixed := (fixedDiscrepancy hp Y).2.1
  have hord : idealOrder X.m Y.v = idealOrder I Y.v :=
    order_generated hI hne (chart_weight hfixed) fun f hf' => by
      have hh := ha.1 hf'
      rw [(restoreDVR Y).1] at hh
      exact hh.2
  have hinv : Inverted Y BX.val X.m c := by
    intro v d s' hq hp' hv
    rw [hord, order_generated hI hne (chart_weight hq) (fun f hf' => hp'.1 f (ha.1 hf'))]
    exact hi v d s' hq hp' hv
  have hbound := roundOrder hp hd X Y ha BX hbx c hpos hinv hy
  rw [hord] at hbound
  refine ⟨htest, ?_, hbound⟩
  rcases hbound.eq_or_lt with eq | lt
  · exact equalitySupport Y B.val I c hi eq
  · exact strictSupport hp hd Z Y hdesc B I hne hI.2.1 c
      (hbal X Y I t (sel _ (min_le_right _ _)) lt).1

include alg ch in
-- @proof pt:4 | 7702 | frontier
/-- In the countable case the supremum of point thresholds is positive
and rational. After a selected transition every subtree has the same
supremum. Each individual threshold is bounded by the floor length bound. -/
theorem persistentSupremum (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (n : ℕ) (hn : topologicalKrullDim T.S = n)
    (Z : Chart T) (hf : Z.Failed) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ (c : ℚ) (X Y : Chart T), 0 < c ∧ (c:ℝ) ≤ 2*((n:ℝ)-1) ∧
      ceiling Z B.val = c ∧ Descendant Z X ∧ Transition X Y ∧ Y.Failed ∧
      ∀ W, Descendant Y W → ceiling W B.val = c := by
  let c := ceiling Z B.val
  obtain ⟨hpos,hbound,hmax⟩ := boundCeiling hp hd hk n hn Z hf B hb
  obtain ⟨r,hr,hr',hround⟩ := roundedSupport hp hd Z hf B hb c rfl hpos
  obtain ⟨s,hs,_,hbal⟩ := balanceStrict hp hd Z hf B hb c rfl hpos
  obtain ⟨a,ha,hcof⟩ := cofinalTower hp hd hk Z hf B hb
  let ρ := min r (min s a)
  have hρ : 0 < ρ := lt_min hr (lt_min hs ha)
  have hρr : ρ ≤ r := min_le_left ..
  have hρs : ρ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have hρa : ρ ≤ a := (min_le_right ..).trans (min_le_right ..)
  let L : Set ℝ := {u | ∃ X, Descendant Z X ∧ u = threshold X B.val}
  have hne : L.Nonempty := ⟨_,Z,Relation.ReflTransGen.refl,rfl⟩
  obtain ⟨_,⟨X,hX,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne (sub_lt_self c hρ)
  have hnear' : c-a < threshold X B.val := (sub_le_sub_left hρa c).trans_lt hnear
  obtain ⟨R⟩ := hcof X hX hnear'
  obtain ⟨Y,I,t,hsel,hi,ho⟩ := select_near hp hd hX B hb (hρr.trans_lt hr') hnear R
  have hsel' (u : ℝ) (hu : ρ ≤ u) : Selected B X Y I t c u := by
    obtain ⟨hX',he,hy,hI,ht,hrest⟩ := hsel
    exact ⟨hX',he,hy,hI,(sub_le_sub_left hu c).trans_lt ht,hrest⟩
  obtain ⟨-,hxy,hy,hI,ht,ht',hm,hq⟩ := hsel' r hρr
  have hY : Descendant Z Y := hX.tail ⟨hxy,hy⟩
  obtain ⟨-,hsupp,hle⟩ := hround X Y hX hxy hy I hI t ht ht' hm hq
  have hR (W : Chart T) (hw : Descendant Y W) :
      Nonempty (Tower B W (ceiling W B.val)) := by
    obtain ⟨M,he,hM⟩ := rebase_marks hX B hb
    have hxw : Descendant X W := Relation.ReflTransGen.head ⟨hxy,hy⟩ hw
    have ht := thresholdMonotone hp X W hxw M hM
    rw [he] at ht
    exact hcof W (hY.trans hw) (hnear'.trans_le ht)
  have hsat := saturated_branch hp hd hb hsel hi hsupp hmax hR
  have hrat : ∃ b : ℚ, c = b := by
    rcases hle.eq_or_lt with he|hlt
    · exact rational_floor B I hi hI.2.1 ho he
    by_contra hirr
    obtain ⟨d,hd',hrows⟩ := (hbal X Y I t (hsel' s hρs) hlt).2 hirr
    have h := strictSupport hp hd Z Y hY B I hi hI.2.1 d hrows
    exact hd'.not_ge ((hsat Y Relation.ReflTransGen.refl).2 d h)
  obtain ⟨b,hb'⟩ := hrat
  have hpb : 0 < (b:ℝ) := hb' ▸ (show 0 < c from hpos)
  refine ⟨b,X,Y,by exact_mod_cast hpb,hb'.symm.trans_le hbound,hb',hX,hxy,hy,?_⟩
  exact fun W hw => (hsat W hw).1.trans hb'

include alg ch in
-- @supports pt:buildSequence
-- @proof pt:chooseMarks | 7754 | research
/-- List all nonzero complement functions and choose successively small
rational weights so that the earlier threshold gaps remain valid. The
resulting selected transitions support every earlier row. -/
theorem chooseMarks (hp : p.Prime) (hd : InRange p T)
    [Countable k] (hk : LargeConstants k) (Z : Chart T) (hf : Z.Failed) :
    Nonempty (MarkingTower Z) := by
  obtain ⟨n,hn⟩ := dimension_nat_in_range hd
  refine Marking.construct ⟨fun h => h, fun h _ => h, fun _ => .refl,
    fun {_ _ _ _} h₁ h₂ h₃ h₄ => plt_subtract h₁ h₂ h₃ h₄,
    fun {_ _ _} h => chart_nonnegative h, fixedDiscrepancy hp, restoreDVR,
    computesThreshold hp, thresholdMonotone hp, ?_, ?_,
    ?_, ?_, ?_, fun W => W.compact_Q hp⟩ Z hf
  · intro X Y ha B hb c ρ hc h R
    obtain ⟨W,I,t,hsel,hi,ho⟩ := select_near hp hd ha B hb hc h R
    exact ⟨W,I,t,hsel,.refl,hi,ho⟩
  · intro W hw _ B hb c he hpos
    obtain ⟨r,hr,hr',h⟩ := roundedSupport hp hd W hw B hb c he hpos
    exact ⟨r,hr,hr',fun X Y hx ht hy _ => h X Y hx ht hy⟩
  · intro X hx _ B hb
    obtain ⟨c,W,Y,hc,-,he,hW,hT,hf,h⟩ := persistentSupremum hp hd hk n hn X hx B hb
    exact ⟨c,W,Y,hc,he,hW,hT,hf,.refl,h⟩
  · intro X hx _ B hb
    obtain ⟨hpos,-,h⟩ := boundCeiling hp hd hk n hn X hx B hb
    exact ⟨hpos,h⟩
  · intro X hx _ B hb
    obtain ⟨ρ,hρ,h⟩ := cofinalTower hp hd hk X hx B hb
    refine ⟨ρ,hρ,fun W hw hh => ?_⟩
    obtain ⟨R⟩ := h W hw hh
    exact ⟨R,fun i => .refl⟩

end BCHM.Graphs
end
