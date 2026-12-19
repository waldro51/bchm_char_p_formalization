module

public import BCHM.Session1.SystemsIncidenceCriterion
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsOrders
import BCHM.Session1.Linear
import BCHM.Session2.DilutionRegular
import BCHM.Session2.DilutionTotal
import BCHM.Dilution
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! The strict estimate uses the strict gap between the incidence
constant and one, including at places of zero reduced discrepancy. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Dilution Session1
variable {k : Type u} [Field k] {p n l N : ℕ} {X Y : Variety k}
    {K B : Divisor X} {J G T : Divisor Y} {A : Fin n → Fin N → Divisor Y}

theorem snc_proj [PerfectField k] [IsNormal (line X).S] (hx : IsNormal X.S)
    (hs : Smooth X.toSpec) (h : ∀ x, SNCAt B x) : ∀ y, SNCAt (pullLinear B) y := by
  intro y
  have := lineRegular hs
  obtain ⟨_,r,t,hr,ht,j,hj,hg⟩ := h (proj X y)
  obtain ⟨n,u,e,hn,hu,he⟩ := extend_parameters hs y t hr ht
  obtain ⟨f,hf⟩ := through_injection B y
  refine ⟨isRegularLocalRing_stalk_of_smooth_over_field (line X).toSpec y,n,u,hn,hu,
    fun P => e (j (f P)),e.injective.comp (hj.comp f.injective),fun P => ?_⟩
  rw [he]
  exact push_parameter hx (hf P) (hg (f P))

theorem below_proj (h : ∀ P, B P < 1) : ∀ Q, pullLinear B Q < 1 := by
  intro Q
  change pull B Q < 1
  rcases primeOrGeneric Q with hq|hq
  · rw [pull_prime (P := Q) (Q := ⟨_,hq⟩) B rfl]
    exact h _
  rw [pull_generic B hq]
  exact zero_lt_one

variable [IsAlgClosed k] [CharP k p]

set_option maxHeartbeats 1100000 in
theorem GoodList.klt (h : GoodList T l A) (hp : p.Prime)
    (hl : 0 < l) (hn : l*(l+1)*(2*l+1) < N)
    (hs : Smooth Y.toSpec) (hJ : IsCanonical J) (ht : ReducedSNC T)
    (hG : G ≤ T) (hg : ∀ y, SNCAt G y) (hlt : ∀ P, G P < 1)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1) :
    Klt J (G+∑ i, (w i/N) • ∑ j, A i j) := by
  have hr : Graphs.Regular Y := fun x => (ht.2 x).1
  have hy := hr.normal
  have hb : SubPair J T := ⟨hy,hJ,hr.realCartier _⟩
  have hC : SubPair J G := ⟨hy,hJ,hr.realCartier _⟩
  have hs' := (sncSubLC J T hb ht.2).mpr (fun P => by
    rcases ht.1 P with h|h <;> simp [h])
  intro W hw' a
  obtain ⟨L,⟨hL,hL'⟩,hu⟩ := canonicalLift a hy hw' J hJ
  refine ⟨L,hL,hL',fun E => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hs'.2 W hw' a E
  obtain ⟨z,hz⟩ := (pullbackCoeffUnique hy hw' a E _ (hr.realCartier (T-G))).exists
  have hz' := coeffNonneg hy hw' (hr.realCartier (T-G)) (sub_nonneg.mpr hG) hz
  have he : LogDiscrepancy a J G E (d+z) := by
    simpa only [neg_one_smul,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg,sub_sub_cancel] using
      discSub hd (coeffSmul hz (-1))
  choose v hv using fun i j =>
    (pullbackCoeffUnique hy hw' a E _ (hr.realCartier (A i j))).exists
  have hle (i j) : v i j ≤ l*d := by
    obtain ⟨hc,ha,hb⟩ := h.1 i j
    exact limitBound hp hl (divisorialTraceBound hp hs J T _ hJ ht hc ha _ hl hb hw' a E
      d _ hd (hv i j))
  have hbound := estimate_factor hn hd' w hw v hle _ (h.2 (a.f E.val)) (fun i j hn => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hm
    exact hn ((hv i j).unique (offSupport a E hm) hy))
  obtain ⟨r,hr',hpos⟩ := sncTest hC hg true hlt hw' a E
  change 0 < r at hpos
  rw [discUnique hC hw' hr' he] at hpos
  have hn' : (l:ℝ)*(l+1)*(2*l+1) < N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hn'
  have hlt' : ∑ i, w i/N * ∑ j, v i j < d+z := by
    rcases hd'.eq_or_lt with e|h
    · apply hbound.trans_lt
      rw [← e,mul_zero]
      rwa [← e] at hpos
    exact hbound.trans_lt ((mul_lt_of_lt_one_left h ((div_lt_one hn₀).mpr hn')).trans_le
      (le_add_of_nonneg_right hz'))
  obtain ⟨L',hl,hl',hval⟩ := discSub he (coeffSum Finset.univ fun i =>
    coeffSmul (coeffSum Finset.univ (hv i)) (w i/N))
  obtain rfl := hu L' ⟨hl,hl'⟩
  exact ⟨_,hval,sub_lt_self _ (sub_pos.mpr hlt')⟩

theorem crepant_le {a : Modification Y X} (h : LC K B) (hy : IsNormal Y.S)
    (hJ : IsCanonical J) (hpush : PushesTo a J K) (hp : PullsTo a (K+B) (J+G))
    (Q : Prime Y) : G Q ≤ 1 := by
  obtain ⟨d,hd,hd'⟩ := h.2.2 Y hy a Q
  have hd1 : LogDiscrepancy a K B Q (1-G Q) := by
    refine ⟨J,hJ,hpush,?_⟩
    convert hp Q using 1
    rw [Finsupp.add_apply]
    ring
  rw [discUnique h.2.1 hy hd hd1] at hd'
  exact sub_nonneg.mp hd'

variable {M : Fin n → Mark X}

set_option maxHeartbeats 1600000 in
theorem equivalence (h : LC K B) (R : ResolvedSystems K B M)
    [IsNormal (line R.Y).S] (hp : p.Prime)
    (hl : 0 < l) (hn : l*(l+1)*(2*l+1) < N)
    (b : Modification (line R.Y) (line X))
    {T : Divisor R.Y} (ht : ReducedSNC T)
    (hbound : ∀ w, TestSystems K B M w false → R.G + ∑ i, w i • R.F i ≤ T)
    (hbase : LC (pullLinear K) (pullLinear B)) (hj : IsCanonical (pullLinear R.L))
    (hpush : PushesTo b (pullLinear R.L) (pullLinear K))
    (hcrep : PullsTo b (pullLinear K+pullLinear B) (pullLinear R.L + pullLinear R.G))
    {D : Fin n → Divisor (line X)} {A : Fin n → Fin N → Divisor (line R.Y)}
    (hD : ∀ i, 0 ≤ D i ∧ QCartier (D i)) (hA : GoodList (pullLinear T) l A)
    (hP : ∀ i, PullsTo b (D i) (N • pullLinear (R.F i) + ∑ j, A i j))
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1) :
    (TestSystems K B M w false ↔ LC (pullLinear K)
      (pullLinear B + ∑ i, (w i/N) • D i)) ∧
    (TestSystems K B M w true ↔ KltPair (pullLinear K)
      (pullLinear B + ∑ i, (w i/N) • D i)) := by
  let G := R.G + ∑ i, w i • R.F i
  let H := pullLinear G + ∑ i, (w i/N) • ∑ j, A i j
  let C := pullLinear B + ∑ i, (w i/N) • D i
  have hy : Graphs.Regular R.Y := fun y => (ht.2 y).1
  have ht' := reduced_proj R.base.1 R.smooth ht
  have hH : PullsTo b (pullLinear K+C) (pullLinear R.L+H) := by
    simpa only [H,G,map_add,map_sum,map_smul] using
      weightedPull b (Nat.zero_lt_of_lt hn) hcrep hP w
  have he (P : Prime R.Y) : ∃ Q : Prime (line R.Y), G P ≤ H Q := by
    obtain ⟨Q,hQ⟩ := lift_prime hy P
    have hle : pullLinear G ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      smul_nonneg (div_nonneg (hw i).1 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ => (hA.1 i j).2.1))
    exact ⟨Q,(pull_prime G hQ).symm.le.trans (hle Q)⟩
  have hm (h' : TestSystems K B M w false) : pullLinear G ≤ pullLinear T :=
    le_proj (hbound _ h')
  have hweak (h' : TestSystems K B M w false) : LC (pullLinear K) C := by
    apply GoodList.row hA hp hl hn (lineRegular R.smooth) hj ht' b hbase
      hpush hcrep hP hD w hw
    simpa only [G,map_add,map_sum,map_smul] using hm h'
  refine ⟨⟨hweak,fun hlc => (criterion h R w false).mpr fun P => ?_⟩,?_,?_⟩
  · obtain ⟨Q,hQ⟩ := he P
    exact hQ.trans (crepant_le hlc inferInstance hj hpush hH Q)
  · intro hk
    have hlt : ∀ P, G P < 1 := (criterion h R w true).mp hk
    have hlc := (criterion h R w false).mpr fun P => (hlt P).le
    have hbase' := hweak hlc
    have hk' : Klt (pullLinear R.L) H := GoodList.klt hA hp hl hn
      (lineRegular R.smooth) hj ht' (hm hlc) (snc_proj R.base.1 R.smooth (R.snc w))
      (below_proj hlt) w hw
    exact ⟨hbase'.2.1,hbase'.1,Klt.descends hbase'.2.1 b inferInstance hpush hH hk'⟩
  intro hk
  refine (criterion h R w true).mpr fun P => ?_
  obtain ⟨Q,hQ⟩ := he P
  exact hQ.trans_lt (Klt.bound hk.1 hk.2.2 b inferInstance _ _ hj hpush hH Q)
end BCHM.Bounded.Incidence
end
