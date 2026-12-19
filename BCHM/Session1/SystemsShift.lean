module

public import BCHM.Session1.SystemsOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.RatLemmas

/-! Single rational divisors as linear systems and support inequalities
for a finite set of places. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u

namespace BCHM.Bounded

attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {X Y : Variety k} {n : ℕ} {K B D : Divisor X}

/-- The divisor system with the unique member D. -/
theorem constantPrincipal (x : X.F) (hx : x ∈ Submodule.span k ({1} : Set X.F))
    (hx' : x ≠ 0) : Principal 0 x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c ≠ 0 := by rintro rfl; simp at hx'
  refine ⟨hx', fun P => ?_⟩
  let g := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop).hom
  have h : ord P (algebraMap k X.F c) = 0 :=
    Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map g)
      (show P.val ∈ (⊤ : X.S.Opens) from trivial)
  simp [Algebra.smul_def, h]

def divisorMark (h : 0 ≤ D ∧ QCartier D) : Mark X where
  G := D
  V := Submodule.span k {1}
  finite := Module.Finite.iff_fg.mpr ⟨{1}, by simp⟩
  ne := by
    intro he
    have hx : (1 : X.F) ∈ Submodule.span k ({1} : Set X.F) :=
      Submodule.subset_span (Set.mem_singleton _)
    simp [he] at hx
  rational := h.2
  effective := by
    intro f hf hf0 P
    rw [← (constantPrincipal f hf hf0).2 P, Finsupp.zero_apply, add_zero]
    exact h.1 P

theorem divisorOrder (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {a : Modification Y X} {E : Prime Y} (h : 0 ≤ D ∧ QCartier D) {z : ℝ}
    (hz : PullbackCoeff a D E z) : MarkOrder a E (divisorMark h) z := by
  refine ⟨z, hz, ⟨1, Submodule.subset_span (Set.mem_singleton _), one_ne_zero,
    by simp [ord, Scheme.ord_one]⟩, ?_⟩
  rintro _ ⟨x, hx', hx0, rfl⟩
  have hc := coeffPrincipal (a := a) (E := E) (constantPrincipal x hx' hx0)
  have h0 := (pullbackCoeffUnique hx hy a E 0
    Session1.realZero).unique hc
    (coeffZero a E)
  exact le_of_eq (by rw [h0, add_zero])

theorem lcDivisorTest [IsAlgClosed k] (h : RationalPair K B)
    {D : Fin n → Divisor X} (hD : ∀ i, 0 ≤ D i ∧ QCartier (D i))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    LC K (B + ∑ i, w i • D i) ↔
    TestSystems K B (fun i => divisorMark (hD i)) w false := by
  have hx := h.1.1.1
  constructor
  · intro hl Y hy a E
    obtain ⟨d, hd, hd'⟩ := discPositive h.1 hy a E
    choose v hv using fun i =>
      (pullbackCoeffUnique hx hy a E (D i) (qCartierReal (hD i).2)).exists
    obtain ⟨z, hz, hz'⟩ := hl.2.2 Y hy a E
    have he := discUnique hl.2.1 hy hz (discSub hd'
      (coeffSum Finset.univ fun i => coeffSmul (hv i) (w i)))
    rw [he] at hz'
    exact ⟨d, v, hd', fun i => divisorOrder hx hy (hD i) (hv i), sub_nonneg.mp hz'⟩
  · intro ht
    refine ⟨add_nonneg h.1.2.1 (Finset.sum_nonneg fun i _ =>
      smul_nonneg (hw i) (hD i).1), ⟨hx, h.1.1.2.1, ?_⟩, fun Y hy a E => ?_⟩
    · rw [← add_assoc]
      exact Session1.realAdd h.1.1.2.2 (Session1.realSum _ _ fun i =>
        Session1.realSmul (qCartierReal (hD i).2) _)
    · obtain ⟨d, v, hd, hv, hle⟩ := ht Y hy a E
      have hc (i) : PullbackCoeff a (D i) E (v i) := by
        obtain ⟨z, hz⟩ := (pullbackCoeffUnique hx hy a E (D i) (qCartierReal (hD i).2)).exists
        rw [(hv i).unique hx hy (divisorOrder hx hy (hD i) hz)]
        exact hz
      exact ⟨_, discSub hd (coeffSum Finset.univ fun i => coeffSmul (hc i) (w i)),
        sub_nonneg.mpr hle⟩

/-- A rational perturbation separates a maximal active test from every
strictly larger rational number. -/
theorem finiteSupportSlope {ι : Type*} [Fintype ι]
    (δ d g : ι → ℝ) (hδ : ∀ i, 0 < δ i) (hd : ∀ i, d i ≤ δ i)
    (q v w a : ℝ) (hv : q < v) (ha : 0 ≤ a) (U : ℝ → Prop)
    (h : ∀ z e : ℚ, 0 < e → 0 < 1 - e*z →
      q < (1-(e:ℝ)*z)*v + e*w →
      (∀ i, (1-(e:ℝ)*z)*d i + e*g i ≤ δ i) → a ≤ z ∧ U z) :
    ∃ i, d i = δ i ∧ a ≤ g i / δ i ∧ ∀ z : ℚ, g i / δ i < z → U z := by
  have pert (z : ℚ) (hz : ∀ i, d i = δ i → g i / δ i ≤ z) : a ≤ z ∧ U z := by
    have he (i) : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → (1-e*z)*d i + e*g i ≤ δ i := by
      rcases (hd i).eq_or_lt with he|he
      · exact Eventually.of_forall fun e he' => by
          rw [he]
          linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (hδ i)).mp (hz i he)) he'.le]
      · have hc : Continuous (fun e : ℝ => (1-e*z)*d i + e*g i) := by fun_prop
        refine (hc.continuousAt.eventually (gt_mem_nhds (a := δ i) (by simpa using he))).mono ?_
        exact fun _ h _ => le_of_lt h
    have hv' : Continuous (fun e : ℝ => (1-e*z)*v + e*w) := by fun_prop
    have hc : Continuous (fun e : ℝ => 1-e*z) := by fun_prop
    have hgood : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < 1-e*(z : ℝ) ∧ q < (1-e*z)*v + e*w ∧
        ∀ i, 0 < e → (1-e*z)*d i + e*g i ≤ δ i := by
      exact (hc.continuousAt.eventually (lt_mem_nhds (by simp : (0 : ℝ) < 1-0*(z : ℝ)))).and
        ((hv'.continuousAt.eventually (lt_mem_nhds (by simpa using hv))).and
          (eventually_all.mpr he))
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
    obtain ⟨e, he, he'⟩ := exists_rat_btwn hε
    obtain ⟨hpos, hsum, hrow⟩ := hsmall (y := (e : ℝ))
      (by rwa [Real.dist_eq, sub_zero, abs_of_pos he])
    exact h z e (Rat.cast_pos.mp he) (by exact_mod_cast hpos) hsum fun i => hrow i he
  let S := Finset.univ.filter fun i => d i = δ i
  have hS : S.Nonempty := by
    by_contra hn
    have hne := (pert (-1) fun i hi => False.elim
      (hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)).1
    norm_num at hne
    linarith
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => g j / δ j) hS
  have hp (z : ℚ) (hz : g i / δ i < z) := pert z fun j hj =>
    (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).trans hz.le
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_, fun z hz => (hp z hz).2⟩
  by_contra! hlt
  obtain ⟨z, hz, hza⟩ := exists_rat_btwn hlt
  exact hza.not_ge (hp z hz).1

end BCHM.Bounded
end
end
