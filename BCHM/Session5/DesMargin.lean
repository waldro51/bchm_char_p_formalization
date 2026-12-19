module

public import BCHM.Session5.DesDominant
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.NormNum

/-! Openness on finite spans and in numerical coordinates, applied successively
to an approximation on the base and a sequence of traces upstairs. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W V U : Variety k} {π : X.S ⟶ U.S}

lemma scalePositive {A : Divisor X} (ha : Ample π A) {t : ℝ} (ht : 0 < t) :
    Ample π (t • A) := by
  obtain ⟨n, c, F, hc, rfl⟩ := ha
  exact ⟨n, fun i => t * c i, F, fun i => ⟨mul_pos ht (hc i).1, (hc i).2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

variable [IsAlgClosed k]

lemma addPositive (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {A D : Divisor X} (ha : Ample π A) (hd : Ample π D) : Ample π (A + D) := by
  apply (ampleConeCriterion π hπ hx _ (realAdd (ampleReal ha) (ampleReal hd))).mpr
  intro α hα hne
  have hp := (ampleConeCriterion π hπ hx _ (ampleReal ha)).mp ha α hα hne
  have hq := (ampleConeCriterion π hπ hx _ (ampleReal hd)).mp hd α hα hne
  have hl := cone_linear hx (ampleReal ha) (ampleReal hd) 1 hα
  rw [one_smul, one_mul] at hl
  rw [hl]
  exact add_pos hp hq

lemma ampleFinitePerturb (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {ι : Type*} (F : ι → Divisor X) (hF : ∀ i, RCartier (F i)) (c : ℕ → ι → ℝ)
    (hc : ∀ j, Tendsto (fun i => c i j) atTop (𝓝 0)) (s : Finset ι)
    (A : Divisor X) (ha : Ample π A) :
    ∀ᶠ i in atTop, Ample π (A + ∑ j ∈ s, c i j • F j) := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact Eventually.of_forall fun _ => by simpa using ha
  | @insert j s hj ih =>
    let H := (1/2 : ℝ) • A
    have hh : H + H = A := by
      unfold H
      rw [← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]
    have hH : Ample π H := scalePositive ha (by norm_num)
    obtain ⟨ε, he, hopen⟩ := ampleOpen π hπ hx H (F j) hH (hF j)
    filter_upwards [ih H hH, (hc j).abs.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa))] with i hi h
    have hsum := addPositive hπ hx (hopen (c i j) h) hi
    rw [Finset.sum_insert hj]
    rwa [add_add_add_comm, hh] at hsum

lemma ampleCoordPerturb (hπ : ProjectiveOver π) (hx : Regular X)
    (C : CartierCoordinates π) (A : Divisor X) (ha : Ample π A)
    (T : ℕ → Divisor X) (hc : Tendsto (fun i => C.coord (T i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Ample π (A - T i) := by
  have hn := normalOfRegular hx
  have hr := Dilution.realCartierOnRegular hn hx
  have hc' : ∀ j, Tendsto (fun i => - C.coord (T i) j) atTop (𝓝 0) := by
    intro j
    simpa using (tendsto_pi_nhds.mp hc j).neg
  filter_upwards [ampleFinitePerturb hπ hn C.basis (fun j => realCartier (C.cartier j))
    (fun i j => - C.coord (T i) j) hc' Finset.univ A ha] with i hi
  let D := ∑ j, C.coord (T i) j • C.basis j
  have h : Ample π (A - D) := by
    simpa only [D, sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using hi
  apply (ampleConeCriterion π hπ hn _ (hr _)).mpr
  intro α hα hne
  have he : NumEq π (A - T i) (A - D) := by
    apply (C.detects _ _ (hr _) (hr _)).mpr
    rw [map_sub, map_sub, (C.detects (T i) D (hr _) (hr _)).mp (C.expression _ (hr _))]
  rw [cone_eq (hr _) (hr _) (fun _ hv => degree_eq hn (hr _) (hr _) he hv) hα]
  exact (ampleConeCriterion π hπ hn _ (hr _)).mp h α hα hne

lemma ampleBaseApproximation (f : W.S ⟶ V.S) (β : V.S ⟶ U.S)
    (hπ : ProjectiveOver (f ≫ β)) (hs : Function.Surjective f)
    (hw : IsNormal W.S) (hv : IsNormal V.S) {A L : Divisor W} {B : Divisor V}
    (ha : Ample (f ≫ β) A) (hl : ProperRestriction f B L)
    (t : ℕ → ℝ) (htp : ∀ i, 0 < t i) (D : ℕ → Divisor V) (hd : Approximates t B D) :
    ∀ᶠ i in atTop, ∃ M, ProperRestriction f (D i) M ∧ Ample (f ≫ β) (M + t i • A - L) := by
  obtain ⟨_, n, F, c, hF, hD, hc⟩ := hd
  choose G hg hp using fun j => properCartierExists hs hv (hF j)
  filter_upwards [ampleFinitePerturb hπ hw G (fun j => realCartier (hg j))
    (fun i j => c i j / t i) hc Finset.univ A ha] with i hi
  refine ⟨L + ∑ j, c i j • G j, ?_, ?_⟩
  · rw [hD i]
    simpa only [one_smul] using properLinear hl (properSum hp (c i) Finset.univ) 1
  have hp := scalePositive hi (htp i)
  simp only [smul_add, Finset.smul_sum, ← mul_smul, mul_div_cancel₀ _ (htp i).ne'] at hp
  rwa [add_assoc, add_sub_cancel_left, add_comm]

end BCHM.NV
end
end
