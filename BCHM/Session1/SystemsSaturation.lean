module

public import BCHM.Numerical
import BCHM.Session1.SystemsPrimitive
import BCHM.Session4.StageRestrict
import BCHM.Session4.StageFibreCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import Mathlib.Tactic.Linarith

/-! Saturation for a vertical prime. The intersection argument in
BasePointFreeStages applies before running any program. Fibre
connectedness here follows directly from the contraction hypothesis. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
open BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem realCartierOfCartier {D : Divisor X} (h : Cartier D) : RCartier D := by
  exact ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

private theorem realCartierOfQCartier {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨m, hm, hc⟩ := h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => m • D, fun _ => hc, ?_⟩
  rw [Fin.sum_univ_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm', one_smul]

private theorem verticalDegree [IsAlgClosed k] (hn : IsNormal X.S) (C : Curve X)
    {D : Divisor X} (hq : QCartier D) (he : 0 ≤ D)
    (hnot : ¬ Set.range (⇑C.f) ⊆ support D) :
    0 ≤ degree C D ∧ ((Set.range (⇑C.f) ∩ support D).Nonempty → 0 < degree C D) := by
  obtain ⟨m, hm, hc⟩ := hq
  have hsup : support (m • D) = support D := by
    have hms : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hf : (m • D).support = D.support := by
      ext E
      simp [← Nat.cast_smul_eq_nsmul ℝ, hms]
    simp [support, hf]
  have hη : C.f (genericPoint C.T.S) ∉ support (m • D) := by
    rw [hsup]
    intro hη
    apply hnot
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map C.f.continuous).mem_closed
      (isClosedDivisorSupport D) hη
  obtain ⟨G, hg, heG, hG⟩ := restrictEffectiveCartier C.normal hn hc (nsmul_nonneg he m) hη
  have hr : Restricts C.f (m • D) G := ⟨1, fun _ => 1, fun _ => _, fun _ => _,
    fun _ => hg, by simp, by simp⟩
  have hn' := (degreeRestriction C _ (realCartierOfCartier hc) hn).2 _ hr
  have hnG : 0 ≤ G.sum (fun _ x => x) := Finset.sum_nonneg fun E _ => heG E
  rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hn C
    (realCartierOfQCartier ⟨m, hm, hc⟩)] at hn'
  refine ⟨nonneg_of_mul_nonneg_right (hn' ▸ hnG) (Nat.cast_pos.mpr hm), ?_⟩
  rintro ⟨_, ⟨y, rfl⟩, hy⟩
  have hyG : y ∈ support G := by rw [hG, hsup]; exact hy
  obtain ⟨E, hE, _⟩ := Set.mem_iUnion₂.mp hyG
  have hdeg : 0 < G.sum (fun _ x => x) := Finset.sum_pos'
    (fun E _ => heG E) ⟨E, hE, lt_of_le_of_ne (heG E) (Finsupp.mem_support_iff.mp hE).symm⟩
  exact pos_of_mul_pos_right (hn' ▸ hdeg) (Nat.cast_nonneg m)

/-- Every fibre meeting an effective anti-nef prime lies in that prime. -/
theorem verticalSaturation [IsAlgClosed k] (hx : IsNormal X.S) (hf : Contraction π)
    (S : Prime X) (hq : QFactorial X) (hn : Nef π (-S.divisor)) :
    π ⁻¹' (π '' support S.divisor) ⊆ support S.divisor := by
  have : IsProper π := isProper_of_isProjectiveMorphism _ hf.1.1
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hC := isClosedDivisorSupport S.divisor
  have hF := (π.isClosedMap _ hC).preimage π.continuous
  intro x hx'
  by_contra hnot
  obtain ⟨w,⟨hw,hnw⟩,hwc⟩ := nonempty_inter_closedPoints
    (show ((π ⁻¹' (π '' support S.divisor)) ∩ (support S.divisor)ᶜ).Nonempty from ⟨x,hx',hnot⟩)
    (hF.isLocallyClosed.inter hC.isOpen_compl.isLocallyClosed)
  obtain ⟨a,ha,haw⟩ := hw
  have hy : IsClosed ({π w} : Set U.S) := by
    rw [← Set.image_singleton]
    exact π.isClosedMap _ hwc
  have hconn := π.isConnected_preimage_singleton_of_isIso_app hf.2.2.2 (π w)
  obtain ⟨C,hv,hhit,hout⟩ := exists_verticalCurve_crossing_of_connected hf (π w) hy
    (support S.divisor) hC hconn ⟨a,haw,ha⟩ ⟨w,rfl,hnw⟩
  have he : 0 ≤ S.divisor := by
    intro Q
    simp [Prime.divisor, Finsupp.single_apply]
    split <;> simp
  have hD := hq _ (integralPrime S)
  have hpos := (verticalDegree hx C hD he hout).2 hhit
  have hnon := (nefCurveCriterion π hf.1 hx (-S.divisor) hn.1).mp hn C hv
  have hneg : degree C (-S.divisor) = -degree C S.divisor := by
    simpa only [neg_one_smul, neg_one_mul] using
      Session1.degree_smul hx C (realCartierOfQCartier hD) (-1)
  linarith

end BCHM.Bounded
end
