module
public import BCHM.Types.Graphs
import BCHM.Numerical
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! First scaling wall for a nef upper endpoint. The length bound is
only required along rays negative on an exceptional component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

private theorem bounded_degrees (hx : IsNormal X.S)
    (D : Divisor X) (hd : RCartier D) (hq : QCartier D) (m M : ℝ) :
    {t : ℝ | t ∈ Set.Icc m M ∧ ∃ Z : Curve X, degree Z D = t}.Finite := by
  obtain ⟨d,hpos,h⟩ := hq
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hpos
  apply ((Set.finite_Icc ⌊(d : ℝ)*m⌋ ⌈(d : ℝ)*M⌉).image (fun z : ℤ => (z : ℝ)/d)).subset
  rintro _ ⟨⟨h₀,h₁⟩,Z,rfl⟩
  obtain ⟨z,hz⟩ := integralDegree hx Z _ h
  rw [← Nat.cast_smul_eq_nsmul ℝ,Session1.degree_smul hx Z hd] at hz
  refine ⟨z,⟨?_,?_⟩, (div_eq_iff hd'.ne').mpr (by rw [← hz,mul_comm])⟩
  · exact_mod_cast ((Int.floor_le _).trans ((mul_le_mul_of_nonneg_left h₀ hd'.le).trans_eq hz))
  · exact_mod_cast (hz.symm.trans_le ((mul_le_mul_of_nonneg_left h₁ hd'.le).trans (Int.le_ceil _)))

/-- Integrality of degrees after clearing fixed denominators bounds all
ratios above an arbitrary positive cutoff, including a nef upper endpoint. -/
theorem rational_threshold_of_rays (a : Modification X W)
    (hx : IsNormal X.S) (hf : QFactorial X) (D C : Divisor X)
    (hq : QCartier D) (hqC : QCartier C)
    (v : ℝ) (hv : 0 < v) (hu : Nef a.f (D+v • C)) (hn : ¬ Nef a.f D)
    (P : CurveClass X → Prop) (M : ℝ)
    (hneg : ∀ L, ¬Nef a.f L → ∃ α, Extremal a.f α ∧ α L < 0 ∧ (α D < 0 → P α))
    (hshort : ∀ α, Extremal a.f α → α D < 0 → (P α) →
      ∃ Z : Curve X, OnRay α Z.cls ∧ 0 < -degree Z D ∧ -degree Z D ≤ M) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧ Nef a.f (D+u • C) ∧
      Extremal a.f α ∧ α D < 0 ∧ (P α) ∧ α (D+u • C) = 0 := by
  have rc := realCartierOfFactorial hf
  let S := {t : ℝ | ∃ α, Extremal a.f α ∧ α D < 0 ∧ (P α) ∧
    0 < α C ∧ t = -α D / α C}
  have hhi (α) (he : Extremal a.f α) : 0 ≤ α D + v * α C := by
    rw [← Session1.cone_linear hx (rc _) (rc _) v he.1]
    exact Session1.cone_nonneg (rc _) ((nefCurveCriterion _ a.projective hx _ (rc _)).mp hu) he.1
  have better (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ v) (h : ¬Nef a.f (D+t • C)) :
      ∃ u ∈ S, t < u := by
    obtain ⟨α,he,ha,hf⟩ := hneg _ h
    rw [Session1.cone_linear hx (rc _) (rc _) _ he.1] at ha
    have hC : 0 < α C := by
      by_contra! hh
      linarith [hhi α he,mul_le_mul_of_nonpos_right ht' hh]
    have hD : α D < 0 := by linarith [mul_nonneg ht hC.le]
    exact ⟨_,⟨α,he,hD,hf hD,hC,rfl⟩,(lt_div_iff₀ hC).mpr (by linarith)⟩
  obtain ⟨l,hl,hl'⟩ := better 0 le_rfl hv.le (by simpa using hn)
  have hfinite : (S ∩ Set.Ici l).Finite := by
    apply (((bounded_degrees hx D (rc _) hq (-M) 0).prod
      (bounded_degrees hx C (rc _) hqC 0 (M/l))).image (fun x => -x.1/x.2)).subset
    rintro _ ⟨⟨α,he,hD,hE,hC,rfl⟩,hcmp⟩
    obtain ⟨Z,⟨s,hs,hZ⟩,hz,hz'⟩ := hshort α he hD hE
    have deg (G) : degree Z G = s * α G := by
      simpa [Curve.cls,rc] using congrFun hZ G
    have hsp : 0 < s := lt_of_le_of_ne hs (by
      intro e
      rw [deg,← e,zero_mul,neg_zero] at hz
      exact (lt_irrefl _ hz))
    have hc : 0 < degree Z C := by rw [deg];exact mul_pos hsp hC
    have heq : -degree Z D / degree Z C = -α D / α C := by
      rw [deg D,deg C,← mul_neg,mul_div_mul_left _ _ hsp.ne']
    have hcap : degree Z C ≤ M / l := by
      change l ≤ -α D / α C at hcmp
      rw [← heq, le_div_iff₀ hc] at hcmp
      exact (le_div_iff₀ hl').mpr (by rw [mul_comm];exact hcmp.trans hz')
    exact ⟨(degree Z D,degree Z C),⟨⟨⟨by linarith,by linarith⟩,Z,rfl⟩,⟨⟨hc.le,hcap⟩,Z,rfl⟩⟩,heq⟩
  let u := hfinite.toFinset.max' ⟨l,hfinite.mem_toFinset.mpr ⟨hl,le_rfl⟩⟩
  have humem : u ∈ S ∩ Set.Ici l := hfinite.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨⟨α,he,hD,hE,hC,hval⟩,hlu⟩ := humem
  have hmax {t} (ht : t ∈ S ∩ Set.Ici l) : t ≤ u :=
    Finset.le_max' _ _ (hfinite.mem_toFinset.mpr ht)
  have huv : u ≤ v := by rw [hval,div_le_iff₀ hC]; linarith [hhi α he]
  have hpos : 0 < u := hl'.trans_le hlu
  refine ⟨u,α,hpos,huv,?_,he,hD,hE,?_⟩
  · by_contra hnot
    obtain ⟨t,ht,hut⟩ := better u hpos.le huv hnot
    exact hut.not_ge (hmax (show t ∈ S ∩ Set.Ici l from ⟨ht,le_trans hlu hut.le⟩))
  · rw [Session1.cone_linear hx (rc _) (rc _) _ he.1,hval,div_mul_cancel₀ _ hC.ne',add_neg_cancel]

theorem rational_exceptional_threshold (a : Modification X W)
    (hx : IsNormal X.S) (hf : QFactorial X) (D C : Divisor X)
    (hq : QCartier D) (hqC : QCartier C)
    (v : ℝ) (hv : 0 < v) (hu : Nef a.f (D+v • C)) (hn : ¬ Nef a.f D)
    {r : ℕ} (E : Fin r → Prime X) (M : ℝ)
    (hneg : ∀ L, ¬Nef a.f L → ∃ α, Extremal a.f α ∧ α L < 0 ∧ ∃ i, α (E i).divisor < 0)
    (hshort : ∀ α, Extremal a.f α → α D < 0 → (∃ i, α (E i).divisor < 0) →
      ∃ Z : Curve X, OnRay α Z.cls ∧ 0 < -degree Z D ∧ -degree Z D ≤ M) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧ Nef a.f (D+u • C) ∧
      Extremal a.f α ∧ α D < 0 ∧ (∃ i, α (E i).divisor < 0) ∧ α (D+u • C) = 0 := by
  refine rational_threshold_of_rays a hx hf D C hq hqC v hv hu hn
    (fun α => ∃ i, α (E i).divisor < 0) M ?_ hshort
  intro L hL
  obtain ⟨α,he,ha,h⟩ := hneg L hL
  exact ⟨α,he,ha,fun _ => h⟩

end BCHM.Graphs
end
