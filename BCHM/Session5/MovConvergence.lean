module

public import BCHM.Session5.MovLimit
public import BCHM.Session5.PartsComparison
import BCHM.Session2.DilutionRegular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Convergence of the corrected traces in absolute Cartier coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X W U Z : Variety k} {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

private lemma finiteExpansion (J : Divisor W) (s : Finset (Prime W)) (h : J.support ⊆ s) :
    J = ∑ F ∈ s, J F • F.divisor := by
  ext F
  rw [Finset.sum_apply',Finset.sum_eq_single F]
  · simp [Prime.divisor]
  · intro Q _ he
    simp [Prime.divisor,he]
  · intro hF
    simp [Finsupp.notMem_support_iff.mp fun he => hF (h he)]

lemma coordinateConvergence {φ : W.S ⟶ U.S} (C : CartierCoordinates φ)
    (N : ℕ → Divisor W) (D : Divisor W)
    (h : ∀ F, Tendsto (fun i => N i F) atTop (𝓝 (D F)))
    (hf : ∃ s : Finset (Prime W), ∀ i, (N i).support ⊆ s) :
    Tendsto (fun i => C.coord (N i)) atTop (𝓝 (C.coord D)) := by
  obtain ⟨s,hs⟩ := hf
  let T := s ∪ D.support
  have he (J : Divisor W) (hJ : J.support ⊆ T) (j : Fin C.rank) :
      C.coord J j = ∑ F ∈ T, J F * C.coord F.divisor j := by
    conv_lhs => rw [finiteExpansion J T hJ]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [he D (Finset.subset_union_right (s₁ := s)),
    fun i => he (N i) ((hs i).trans Finset.subset_union_left)]
  exact tendsto_finsetSum _ fun F _ => (h F).mul_const _

lemma uniformCoefficientBound (N : ℕ → Divisor W) (D : Divisor W)
    (h : ∀ F, Tendsto (fun i => N i F) atTop (𝓝 (D F))) :
    ∃ R : Divisor W, 0 ≤ R ∧ ∀ t : ℝ, 0 < t → (∀ i, 0 ≤ N i) →
      ∀ᶠ i in atTop, D - N i ≤ t • R := by
  let R := ∑ F ∈ D.support, F.divisor
  have hR : 0 ≤ R := Finset.sum_nonneg fun F _ => by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> norm_num
  refine ⟨R,hR,fun t ht hn => ?_⟩
  have h' : ∀ᶠ i in atTop, ∀ F ∈ D.support, D F - t < N i F :=
    (eventually_all_finset _).mpr fun F _ =>
      (h F).eventually (lt_mem_nhds (sub_lt_self _ ht))
  filter_upwards [h'] with i hi F
  by_cases hF : F ∈ D.support
  · have hr : R F = 1 := by
      unfold R
      rw [Finset.sum_apply',Finset.sum_eq_single F]
      · simp [Prime.divisor]
      · intro Q _ he
        simp [Prime.divisor,he]
      · exact fun he => (he hF).elim
    rw [Finsupp.smul_apply,hr,smul_eq_mul,mul_one,Finsupp.sub_apply]
    linarith [hi F hF]
  · apply le_trans _ ((smul_nonneg ht.le hR) F)
    rw [Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hF]
    exact sub_nonpos.mpr (hn i F)

namespace FreeLimit
variable [IsAlgClosed k] {P : LimitProblem π ζ} {S : MovingSequence P} {Q : MapGraph π}
    (D : FreeLimit S Q)

lemma traceConvergence (C : CartierCoordinates (absoluteMap D.W)) :
    Tendsto (fun i => C.coord ((D.trace i).T - (D.N-D.E))) atTop (𝓝 0) := by
  have hn := normalOfRegular D.regW
  have hn' : NumEq (absoluteMap D.W) (D.L.D - D.L.limit + D.M) (D.N - D.E) :=
    ⟨D.num.1,fun C _ => zeroOnDegree hn C (D.num.2 C)⟩
  have hr := Dilution.realCartierOnRegular hn D.regW
  have he := (C.detects _ _ (hr _) (hr _)).mp hn'
  have hc := coordinateConvergence C D.L.N D.L.limit D.convergence D.L.finite
  apply tendsto_pi_nhds.mpr
  intro j
  have hj := ((S.tends.mul_const (C.coord D.L.H j)).add_const (C.coord D.L.limit j)).sub
    (tendsto_pi_nhds.mp hc j)
  have heq (i : ℕ) : C.coord ((D.trace i).T - (D.N-D.E)) j =
      S.t i * C.coord D.L.H j + C.coord D.L.limit j - C.coord (D.L.N i) j := by
    rw [D.eq i,map_sub,← he]
    simp only [map_add,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    abel
  simp only [heq]
  simpa using hj

end FreeLimit
end BCHM.NV
end
