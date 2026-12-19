module

public import BCHM.Session5.ProjectionSpan
public import BCHM.Session5.IntersectionVariation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiating a bound for the number of sections in the direction
of a pencil. No factoriality assumption on the model is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Filter Module Submodule
open scoped Classical Topology
universe u
namespace BCHM.NR.Projection
open Bounded Bounded.GrowthBound NV.Increment Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T : Variety k} {n : ℕ} {D J : Divisor T}

private theorem normalize (n M l e a b : ℕ) (hM : 0 < M) (hl : 0 < l)
    (h : a + l * (e * Fintype.card (Sym (Fin (n+1)) (l*(M-1)))) ≤ b) :
    (M : ℝ)^(n+1) * (((n+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(n+1)) +
      ((n+1 : ℕ) : ℝ)*e*((M : ℝ)-1)^n ≤ ((n+1).factorial : ℝ)*b / (l : ℝ)^(n+1) := by
  have ha : (a : ℝ) + l * (e * (Fintype.card (Sym (Fin (n+1)) (l*(M-1))) : ℝ)) ≤ b := by
    exact_mod_cast h
  have hs := size n (l*(M-1))
  rw [Nat.cast_mul,Nat.cast_sub hM,Nat.cast_one,mul_pow] at hs
  have hd := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg ((n+1).factorial))
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have h₁ : (0 : ℝ) < l := by exact_mod_cast hl
  have he : (M : ℝ)^(n+1) * (((n+1).factorial : ℝ)*a / ((l*M : ℕ) : ℝ)^(n+1)) =
      ((n+1).factorial : ℝ)*a / (l : ℝ)^(n+1) := by
    rw [Nat.cast_mul,mul_pow]
    field_simp
  rw [he,div_add' _ _ _ (pow_pos h₁ (n+1)).ne',div_le_div_iff_of_pos_right (pow_pos h₁ _)]
  rw [Nat.factorial_succ,Nat.cast_mul] at hd ⊢
  rw [pow_succ]
  linarith only [hd,mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ)*e*l by positivity)]

/-- The normalized limit in the two classes involved in the estimate. -/
def Normalized (I : IntersectionForm T (n+1)) (D : Divisor T) :=
  Tendsto (fun m : ℕ => ((n+1).factorial : ℝ) * hZero (m • D) / (m : ℝ)^(n+1))
    atTop (𝓝 (I.value (fun _ => D)))

theorem growth (I : IntersectionForm T (n+1)) (hd : RCartier D) (hj : RCartier J)
    (h₀ : Normalized I D) (h₁ : ∀ᶠ M : ℕ in atTop, Normalized I (M • D + J))
    (e : ℕ) (h : ∀ M l : ℕ, 0 < M → e ≤ l →
      hZero ((l*M) • D) + l * (e * Fintype.card (Sym (Fin (n+1)) (l*(M-1)))) ≤
        hZero (l • (M • D + J))) : (e : ℝ) ≤ q I J D := by
  obtain ⟨g,hg,hg₀,hg'⟩ := expandTop I hj hd
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim' : Tendsto (fun m : ℕ => ((n+1 : ℕ) : ℝ)*e*(1-(m : ℝ)⁻¹)^n)
      atTop (𝓝 (((n+1 : ℕ) : ℝ)*e)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).pow n
      |>.const_mul (((n+1 : ℕ) : ℝ)*e)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mp
  rw [← hg₀]
  apply le_of_tendsto_of_tendsto hlim' ((hg.tendsto _).comp hlim)
  filter_upwards [eventually_gt_atTop 0,h₁] with M hM hM'
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hlim'' : Tendsto (fun l : ℕ => l*M) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_right l hM) tendsto_id
  have hh : (M : ℝ)^(n+1) * I.value (fun _ => D) +
      ((n+1 : ℕ) : ℝ)*e*((M : ℝ)-1)^n ≤ I.value (fun _ => M • D + J) := by
    apply le_of_tendsto_of_tendsto
      (((tendsto_const_nhds (x := (M : ℝ)^(n+1))).mul (h₀.comp hlim'')).add
        (tendsto_const_nhds (x := ((n+1 : ℕ) : ℝ)*e*((M : ℝ)-1)^n))) hM'
    filter_upwards [eventually_ge_atTop e,eventually_gt_atTop 0] with l hl hl'
    exact normalize n M l e _ _ hM hl' (h M l hM hl)
  have he : M • D + J = (M : ℝ) • (D + (M : ℝ)⁻¹ • J) := by
    rw [smul_add,smul_inv_smul₀ hm.ne',Nat.cast_smul_eq_nsmul]
  rw [he,scaleTop I (realAdd hd (realSmul hj _)),hg',mul_add,add_le_add_iff_left,
    pow_succ,mul_assoc ((M : ℝ)^n) (M : ℝ),mul_inv_cancel_left₀ hm.ne'] at hh
  change _ ≤ g (M : ℝ)⁻¹
  apply (mul_le_mul_iff_right₀ (pow_pos hm n)).mp
  rw [mul_comm ((M : ℝ)^n) (_ * _),mul_assoc (_ * (e : ℝ)),← mul_pow,sub_mul,
    one_mul,inv_mul_cancel₀ hm.ne']
  exact hh

theorem mixedEquation (ht : IsNormal T.S)
    (hf : ∀ A : Divisor T, Module.Finite k (span k (complete A 1)))
    (I : IntersectionForm T (n+1)) (hd : RCartier D) (hj : RCartier J)
    (h₀ : Normalized I D) (h₁ : ∀ᶠ M : ℕ in atTop, Normalized I (M • D + J))
    {K : Type u} [Field K] [Algebra k K] [Algebra K T.F] [IsScalarTower k K T.F]
    (r : K) (hr : Transcendental k r) (h1 : (1 : T.F) ∈ complete J 1)
    (hr' : algebraMap K T.F r ∈ complete J 1) {s : T.F} (hs : s ≠ 0)
    (h : s ∈ complete D 1) (x : Fin (n+1) → T.F)
    (hx : ∀ j, s*x j ∈ span K (complete D 1))
    (g : Poly (n+1) K) (hg : g ≠ 0)
    (hker : RingHom.ker (MvPolynomial.aeval x).toRingHom = Ideal.span {g}) :
    (g.totalDegree : ℝ) ≤ q I J D := by
  refine growth I hd hj h₀ h₁ _ fun M l hM hl => ?_
  have hl' : l * (M-1) + g.totalDegree ≤ l*M :=
    (Nat.add_le_add_left hl _).trans_eq (by rw [← Nat.mul_succ,show (M-1).succ = M by omega])
  have hs' := spanLower hf hs h x hx g hg hker _ _ hl'
  have hh := pencilGrowth ht K r hr ((l*M) • D) J h1 hr' hf l
  rw [smul_add,← mul_smul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left l hs') _).trans hh

end BCHM.NR.Projection
end
