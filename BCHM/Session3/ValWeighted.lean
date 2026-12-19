module

public import BCHM.Session3.Rational

/-! A rational linear functional can separate one nonzero weighted sum.
The weights are real and need not lie in the rational span of the inputs. -/
@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Graphs

theorem integerFunctionalWeighted {r : ℕ} (c w : Fin r → ℝ) (h : ∑ i, c i * w i ≠ 0) :
    ∃ (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ), (∑ i, (n i : ℝ) * w i) ≠ 0 ∧
      ∀ i, φ (c i) = n i := by
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let U := {p : ι → ℝ | ∑ i, b.constr ℚ p (c i) * w i ≠ 0}
  have ho : IsOpen U := by
    have hc : Continuous (fun p : ι → ℝ => ∑ i, b.constr ℚ p (c i) * w i) := by
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
      simp only [Module.Basis.constr_apply,Finsupp.sum,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    exact isOpen_ne_fun hc continuous_const
  have hid : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_eq ℚ fun _ => rfl
  have hU : U.Nonempty := by
    refine ⟨fun i => b i,?_⟩
    change ∑ i, b.constr ℚ (fun j => b j) (c i) * w i ≠ 0
    rw [hid]
    exact h
  have hd : DenseRange (Pi.map (fun _ : ι => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hd.exists_mem_open ho hU
  let φ := b.constr ℚ q
  have he (x : ℝ) : (φ x : ℝ) = b.constr ℚ (fun i => (q i : ℝ)) x := by
    simp [φ,Module.Basis.constr_apply,Finsupp.sum,← Rat.cast_smul_eq_qsmul ℝ]
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun i => φ (c i))
  have hn : ∀ i, ∃ z : ℤ, (z : ℚ) = (d.val : ℚ) * φ (c i) := by
    intro i
    obtain ⟨z,hz⟩ := hd i
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose n hn using hn
  refine ⟨(d.val : ℚ) • φ,n,?_,fun i => (hn i).symm⟩
  have hne : (d.val : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
  have eq (i) : (n i : ℝ) = (d.val : ℝ) * b.constr ℚ (fun j => (q j : ℝ)) (c i) := by
    rw [← he]
    exact_mod_cast hn i
  simp only [eq,mul_assoc,← Finset.mul_sum]
  exact mul_ne_zero hne hq

end BCHM.Graphs
end
