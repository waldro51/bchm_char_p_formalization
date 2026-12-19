module

public import BCHM.Session1.ResidueSpecialization
import Mathlib.Data.Fintype.Pi

/-! Degree tests at finitely many geometric points. The choice of a
generization is independent of the power of the coefficient prime. -/

@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Session1.Lattice

theorem bounded_rank {I T S : Type*} [Finite S] {ℓ : ℕ} (hℓ : 1 < ℓ)
    (v : I → T → ℝ) (hz : ∀ i t, ∃ z : ℤ, v i t = z)
    (hsum : ∀ d (a : Fin d → I) (x : Fin d → ℕ), ∃ i : I, ∀ t,
      v i t = ∑ j, (x j : ℝ) * v (a j) t)
    (A : S → ℕ → ℕ → Type*) [∀ s n q, AddCommGroup (A s n q)] [∀ s, Finite (A s 1 2)]
    (a : ∀ s, Coefficients (A s)) (c : ∀ n, I → ∀ s, A s n 2)
    (hc : ∀ n, 0 < n → ∀ i j, c n i = c n j → ∀ t, ∃ z : ℤ,
      v i t = v j t + ((ℓ^n : ℕ) : ℝ) * z) :
    ∃ d, ∀ b : Fin d → I, ¬ LinearIndependent ℝ (fun i => v (b i)) := by
  obtain ⟨r,hr⟩ := power_bound (fun n => ∀ s, A s n 2)
    (controlled_product (fun s n => A s n 2) (fun s => (a s).controlled 2)) hℓ
  refine ⟨2*r+1,fun b hi => (Nat.not_succ_le_self (2*r)) ?_⟩
  refine rank_le_of_residue_bound (fun i => v (b i)) hi (fun i => hz (b i)) hℓ ?_
  intro n hn
  choose D hD using hsum _ b
  obtain ⟨f⟩ := hr n hn
  refine ⟨fun x => f (c n (D x)),fun x y he t => ?_⟩
  rw [← hD,← hD]
  exact hc n hn _ _ (f.injective he) t

end BCHM.Session1.Lattice
end
