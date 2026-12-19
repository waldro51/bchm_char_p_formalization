module

public import BCHM.Session1.ResidueTower
public import Mathlib.Algebra.FiveLemma

/-! A single stratification for all powers of the coefficient prime.
In the long exact coefficient sequences only degrees zero through two
at the first level are needed for injectivity in degree two throughout
the tower. -/

@[expose] public noncomputable section
namespace BCHM.Session1.Lattice
universe u v

structure Coefficients (A : ℕ → ℕ → Type u) [∀ n q, AddCommGroup (A n q)] where
  inc : ∀ n q, A 1 q →+ A (n+1) q
  red : ∀ n q, A (n+1) q →+ A n q
  delta : ∀ n q, A n q →+ A 1 (q+1)
  initial : ∀ n, 0 < n → Function.Injective (inc n 0)
  at_inc : ∀ n, 0 < n → ∀ q, Function.Exact (delta n q) (inc n (q+1))
  at_red : ∀ n, 0 < n → ∀ q, Function.Exact (inc n q) (red n q)
  at_delta : ∀ n, 0 < n → ∀ q, Function.Exact (red n q) (delta n q)

namespace Coefficients
variable {A : ℕ → ℕ → Type u} {B : ℕ → ℕ → Type v}
  [∀ n q, AddCommGroup (A n q)] [∀ n q, AddCommGroup (B n q)]
  (a : Coefficients A) (b : Coefficients B)

include a in
theorem controlled (q : ℕ) : ControlledKernels (fun n => A n q) := by
  intro n hn
  exact ⟨a.red n q,a.inc n q,fun z hz => (a.at_red n hn q z).mp hz⟩

structure Comparison where
  hom : ∀ n q, A n q →+ B n q
  inc : ∀ n, 0 < n → ∀ q, (b.inc n q).comp (hom 1 q) = (hom (n+1) q).comp (a.inc n q)
  red : ∀ n, 0 < n → ∀ q, (b.red n q).comp (hom (n+1) q) = (hom n q).comp (a.red n q)
  delta : ∀ n, 0 < n → ∀ q, (b.delta n q).comp (hom n q) = (hom 1 (q+1)).comp (a.delta n q)

variable {a b}

theorem Comparison.through_two (c : Comparison a b)
    (h : ∀ q, q ≤ 2 → Function.Bijective (c.hom 1 q))
    (n : ℕ) (hn : 0 < n) :
    (∀ q, q ≤ 2 → Function.Injective (c.hom n q)) ∧
    (∀ q, q < 2 → Function.Surjective (c.hom n q)) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨fun q hq => (h q hq).1,fun q hq => (h q hq.le).2⟩
  | succ n hn ih =>
    constructor
    · rintro (_|q) hq
      · intro x y he
        have hz : c.hom (n+1) 0 (x-y) = 0 := by rw [map_sub,he,sub_self]
        have hr : a.red n 0 (x-y) = 0 := by
          apply ih.1 0 (by decide)
          rw [map_zero,← AddMonoidHom.comp_apply,← c.red n hn 0,
            AddMonoidHom.comp_apply,hz,map_zero]
        obtain ⟨z,hz'⟩ := (a.at_red n hn 0 _).mp hr
        have hi : z = 0 := by
          apply (h 0 (by decide)).1
          apply b.initial n hn
          rw [map_zero,map_zero,← AddMonoidHom.comp_apply,c.inc n hn 0,
            AddMonoidHom.comp_apply,hz',hz]
        exact sub_eq_zero.mp (hz'.symm.trans (by rw [hi,map_zero]))
      exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
        _ _ _ _ _ _ _ _ _ _ (c.delta n hn q) (c.inc n hn (q+1)) (c.red n hn (q+1))
        (a.at_inc n hn q) (a.at_red n hn _) (b.at_inc n hn q)
        (ih.2 q hq) (h _ hq).1 (ih.1 _ hq)
    intro q hq
    exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      _ _ _ _ _ _ _ _ _ _ (c.inc n hn q) (c.red n hn q) (c.delta n hn q)
      (a.at_delta n hn q) (b.at_red n hn q) (b.at_delta n hn q)
      (h _ hq.le).2 (ih.2 q hq) (h _ hq).1

end Coefficients
end BCHM.Session1.Lattice
end
