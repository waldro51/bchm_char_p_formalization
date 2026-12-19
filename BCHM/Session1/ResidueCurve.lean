module

public import BCHM.Session1.ResidueTest
public import BCHM.Session1.KleimanDegree
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring

/-! A uniform bound from simultaneous Picard residue tests on curves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Session1.Lattice
open Kleiman
variable {k : Type u} [Field k] {X U : Variety k} (π : X.S ⟶ U.S)
  {ℓ : ℕ} {S : Type*} [Finite S]

theorem rank_of_picard_tests [IsAlgClosed k] (hx : IsNormal X.S) (hℓ : 1 < ℓ)
    (A : S → ℕ → ℕ → Type*) [∀ s n q, AddCommGroup (A s n q)] [∀ s, Finite (A s 1 2)]
    (a : ∀ s, Coefficients (A s)) (c : ∀ n, ofScheme X.S → ∀ s, A s n 2)
    (hc : ∀ n, 0 < n → ∀ L M, c n L = c n M → ∀ C : Curve X, C.Vertical π →
      ∃ N : ofScheme C.T.S, schemePullbackClass C.f L =
        schemePullbackClass C.f M + ℓ^n • N) :
    ∃ d, ∀ b : Fin d → {D : Divisor X // Cartier D}, ¬ LinearIndependent ℝ
      (fun i (C : {C : Curve X // C.Vertical π}) => degree C.val (b i).val) := by
  let T := {C : Curve X // C.Vertical π}
  let e (C : T) : ofScheme X.S →+ ℤ :=
    (deg C.val).comp (schemePullbackClassHom C.val.f)
  let v (L : ofScheme X.S) (C : T) : ℝ := e C L
  have hz (L : ofScheme X.S) (C : T) : ∃ z : ℤ, v L C = z := ⟨_,rfl⟩
  have hs (d : ℕ) (b : Fin d → ofScheme X.S) (x : Fin d → ℕ) :
      ∃ L, ∀ C, v L C = ∑ j, (x j : ℝ) * v (b j) C := by
    refine ⟨∑ i, x i • b i,fun C => ?_⟩
    simp only [v,map_sum,map_nsmul,nsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  have ht (n : ℕ) (hn : 0 < n) (L M : ofScheme X.S) (he : c n L = c n M) (C : T) :
      ∃ z : ℤ, v L C = v M C + ((ℓ^n : ℕ) : ℝ) * z := by
    obtain ⟨N,hN⟩ := hc n hn L M he C.val C.property
    refine ⟨deg C.val N,?_⟩
    change ((deg C.val (schemePullbackClass C.val.f L) : ℤ) : ℝ) = _
    rw [hN,map_add,map_nsmul,nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rfl
  obtain ⟨d,hd⟩ := bounded_rank hℓ v hz hs A a c ht
  refine ⟨d,fun b hi => hd (fun i => pic hx ⟨(b i).val,(b i).property⟩) ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro z h
  apply Fintype.linearIndependent_iff.mp hi z
  ext C
  obtain ⟨r,_,hr⟩ := test_degree C.val hx
  have he (i : Fin d) :
      degree C.val (b i).val = r * v (pic hx ⟨(b i).val,(b i).property⟩) C :=
    hr ⟨(b i).val,(b i).property⟩
  have hh := congrFun h C
  simp only [Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,
    mul_left_comm (z _) r,← Finset.mul_sum,hh,mul_zero]

end BCHM.Session1.Lattice
end
