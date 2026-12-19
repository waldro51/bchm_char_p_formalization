module

public import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Abel

/-! The obstruction kernels can be computed on a free module of coefficient
vectors. One need not construct the cohomology quotient itself. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.Comparison

variable {k : Type u} [Field k] {X : Variety k} {r s : ℕ} {U : BigOpen X r}
  {D G : Divisor X} {z t : Fin r → Fin r → X.F}

theorem cobMono (h : D ≤ G) (hz : Coboundary U D z) : Coboundary U G z := by
  obtain ⟨b, hb, he⟩ := hz
  exact ⟨b, fun i x hx => localMono h (hb i x hx), he⟩

theorem cobSub (hx : IsNormal X.S) (hz : Coboundary U D z) (ht : Coboundary U D t) :
    Coboundary U D (fun i j => z i j - t i j) := by
  obtain ⟨b, hb, he⟩ := hz
  obtain ⟨a, ha, hg⟩ := ht
  exact ⟨fun i => b i - a i, fun i x h => localSub hx (hb i x h) (ha i x h),
    fun i j => by dsimp; rw [he, hg]; abel⟩

theorem cobAdd (hx : IsNormal X.S) (hz : Coboundary U D z) (ht : Coboundary U D t) :
    Coboundary U D (fun i j => z i j + t i j) := by
  have h0 : Coboundary U D (fun _ _ => 0) :=
    ⟨fun _ => 0, fun _ _ _ => .inl rfl, by simp⟩
  simpa using cobSub hx hz (cobSub hx h0 ht)

theorem cobMul (a : Γ(X.S, ⊤)) (hz : Coboundary U D z) :
    Coboundary U D (fun i j => X.S.germToFunctionField ⊤ a * z i j) := by
  have h (x : X.S) : Local (0 : Divisor X) x (X.S.germToFunctionField ⊤ a) := by
    by_cases ha : a = 0
    · exact .inl (by simp [ha])
    refine .inr fun P _ => ?_
    have hp := Scheme.ord_algebraMap_section_nonneg (X := X.S)
      (U := ⊤) ⟨P.val, trivial⟩ ha
    have eq : (algebraMap Γ(X.S, ⊤) X.S.functionField) a = X.S.germToFunctionField ⊤ a := rfl
    rw [eq] at hp
    simpa [ord] using hp
  obtain ⟨b, hb, he⟩ := hz
  refine ⟨fun i => X.S.germToFunctionField ⊤ a * b i, fun i x hi => ?_, fun i j => ?_⟩
  · simpa using localMul (h x) (hb i x hi)
  · dsimp; rw [he, mul_sub]

def cobKernel (hx : IsNormal X.S) (U : BigOpen X r) (D : Divisor X)
    (w : Fin s → Fin r → Fin r → X.F) :
    Submodule Γ(X.S, ⊤) (Fin s → Γ(X.S, ⊤)) where
  carrier := {c | Coboundary U D (fun i j => ∑ l, X.S.germToFunctionField ⊤ (c l) * w l i j)}
  zero_mem' := by
    exact ⟨fun _ => 0, fun _ _ _ => .inl rfl, by simp⟩
  add_mem' := by
    intro a b ha hb
    change Coboundary _ _ _ at ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    exact cobAdd hx ha hb
  smul_mem' := by
    intro a b hb
    change Coboundary _ _ _ at hb
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    exact cobMul a hb

theorem stableOnGenerators (hx : IsNormal X.S) (ha : IsAffine X.S) (U : BigOpen X r)
    (D : Divisor X) (E : Prime X) (w : Fin s → Fin r → Fin r → X.F)
    (hw : ∀ z, Cocycle U D z → ∃ c : Fin s → X.F, (∀ i x, Reg x (c i)) ∧
      Coboundary U D (fun i j => z i j - ∑ l, c l * w l i j)) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ z, Cocycle U D z →
      Coboundary U (D + (j+1) • E.divisor) z → Coboundary U (D + j • E.divisor) z := by
  have : IsNoetherianRing Γ(X.S, ⊤) :=
    IsLocallyNoetherian.component_noetherian (X := X.S) ⟨⊤, isAffineOpen_top _⟩
  let K : ℕ →o Submodule Γ(X.S, ⊤) (Fin s → Γ(X.S, ⊤)) :=
    ⟨fun j => cobKernel hx U (D + j • E.divisor) w, fun _ _ h _ hc =>
      cobMono (add_le_add le_rfl (smul_le_smul_of_nonneg_right h (primeEffective E))) hc⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
  refine ⟨N, fun j hj z hz h => ?_⟩
  obtain ⟨c, hc, ht⟩ := hw z hz
  have hc' (l : Fin s) : ∃ a : Γ(X.S, ⊤), X.S.germToFunctionField ⊤ a = c l :=
    exists_germToFunctionField_eq_of_forall_mem_range X.S ⊤ (c l) (fun x => hc l x.val)
  choose a he using hc'
  have hb : a ∈ K (j+1) := by
    have ht' := cobMono (le_add_of_nonneg_right
      (show 0 ≤ (j+1) • E.divisor from smul_nonneg (Nat.zero_le _) (primeEffective E))) ht
    change Coboundary _ _ (fun i k => ∑ l, X.S.germToFunctionField ⊤ (a l) * w l i k)
    simp only [he]
    simpa using cobSub hx h ht'
  rw [← hN _ (by omega), hN j hj] at hb
  change Coboundary U (D + j • E.divisor)
    (fun i k => ∑ l, X.S.germToFunctionField ⊤ (a l) * w l i k) at hb
  simp only [he] at hb
  exact (by simpa using cobAdd hx (cobMono (le_add_of_nonneg_right
    (smul_nonneg (Nat.zero_le j) (primeEffective E))) ht) hb)

end BCHM.Comparison
end
end
