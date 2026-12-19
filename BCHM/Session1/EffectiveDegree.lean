module

public import BCHM.Session1.CurveBounds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! A curve with negative degree against an effective real Cartier divisor
is contained in its support. Preserve all exact rational linear relations
when approximating the finitely many coefficients and the curve degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1

theorem sign_functional (S : Set ℝ) (hs : S.Finite) :
    ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, 0 < x → 0 < l x := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  let l : ℕ → ℝ →ₗ[ℚ] ℚ := fun n => b.constr ℚ (fun i => u i n)
  have he (x : ℝ) : Tendsto (fun n => (l n x : ℝ)) atTop (𝓝 x) := by
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      simpa only [l, Module.Basis.constr_basis] using hu i
    | zero => simp
    | add x y _ _ h g => simpa only [map_add, Rat.cast_add] using h.add g
    | smul a x _ h =>
      simp only [map_smul, smul_eq_mul, Rat.cast_mul]
      simpa only [Rat.smul_def] using
        h.const_mul (a : ℝ)
  have ht (x : ℝ) : ∀ᶠ n in atTop, 0 < x → 0 < l n x := by
    by_cases hx : 0 < x
    · filter_upwards [(he x).eventually (lt_mem_nhds hx)] with n hn _
      exact_mod_cast hn
    exact Eventually.of_forall fun _ h => (hx h).elim
  obtain ⟨n,hn⟩ := (hs.eventually_all.mpr fun x _ => ht x).exists
  exact ⟨l n, hn⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

theorem effective_degree (hx : IsNormal X.S) (C : Curve X) {D : Divisor X}
    (hd : RCartier D) (he : 0 ≤ D)
    (hC : C.f (genericPoint C.T.S) ∉ support D) : 0 ≤ degree C D := by
  obtain ⟨n,c,A,hA,e⟩ := hd
  choose B hB using fun i => restrictCartier_exists hx C.f (hA i)
  have heq : Restricts C.f D (∑ i, c i • B i) := ⟨n, c, A, B, hB, e, rfl⟩
  rw [degree_value hx C heq, map_sum]
  by_contra! hneg
  obtain ⟨l,hl⟩ := sign_functional _
    ((D.support.finite_toSet.image D).insert (-(∑ i, total C.T (c i • B i))))
  have hlneg := hl _ (Set.mem_insert _ _) (neg_pos.mpr hneg)
  rw [map_neg, neg_pos] at hlneg
  obtain ⟨m,z,hm,hz⟩ := clear_values c l
  let E := ∑ i, z i • A i
  let G := ∑ i, z i • B i
  have hr : RestrictsCartier C.f E G :=
    restrict_sum Finset.univ (fun i => z i • A i) (fun i => z i • B i)
      (fun i => restrict_int (hB i) (z i))
  have hE (P : Prime X) : E P = ((m : ℚ) * l (D P) : ℚ) := by
    have he' := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hA i) P)
    simpa only [E, e, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using he'.symm
  have hE0 (P : Prime X) (h : D P = 0) : E P = 0 := by simp [hE, h]
  have hEpos (P : Prime X) : 0 ≤ E P := by
    by_cases hp : D P = 0
    · exact (hE0 P hp).ge
    have hp' := hl _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem D
      (show P ∈ (↑D.support : Set (Prime X)) from Finsupp.mem_support_iff.mpr hp)))
        (lt_of_le_of_ne (he P) (Ne.symm hp))
    rw [hE]
    exact_mod_cast mul_nonneg (Nat.cast_nonneg m : (0 : ℚ) ≤ m) hp'.le
  have hs : IsSection E ⊤ 1 1 := by
    rw [unroundedSectionTest _ _ _ _ one_ne_zero]
    intro P _
    simpa [ord] using hEpos P
  have hg : GeneratesAt E 1 1 (C.f (genericPoint C.T.S)) := by
    have hZ : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    refine ⟨one_ne_zero, ⟨_,hZ.isOpen_compl⟩, hC, fun P hp => ?_⟩
    have h : D P = 0 := by
      by_contra h
      exact (show P.val ∉ support D from hp) (Set.mem_iUnion₂.mpr
        ⟨P, Finsupp.mem_support_iff.mpr h, subset_closure (Set.mem_singleton P.val)⟩)
    simp [ord, hE0 P h]
  have hdeg := degree_of_section hx C hr (fun _ => trivial) hs hg
  have ht := clear_eval hz (fun i => total C.T (B i))
    (fun i => total_integer (hB i).2.1)
  simp only [map_smul, smul_eq_mul, map_sum] at hlneg
  simp only [G, map_sum, map_zsmul, ← ht] at hdeg
  exact (not_lt_of_ge hdeg) (by
    exact_mod_cast mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm) :
      (0 : ℚ) < m) hlneg)
end BCHM.Session1
end
