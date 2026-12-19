module

public import BCHM.Session1.TopApprox
public import BCHM.Session1.Pencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Monotonicity of the real top intersection on the ample cone. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {D H : Divisor X}

open Session5
variable {I : (Fin n → Divisor X) → ℝ}

lemma volume_mono (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (dx : topologicalKrullDim X.S = n) (hd : IntegralAmple π D) (hh : IntegralAmple π H)
    (he : D ≤ H) : volume n D ≤ volume n H := by
  apply le_of_tendsto_of_tendsto (volume_spec hx hu hπ dx hd).2 (volume_spec hx hu hπ dx hh).2
  filter_upwards with m
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have := Module.Finite.of_fg (sections_finite hx hu hπ H m)
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  intro t ht
  change IsSection H ⊤ m t
  rcases (show IsSection D ⊤ m t from ht) with h | h
  · exact Or.inl h
  exact Or.inr fun P hp => (h P hp).trans (add_le_add_right
    (Int.floor_mono (mul_le_mul_of_nonneg_left (he P) (Nat.cast_nonneg m))) _)

theorem ample_mono (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (dx : topologicalKrullDim X.S = n) (hi : Degree.Normalized π I)
    (hd : Ample π D) (hh : Ample π H) (he : D ≤ H) : I (fun _ => D) ≤ I (fun _ => H) := by
  obtain ⟨S,hS,hD⟩ := approximation hi.linear hd
  obtain ⟨T,hT,hH⟩ := approximation hi.linear hh
  let R := (H-D).support.image (fun P => (H-D) P)
  have hR (x) (hx : x ∈ R) : 0 < x := by
    obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hx
    exact lt_of_le_of_ne (show 0 ≤ (H-D) P from sub_nonneg.mpr he P)
      (Ne.symm (Finsupp.mem_support_iff.mp hp))
  obtain ⟨φ,d,hp,h⟩ := approximate (S ∪ T ∪ R) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (Finset.mem_union.mp h).elim (hS x) (hT x)
    exact hR _ h)
  obtain ⟨hg,ht⟩ := hD φ d hp (fun x hx => h x (by simp [hx]))
  obtain ⟨hg',ht'⟩ := hH φ d hp (fun x hx => h x (by simp [hx]))
  specialize ht 0 realZero
  specialize ht' 0 realZero
  simp only [smul_zero,add_zero] at ht ht'
  apply le_of_tendsto_of_tendsto ht ht'
  filter_upwards with m
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [hi.diagonal _ (hg m).1,hi.diagonal _ (hg' m).1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply volume_mono hx hu hπ dx (hg m).1 (hg' m).1
  rw [← sub_nonneg,← map_sub]
  intro P
  change 0 ≤ (φ m ((H-D) P) : ℝ)
  by_cases hP : P ∈ (H-D).support
  · have hr : (H-D) P ∈ R := Finset.mem_image_of_mem _ hP
    exact Rat.cast_nonneg.mpr (((h _ (Finset.mem_union_right _ hr)).1 m).1.le)
  simp [Finsupp.notMem_support_iff.mp hP]

theorem ample_pos (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (dx : topologicalKrullDim X.S = n) (hi : Degree.Normalized π I)
    (hm : ∀ A, (∀ i, Ample π (A i)) → 0 ≤ I A) (hd : Ample π D) :
    0 < I (fun _ => D) := by
  obtain ⟨S,hS,hD⟩ := approximation hi.linear hd
  obtain ⟨φ,d,hp,h⟩ := approximate S hS
  let B := mapped (φ 0) D
  let A := d 0 • D
  obtain ⟨hb,he⟩ : IntegralAmple π B ∧ Ample π (A-B) := (hD φ d hp h).1 0
  have ha : Ample π A := by
    unfold A
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact pos_ample hd (Nat.cast_pos.mpr (hp 0))
  have aux (s : Finset (Fin n)) : 0 < I (fun i => if i ∈ s then A else B) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,ite_false,hi.diagonal _ hb]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (volume_spec hx hu hπ dx hb).1
    | @insert i s hs ih =>
      let C := fun j => if j ∈ s then A else B
      have hc (j) : Ample π (C j) := by unfold C; split; exact ha; exact hb.2
      have hu (j) : Ample π (Function.update C i (A-B) j) := by
        by_cases e : j = i
        · simpa [e]
        simpa [e] using hc j
      have eq := hi.linear C i (A-B) (C i) 1 (fun j => ampleReal (hc j)) (ampleReal he)
        (ampleReal (hc i))
      rw [Function.update_eq_self,one_mul,one_smul,show A-B+C i = A by simp [C,hs]] at eq
      have h' : (fun j => if j ∈ insert i s then A else B) = Function.update C i A := by
        funext j
        by_cases e : j = i <;> simp [C,e]
      rw [h',eq]
      exact add_pos_of_nonneg_of_pos (hm _ hu) ih
  have hh := aux Finset.univ
  simp only [Finset.mem_univ,ite_true,A,← Nat.cast_smul_eq_nsmul ℝ] at hh
  rw [hi.linear.smul (fun _ => D) (fun _ => ampleReal hd)] at hh
  exact pos_of_mul_pos_right hh (by positivity)

end BCHM.Session1.Top
end
