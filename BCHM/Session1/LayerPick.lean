module

public import BCHM.Session1.LayerVolume
public import BCHM.Session1.LayerExchange
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Tactic.Positivity

/-! Choosing a fixed multidegree for the ideal of a curve at its generic
point. The subsystem of sections vanishing there still clears denominators
in the ambient function field. -/
@[expose] public noncomputable section
open Module Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
variable {k R F K : Type u} [Field k] [CommRing R] [Field F] [Field K]
  [Algebra k R] [Algebra k F] [Algebra k K] {r : ℕ}
  {A B : Submodule k R} {p : R →ₐ[k] K}

lemma clears_shift {U V : Submodule k F} (hc : Degree.Clears U)
    {t : F} (ht : t ≠ 0) (he : ∀ x ∈ U, t*x ∈ V) : Degree.Clears V := by
  have h (m : ℕ) (x : F) (hx : x ∈ U^m) : t^m*x ∈ V^m := by
    induction m generalizing x with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ] at hx
      rw [pow_succ,pow_succ]
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [mul_mul_mul_comm]
        exact Submodule.mul_mem_mul (ih _ ha) (he _ hb)
      intro a b ha hb
      rw [mul_add]
      exact add_mem ha hb
  intro n y
  obtain ⟨m,z,hz,hy⟩ := hc y
  refine ⟨m,t^m*z,mul_ne_zero (pow_ne_zero _ ht) hz,fun i => ?_⟩
  rw [mul_assoc]
  exact h _ _ (hy i)

lemma grid_one {A : Fin r → Submodule k R} (h : ∀ i, 1 ∈ A i) (x : Fin r → ℕ) :
    1 ∈ grid A x := by
  unfold grid
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Submodule.one_le.mp le_rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Submodule.mul_mem_mul ((A i).pow_mem_pow (h i) (x i)) ih

lemma grid_mono {A : Fin r → Submodule k R} (h : ∀ i, 1 ∈ A i)
    {x y : Fin r → ℕ} (hxy : ∀ i, x i ≤ y i) : grid A x ≤ grid A y := by
  have he : y = x+(y-x) := funext fun i => (Nat.add_sub_of_le (hxy i)).symm
  rw [he,grid_add]
  intro z hz
  simpa using Submodule.mul_mem_mul hz (grid_one h (y-x))

variable [IsLocalRing R] [IsNoetherianRing R]

lemma max_span (hc : Clears p A) (hr : ∀ x ∈ maximalIdeal R, p x = 0) :
    ∃ j : ℕ, maximalIdeal R ≤ Ideal.span (↑(vanish p (A^j)) : Set R) := by
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (maximalIdeal R))
  obtain ⟨j,t,_,ht,ht'⟩ := hc g
  obtain ⟨w,hw⟩ := (notMem_maximalIdeal.mp (fun h => ht (hr t h))).exists_left_inv
  refine ⟨j,?_⟩
  rw [← hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : g i ∈ maximalIdeal R := by rw [← hg]; exact Submodule.subset_span (Set.mem_range_self _)
  have hi' : t*g i ∈ vanish p (A^j) :=
    ⟨ht' i,show p (t*g i) = 0 by rw [map_mul,hr _ hi,mul_zero]⟩
  change g i ∈ Ideal.span (↑(vanish p (A^j)) : Set R)
  simpa only [← mul_assoc,hw,one_mul] using
    Ideal.mul_mem_left (Ideal.span (↑(vanish p (A^j)) : Set R)) w (Ideal.subset_span hi')

private lemma span_vanish (p : R →ₐ[k] K) (A : Submodule k R) :
    Ideal.span (↑(vanish p A) : Set R) ≤ maximalIdeal R := by
  refine Ideal.span_le.mpr fun z hz => ?_
  by_contra h
  exact ((notMem_maximalIdeal.mp h).map p).ne_zero hz.2

lemma max_ne_bot (hd : ringKrullDim R ≠ 0) : maximalIdeal R ≠ ⊥ := by
  intro h
  refine hd (ringKrullDim_eq_zero_of_isField ⟨⟨0,1,zero_ne_one⟩,mul_comm,fun {x} hx => ?_⟩)
  apply IsUnit.exists_right_inv
  rw [← notMem_maximalIdeal,h]
  exact hx

theorem pick (f : R →ₐ[k] F) (hf : Function.Injective f) (hd : ringKrullDim R ≠ 0)
    (p : R →ₐ[k] K) (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (A : Fin r → Submodule k R) (ha : ∀ i, (A i).FG) (h₁ : ∀ i, 1 ∈ A i)
    (hc : Clears p (grid A (fun _ => 1)))
    (hF : Degree.Clears ((grid A (fun _ => 1)).map f.toLinearMap)) :
    ∃ c : Fin r → ℕ, (∀ i, 0 < c i) ∧
      Ideal.span (↑(vanish p (grid A c)) : Set R) = maximalIdeal R ∧
      Degree.Clears ((vanish p (grid A c)).map f.toLinearMap) ∧
      ∀ d : Fin r → ℕ, vanish p (grid A d) * grid A c ≤ grid A d * vanish p (grid A c) := by
  obtain ⟨M,hM⟩ := exchange f hf p A ha
  obtain ⟨j,hj⟩ := max_span hc hr
  let B := grid A (fun _ => 1)
  have hn : vanish p (B^j) ≠ ⊥ := by
    intro h
    apply max_ne_bot hd
    exact le_bot_iff.mp (hj.trans (Submodule.span_eq_bot.mpr (fun x hx =>
      (Submodule.mem_bot k).mp (h ▸ (show x ∈ vanish p (B^j) from hx)))).le)
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let c := fun _ : Fin r => M+j+1
  have hle {m : ℕ} (hm : m ≤ M+j+1) : B^m ≤ grid A c := by
    unfold B
    rw [← grid_scale]
    exact grid_mono h₁ (fun _ => by simpa [c] using hm)
  refine ⟨c,fun i => Nat.succ_pos _,le_antisymm (span_vanish p _) (hj.trans ?_),?_,
    hM c (fun _ => by unfold c; omega)⟩
  · exact Submodule.span_mono (show (↑(vanish p (B^j)) : Set R) ⊆ _ from fun x hx =>
      ⟨hle (m := j) (by omega) hx.1,hx.2⟩)
  refine clears_shift hF (show f z ≠ 0 by exact fun h => hz' (hf (h.trans (map_zero f).symm))) ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨z*y,⟨hle (m := j+1) (by omega) ?_,?_⟩,map_mul f z y⟩
  · rw [pow_succ]
    exact Submodule.mul_mem_mul hz.1 hy
  · change p (z*y) = 0
    rw [map_mul,show p z = 0 from hz.2,zero_mul]

end BCHM.Session1.Loss
end
