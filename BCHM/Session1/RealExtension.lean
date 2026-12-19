module

public import BCHM.Session1.RealDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Descent of additive maps on a semigroup of Cartier divisors.
The generators have integral coordinates. Expanding finitely many real
coefficients in a rational basis reduces each relation to integral ones. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Polar

variable {E : Type*} [AddCommGroup E] {S : E → Prop} {r : ℕ}

private lemma signed_sum {M : Type*} [AddCommGroup M] (D : Fin r → M) (z : Fin r → ℤ) :
    ∑ i, z i • D i = (∑ i, (z i).toNat • D i) - ∑ i, (-z i).toNat • D i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← natCast_zsmul,← natCast_zsmul,← sub_smul,Int.toNat_sub_toNat_neg]

theorem integer_relation (hs : ∀ x y, S x → S y → S (x+y)) {x : E} (hx : S x)
    (f : E → ℝ) (hf : ∀ a b, S a → S b → f (a+b) = f a + f b)
    (D : Fin r → E) (hd : ∀ i, S (D i)) (z : Fin r → ℤ)
    (h : ∑ i, z i • D i = 0) :
    ∑ i, z i • f (D i) = 0 := by
  have aux (a : E) (ha : S a) (i : Fin r) (m : ℕ) :
      S (a + m • D i) ∧ f (a + m • D i) = f a + m • f (D i) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      rw [succ_nsmul,← add_assoc,succ_nsmul,← add_assoc]
      exact ⟨hs _ _ ih.1 (hd i),by rw [hf _ _ ih.1 (hd i),ih.2]⟩
  have g (b : Fin r → ℕ) (t : Finset (Fin r)) :
      S (x + ∑ i ∈ t, b i • D i) ∧
      f (x + ∑ i ∈ t, b i • D i) = f x + ∑ i ∈ t, b i • f (D i) := by
    induction t using Finset.induction_on with
    | empty => simpa
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (b i • D i),
        add_comm (b i • f (D i)),← add_assoc,← add_assoc]
      obtain ⟨h₁,h₂⟩ := aux _ ih.1 i (b i)
      exact ⟨h₁,h₂.trans (by rw [ih.2])⟩
  rw [signed_sum,sub_eq_zero] at h ⊢
  apply add_left_cancel (a := f x)
  have h₁ := (g (fun i => (z i).toNat) Finset.univ).2
  have h₂ := (g (fun i => (-z i).toNat) Finset.univ).2
  rw [h] at h₁
  exact h₁.symm.trans h₂

private lemma rational_coordinates (c w : Fin r → ℝ)
    (h : ∀ l : ℝ →ₗ[ℚ] ℚ, ∑ i, (l (c i) : ℝ) * w i = 0) :
    ∑ i, c i * w i = 0 := by
  let b := Module.Free.chooseBasis ℚ ℝ
  let T := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have he (i : Fin r) : c i = ∑ j ∈ T, (b.coord j (c i) : ℝ) * b j := by
    have ht : b.repr (c i) ∈ Finsupp.supported ℚ ℚ (T : Set _) :=
      (Finsupp.mem_supported _ _).mpr fun j hj =>
        Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
    simpa only [Module.Basis.coord_apply,Rat.smul_def,Module.Basis.linearCombination_repr]
      using (Finsupp.linearCombination_apply_of_mem_supported ℚ (v := b) ht)
  calc
    _ = ∑ i, ∑ j ∈ T, b j * ((b.coord j (c i) : ℝ) * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [he i,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm _ (b j),mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum,h,mul_zero]

variable {k : Type u} [Field k] {X : Variety k}

theorem real_relation {T : Divisor X → Prop} (ht : ∀ a b, T a → T b → T (a+b))
    (hc : ∀ a, T a → Cartier a) {x : Divisor X} (hx : T x)
    (f : Divisor X → ℝ) (hf : ∀ a b, T a → T b → f (a+b) = f a + f b)
    (D : Fin r → Divisor X) (hd : ∀ i, T (D i)) (c : Fin r → ℝ)
    (h : ∑ i, c i • D i = 0) :
    ∑ i, c i * f (D i) = 0 := by
  apply rational_coordinates c
  intro l
  obtain ⟨m,z,hm,hz⟩ := clear_values c l
  have he : ∑ i, z i • D i = 0 := by
    ext P
    have h0 : ∑ i, c i * D i P = 0 := by
      simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
        Finsupp.zero_apply] using congrArg (fun D : Divisor X => D P) h
    have ht := clear_eval hz (fun i => D i P) (fun i => coeff_integer (hc _ (hd i)) P)
    rw [h0,map_zero,mul_zero,Rat.cast_zero] at ht
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.zero_apply] using ht.symm
  have hr := integer_relation ht hx f hf D hd z he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)
  rw [mul_zero,Finset.mul_sum,← hr]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,zsmul_eq_mul]
  exact congrArg (· * f (D i)) (by exact_mod_cast congrArg (fun a : ℚ => (a : ℝ)) (hz i))

section
variable [Module ℝ E]

theorem representation (S : E → Prop) :
    ∃ R : E →ₗ[ℝ] ({x // S x} →₀ ℝ), ∀ x, S x →
      Finsupp.linearCombination ℝ (fun a : {x // S x} => a.val) (R x) = x := by
  let L := Finsupp.linearCombination ℝ (fun a : {x // S x} => a.val)
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.surjective_rangeRestrict)
  obtain ⟨R,hR⟩ := g.exists_extend
  refine ⟨R,fun x hx => ?_⟩
  have h : x ∈ L.range := ⟨Finsupp.single ⟨x,hx⟩ 1,by simp [L]⟩
  let u : L.range := ⟨x,h⟩
  have h₁ : R x = g u := LinearMap.congr_fun hR u
  rw [h₁]
  exact congrArg Subtype.val (LinearMap.congr_fun hg u)

def extendSlot (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) (f : E → ℝ) : E →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun a : {x // S x} => f a.val)).comp R

end

theorem extendSlot_eq {T : Divisor X → Prop} (ht : ∀ a b, T a → T b → T (a+b))
    (hc : ∀ a, T a → Cartier a) (R : Divisor X →ₗ[ℝ] ({x // T x} →₀ ℝ))
    (hR : ∀ x, T x → Finsupp.linearCombination ℝ (fun a : {x // T x} => a.val) (R x) = x)
    (f : Divisor X → ℝ) (hf : ∀ a b, T a → T b → f (a+b) = f a + f b)
    (x : Divisor X) (hx : T x) :
    extendSlot R f x = f x := by
  let p := R x - Finsupp.single ⟨x,hx⟩ 1
  let v := fun a : {x // T x} => a.val
  let w := fun a : {x // T x} => f a.val
  have h : Finsupp.linearCombination ℝ v p = 0 := by
    unfold p v
    rw [map_sub,hR x hx,Finsupp.linearCombination_single,one_smul,sub_self]
  have h' : Finsupp.linearCombination ℝ w p = 0 := by
    let e := (Fintype.equivFin p.support).symm
    have eq {M : Type u} [AddCommGroup M] [Module ℝ M] (a : {x // T x} → M) :
        ∑ i, p (e i).val • a (e i).val = Finsupp.linearCombination ℝ a p := by
      rw [e.sum_comp (fun j => p j.val • a j.val),Finset.sum_coe_sort p.support (fun i => p i • a i)]
      rfl
    have he := real_relation ht hc hx f hf (fun i => v (e i).val) (fun i => (e i).val.property)
      (fun i => p (e i).val) ((eq v).trans h)
    rw [Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_coe_sort,← e.sum_comp]
    exact he
  unfold p w at h'
  rw [map_sub,Finsupp.linearCombination_single,one_smul,sub_eq_zero] at h'
  exact h'

end BCHM.Session1.Polar
end
