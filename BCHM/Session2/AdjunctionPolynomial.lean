module
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! Perfect pairing for the polynomial Cartier trace. A polynomial is
recovered from the traces of its products with the complementary monomials. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
variable {k : Type u} [Field k] [PerfectField k] {n p : ℕ} [CharP k p] [Fact p.Prime]

private def indexQuotient (p : ℕ) (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => d i / p)

private def leading (p : ℕ) (d : Fin n →₀ ℕ) : Prop :=
  ∀ i, d i % p = p-1

private def term (p : ℕ) [CharP k p] [Fact p.Prime] (d : Fin n →₀ ℕ) (a : k) :
    MvPolynomial (Fin n) k :=
  if leading p d then monomial (indexQuotient p d) ((frobeniusEquiv k p).symm a) else 0

private def tracePoly (p : ℕ) [CharP k p] [Fact p.Prime] :
    MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k where
  toFun := fun t => t.coeff.sum (term p)
  map_zero' := by simp
  map_add' := by
    intro t s
    change (t.coeff + s.coeff).sum (term p) = t.coeff.sum (term p) + s.coeff.sum (term p)
    apply Finsupp.sum_add_index'
    · intro d; simp [term]
    intro d a b
    by_cases h : leading p d <;> simp [term,h]

private theorem onTerm (p : ℕ) [CharP k p] [Fact p.Prime] (d : Fin n →₀ ℕ) (a : k) :
    tracePoly p (monomial d a) = term p d a :=
  sum_monomial_eq (by simp [term])

private theorem polySemilinear (p : ℕ) [CharP k p] [Fact p.Prime]
    (s t : MvPolynomial (Fin n) k) : tracePoly p (s^p*t) = s * tracePoly p t := by
  have hp := (Fact.out : p.Prime).pos
  induction s using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_pow_char,add_mul,map_add,ha,hb,add_mul]
  | monomial d a =>
    induction t using MvPolynomial.induction_on' with
    | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | monomial e b =>
      have he : leading p (p • d + e) ↔ leading p e := by
        simp only [leading,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.mul_add_mod]
      have hq : indexQuotient p (p • d + e) = d + indexQuotient p e := by
        ext i
        change (p*d i + e i) / p = d i + e i / p
        rw [Nat.mul_add_div hp]
      rw [monomial_pow,monomial_mul_monomial,onTerm,onTerm]
      by_cases h : leading p e
      · have hpow : (frobeniusEquiv k p).symm (a^p) = a :=
          (frobeniusEquiv k p).symm_apply_apply _
        simp only [term,he,h,ite_true,hq,map_mul,hpow,monomial_mul_monomial]
      simp [term,he,h]

private def digit (i : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

private def complement (i : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => p-1-(i j).val)

private theorem delta (i j : Fin n → Fin p) :
    tracePoly p (monomial (digit i) (1:k) * monomial (complement j) 1) =
      if i = j then 1 else 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [monomial_mul_monomial,one_mul,onTerm,term]
  have he : leading p (digit i + complement j) ↔ i = j := by
    constructor
    · intro h
      funext a
      apply Fin.ext
      specialize h a
      change ((i a).val + (p-1-(j a).val)) % p = p-1 at h
      rcases lt_or_ge ((i a).val + (p-1-(j a).val)) p with hl|hl
      · rw [Nat.mod_eq_of_lt hl] at h
        omega
      rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega)] at h
      omega
    rintro rfl a
    change ((i a).val + (p-1-(i a).val)) % p = p-1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [he]
  split
  · subst j
    have hq : indexQuotient p (digit i + complement i) = 0 := by
      ext a
      change ((i a).val + (p-1-(i a).val)) / p = 0
      exact Nat.div_eq_of_lt (by omega)
    rw [hq,map_one]
    rfl
  rfl

private theorem monomialExpansion (d : Fin n →₀ ℕ) (a : k) :
    ∃ (b : MvPolynomial (Fin n) k) (i : Fin n → Fin p), monomial d a = b^p * monomial (digit i) 1 := by
  have hp := (Fact.out : p.Prime).pos
  let i := fun j => (⟨d j % p,Nat.mod_lt _ hp⟩ : Fin p)
  refine ⟨monomial (indexQuotient p d) ((frobeniusEquiv k p).symm a),i,?_⟩
  have hpow : ((frobeniusEquiv k p).symm a)^p = a := (frobeniusEquiv k p).apply_symm_apply _
  rw [monomial_pow,monomial_mul_monomial,hpow,mul_one]
  apply congrArg (fun m : Fin n →₀ ℕ => monomial m a)
  ext j
  change d j = p * (d j / p) + d j % p
  exact (Nat.div_add_mod _ _).symm

theorem polynomialTrace (k : Type u) [Field k] [PerfectField k] (n p : ℕ)
    [CharP k p] [Fact p.Prime] :
    let S := MvPolynomial (Fin n) k
    ∃ (T : S →+ S) (c d : (Fin n → Fin p) → S),
      (∀ s t, T (s^p*t) = s*T t) ∧ ∀ t, t = ∑ i, T (t * d i)^p * c i := by
  refine ⟨tracePoly p,fun i => monomial (digit i) 1,fun i => monomial (complement i) 1,
    polySemilinear p,fun t => ?_⟩
  induction t using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [add_mul,map_add,add_pow_char,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  | monomial e a =>
    obtain ⟨b,i,h⟩ := monomialExpansion (p := p) e a
    rw [h,Finset.sum_eq_single i]
    · rw [mul_assoc,polySemilinear,delta,if_pos rfl,mul_one]
    · intro j _ hne
      rw [mul_assoc,polySemilinear,delta,if_neg hne.symm,mul_zero,
        zero_pow (Fact.out : p.Prime).ne_zero,zero_mul]
    simp

end BCHM.Adjunction.Duality
end
