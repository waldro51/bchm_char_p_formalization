module

public import BCHM.Session2.Sections
import BCHM.Divisors
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local trace splittings. In parameter coordinates the monomial with
every exponent q-1 has trace one. Its divisor contains every component
of a reduced normal crossing divisor through the given point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem samePrime {P E : Prime X} (h : P.val ⤳ E.val) : P = E := by
  by_contra hn
  have hle := Scheme.le_iff_specializes.mpr h
  have hlt := lt_of_le_not_ge hle (fun hge => hn (Subtype.ext
    (h.antisymm (Scheme.le_iff_specializes.mp hge)).eq))
  have := Order.coheight_add_one_le hlt
  rw [P.property,E.property] at this
  norm_num at this

theorem monomialTrace (K : Frame X n) (q : ℕ) (hq : 0 < q)
    (g : Fin n → X.F) (a : X.F) (ha : K.ω = a • wedge X g) :
    Trace K q ((a * ∏ i, g i) ^ (q-1)) 1 := by
  let j : Fin q := ⟨q-1,by omega⟩
  let J : Fin n → Fin q := fun _ => j
  refine ⟨g,a,fun i => if i = J then a else 0,j,Nat.sub_add_cancel hq,ha,?_,by simp [J]⟩
  rw [Finset.sum_eq_single J]
  · simp only [ite_true,J,j,mul_pow,← Finset.prod_pow,← mul_assoc]
    rw [← pow_succ',Nat.sub_add_cancel hq]
  · intro i _ hi
    simp only [ite_eq_right hi,zero_pow hq.ne',zero_mul]
  · simp

theorem parameterTrace [PerfectField k] (hx : IsNormal X.S) (K : Frame X n)
    (x : X.S) {d : ℕ} (t : Fin d → X.S.presheaf.stalk x)
    (hd : ringKrullDim (X.S.presheaf.stalk x) = d)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _)
    (Θ : Divisor X) (hΘ : ∀ P : Prime X, P.val ⤳ x → Θ P ≤ 1)
    (he : ∀ P : Prime X, P.val ⤳ x → 0 < Θ P →
      ∃ i, ord P (algebraMap (X.S.presheaf.stalk x) X.S.functionField (t i)) = 1)
    (q : ℕ) (hq : 0 < q) :
    ∃ w, Local ((1 - (q : ℝ)) • (K.K+Θ)) x w ∧ Trace K q w 1 := by
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,j,hj,hs⟩ := X.parameters x K.dim t hd ht
  let g (i : Fin n) := algebraMap R X.S.functionField (s i)
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n K.dim) K.nz (wedge X g)
  have hf0 : f ≠ 0 := by
    intro hf'
    have hw : wedge X g ≠ 0 := generator_nonzero s hs (X.topLine n K.dim)
    exact hw (by rw [← hf,hf',zero_smul])
  obtain ⟨V,hv,heq⟩ := canonicalParameterEquation hx x s hs K.ω K.nz K.coeff hf0 hf.symm
  have ha : K.ω = f⁻¹ • wedge X g := by rw [← hf,inv_smul_smul₀ hf0]
  refine ⟨_,?_,monomialTrace K q hq g _ ha⟩
  by_cases h0 : (∏ i, g i) = 0
  · by_cases hq1 : q = 1
    · subst q
      exact .inr fun P _ => by simp [ord]
    exact .inl (by rw [h0,mul_zero,zero_pow (by omega : q-1 ≠ 0)])
  refine .inr fun P hp => ?_
  have hpos (i) : 0 ≤ (ord P (g i) : ℝ) :=
    (Modification.identity X).pull_germ_nonneg P hp (s i)
  have hsum : Θ P ≤ ∑ i, (ord P (g i) : ℝ) := by
    have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ (ord P (g i) : ℝ) := hpos i
    rcases le_or_gt (Θ P) 0 with h | h
    · exact h.trans (Finset.sum_nonneg hn)
    obtain ⟨i,hi⟩ := he P hp h
    refine (hΘ P hp).trans (le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ (j i))))
    change 1 ≤ (ord P (algebraMap R X.S.functionField (s (j i))) : ℝ)
    rw [hj]
    exact_mod_cast hi.ge
  have hval := heq.2 P (hp.mem_open V.isOpen hv)
  rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hval]
  unfold ord at hsum ⊢
  rw [Scheme.ord_pow,Scheme.ord_mul (inv_ne_zero hf0) h0,
    Scheme.ord_prod _ _ _ (Finset.prod_ne_zero_iff.mp h0),Int.cast_mul,Int.cast_natCast,
    Int.cast_add,Int.cast_sum,Nat.cast_sub hq,Nat.cast_one]
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  linarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hqr)]

end BCHM.Comparison
end
