module

public import BCHM.Session2.TraceOperator
public import BCHM.Session2.DilutionTrace
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sharp input for the trace at a single prime. In the parameter
calculation of Session 2 one only needs to extend a uniformizer to a
differential basis at that prime. No simultaneous approximation or
choice of a birational modification is involved. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1.Transport
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {p n : ℕ}
    [CharP k p] [Fact p.Prime]
attribute [local instance] Variety.scalars

private theorem top_monomial (K : Frame X n) (g : Fin n → X.F)
    (a : X.F) (ha : K.ω = a • wedge X g) :
    operator K p 1 ((a * ∏ i, g i) ^ (p-1)) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  apply (trace_iff K p 1 _ _).mp
  rw [pow_one]
  let j : Fin p := ⟨p-1,by omega⟩
  let J : Fin n → Fin p := fun _ => j
  refine ⟨g,a,fun i => if i = J then a else 0,j,Nat.sub_add_cancel hp,ha,?_,by simp [J]⟩
  rw [Finset.sum_eq_single J]
  · simp only [ite_true,J,j,mul_pow,← Finset.prod_pow,← mul_assoc]
    rw [← pow_succ',Nat.sub_add_cancel hp]
  · intro i _ hi
    simp only [ite_eq_right hi,zero_pow hp.ne',zero_mul]
  · simp

theorem sharpFrame (hx : IsNormal X.S) (K : Frame X n) (E : Prime X) :
    ∃ f : X.F, operator K p 1 f = 1 ∧ f ≠ 0 ∧
      ((p : ℝ)-1) * (1 + K.K E) ≤ (ord E f : ℝ) := by
  let R := X.S.presheaf.stalk E.val
  have : IsDiscreteValuationRing R := primeStalkDVR hx E
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu' : Ideal.span (Set.range fun _ : Fin 1 => u) = IsLocalRing.maximalIdeal R := by
    rw [Set.range_const,(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hu]
  have hd : ringKrullDim R = ((1 : ℕ) : WithBot ℕ∞) := by
    simpa using IsDiscreteValuationRing.ringKrullDim_eq_one R
  obtain ⟨s,j,hj,hs⟩ := X.parameters E.val K.dim _ hd hu'
  let := X.stalkScalars E.val
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top E.val) _).symm
  let g := fun i => algebraMap R X.S.functionField (s i)
  have ht : wedge X g ≠ 0 := generator_nonzero (K := X.F) s hs (X.topLine n K.dim)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n K.dim) K.nz (wedge X g)
  have hb0 : b ≠ 0 := fun hz => ht (by rw [← hb,hz,zero_smul])
  obtain ⟨m,hm,hmin⟩ := K.coeff E
  have h' := parameter_frame_order hx E.val s hs K.ω K.nz hb0 hb.symm E (specializes_refl _)
  have heq : K.K E = (ord E b⁻¹ : ℝ) := by
    rw [hm,ord,Scheme.ord_inv]
    exact congrArg (Int.cast : ℤ → ℝ) (neg_eq_iff_eq_neg.mp (hmin.unique h'))
  have ha : K.ω = b⁻¹ • wedge X g := by rw [← hb,inv_smul_smul₀ hb0]
  have hop := top_monomial (p := p) K g _ ha
  have hp := (Fact.out : p.Prime).one_lt
  have hn : (b⁻¹ * ∏ i, g i) ^ (p-1) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hop
    exact zero_ne_one hop
  have hg : (∏ i, g i) ≠ 0 := by
    intro hz
    exact hn (by rw [hz,mul_zero,zero_pow (by omega : p-1 ≠ 0)])
  have hpos (i) (_ : i ∈ Finset.univ) : 0 ≤ (ord E (g i) : ℝ) := by
    have hsi : s i ≠ 0 := fun hi => Finset.prod_ne_zero_iff.mp hg i (Finset.mem_univ _)
      (by simp [g,hi])
    exact_mod_cast Scheme.ord_algebraMap_nonneg (X := X.S) (x := E.val) hsi
  have hs' : (1 : ℝ) ≤ ∑ i, (ord E (g i) : ℝ) := by
    refine le_trans ?_ (Finset.single_le_sum hpos (Finset.mem_univ (j 0)))
    change 1 ≤ (ord E (algebraMap R X.S.functionField (s (j 0))) : ℝ)
    rw [hj]
    exact_mod_cast (Scheme.ord_algebraMap_irreducible hu).ge
  refine ⟨_,hop,hn,?_⟩
  rw [heq]
  unfold ord at hs' ⊢
  rw [Scheme.ord_pow,Scheme.ord_mul (inv_ne_zero hb0) hg,
    Scheme.ord_prod _ _ _ (Finset.prod_ne_zero_iff.mp hg),Int.cast_mul,Int.cast_natCast,
    Int.cast_add,Int.cast_sum,Nat.cast_sub hp.le,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (by exact_mod_cast hp.le))
  linarith only [hs']

end BCHM.Session1.Transport
end
