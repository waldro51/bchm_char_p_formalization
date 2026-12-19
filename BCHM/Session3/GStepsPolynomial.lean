module

public import BCHM.Session3.GStepsFrobenius
public import Mathlib.Algebra.CharP.IntermediateField
import StacksFrontier.FieldTheory.FrobeniusDegree
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Smooth.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Polynomial p-bases in a field of coordinate ratios
-/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Foundations.Projection Comparison.Frobenius

variable {k L E : Type u} [Field k] [Field L] [Field E]
  {r s p : ℕ} [Algebra L E] {t : Fin (s+2) → E}

def lifted (L : Type u) [Field L] [Algebra L E] {t : Fin (s+2) → E} (ha : ∀ i, t i ≠ 0)
    (i : Fin (s+2)) (l : Fin (s+1)) : LaurentField L t :=
  ⟨coordinate t i l,polynomial_le_field ha i (Algebra.subset_adjoin (Set.mem_range_self l))⟩

theorem lifted_ne (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) (l : Fin (s+1)) :
    lifted L ha i l ≠ 0 := fun h =>
  div_ne_zero (ha _) (ha _) (congrArg Subtype.val h)

def combined (b : Fin r → L) (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) :
    Fin (r+(s+1)) → LaurentField L t :=
  Fin.append (fun j => algebraMap L (LaurentField L t) (b j)) (lifted L ha i)

theorem combined_left (b : Fin r → L) (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) (l : Fin r) :
    ∃ j, combined b ha i j = algebraMap L (LaurentField L t) (b l) :=
  ⟨Fin.castAdd _ l,Fin.append_left ..⟩

theorem chart_ring (b : Fin r → L) (ha : ∀ i, t i ≠ 0) (i : Fin (s+2)) (z : LaurentField L t) :
    z.val ∈ polynomial L t i ↔ z ∈ Algebra.adjoin L (Set.range (combined b ha i)) := by
  let f := (LaurentField L t).val
  have eq : (Algebra.adjoin L (Set.range (combined b ha i))).map f = polynomial L t i := by
    rw [AlgHom.map_adjoin,← Set.range_comp]
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j =>
        simp only [Function.comp_apply,combined,Fin.append_left,AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ _
      | right j =>
        simp only [Function.comp_apply,combined,Fin.append_right]
        exact Algebra.subset_adjoin (Set.mem_range_self j)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨j,rfl⟩
      apply Algebra.subset_adjoin
      refine ⟨Fin.natAdd r j,?_⟩
      simp only [Function.comp_apply,combined,Fin.append_right]
      rfl
  rw [← eq,Subalgebra.mem_map]
  exact ⟨fun ⟨w,hw,h⟩ => (show w = z from Subtype.ext h) ▸ hw,fun hz => ⟨z,hz,rfl⟩⟩

private theorem chart_trdeg (ha : ∀ i, t i ≠ 0) (i : Fin (s+2))
    (hi : AlgebraicIndependent L (coordinate t i)) :
    Algebra.trdeg L (LaurentField L t) = ((s+1 : ℕ) : Cardinal.{u}) := by
  let B := polynomial L t i
  let F := LaurentField L t
  letI : Algebra B F := (Subalgebra.inclusion (polynomial_le_field ha i)).toAlgebra
  haveI : IsScalarTower L B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul B F := Subalgebra.inclusion.faithfulSMul
    (polynomial_le_field (k := L) ha i)
  haveI : IsFractionRing B F := polynomial_frac ha i
  haveI : Algebra.IsAlgebraic B F := by
    constructor
    intro z
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective B z
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap x).mul (isAlgebraic_algebraMap y).inv
  have he : MvPolynomial (Fin (s+1)) L ≃ₐ[L] B := hi.aevalEquiv
  change Algebra.trdeg L F = _
  rw [← trdeg_add_eq L B (A := F),trdeg_eq_zero (R := B) (A := F),add_zero,← he.trdeg_eq]
  simp [Cardinal.mk_fintype]

variable [Algebra k L] [PerfectField k] [CharP k p] [CharP L p] [Fact p.Prime]
  [CharP E p] {b : Fin r → L}

private theorem complete_subfield {F : Type u} [Field F] [Algebra L F] (hb : PBasis k b p)
    (M : Subfield F) (hpow : ∀ z : F, z ^ p ∈ M)
    (hg : ∀ j, algebraMap L F (b j) ∈ M) (c : L) :
    algebraMap L F c ∈ M := by
  have hs : Function.Surjective (BCHM.Comparison.Frobenius.evaluate b p) :=
    (coordinatesOfBasis b hb).2
  obtain ⟨a,rfl⟩ := hs c
  simp only [BCHM.Comparison.Frobenius.evaluate,map_sum,map_mul,map_pow,map_prod]
  exact Subfield.sum_mem _ fun i _ => mul_mem (hpow _)
    (Subfield.prod_mem _ fun j _ => pow_mem (hg j) _)

private theorem chart_span (hb : PBasis k b p) (ha : ∀ i, t i ≠ 0) (i : Fin (s+2))
    [Algebra k (LaurentField L t)] :
    ⊤ ≤ Submodule.span (compositumFrobenius k (LaurentField L t) p)
      (Set.range (monomialFamily (combined b ha i) p)) := by
  let x := combined b ha i
  let F := LaurentField L t
  let R := compositumFrobenius k F p
  let V := Submodule.span R (Set.range (monomialFamily x p))
  obtain ⟨M,hM⟩ := exists_subfield_eq_span_monomials (k := k) x p
  have hx (l) : x l ∈ M :=
    (hM _).mpr (Submodule.subset_span ⟨BoundedExp.single (Fact.out : p.Prime).one_lt l,
      monomialFamily_single _ _ _⟩)
  have hpow (z : F) : z ^ p ∈ M := by
    let c : R := ⟨z^p,Subfield.subset_closure (Or.inr ⟨z,rfl⟩)⟩
    have hc := V.smul_mem c ((hM 1).mp (one_mem M))
    have he : c • (1 : F) = z^p := mul_one (z ^ p)
    exact (hM _).mpr (show z ^ p ∈ V by simpa only [he] using hc)
  have hc (c : L) : algebraMap L F c ∈ M := complete_subfield hb M hpow
    (fun l => by obtain ⟨j,hj⟩ := combined_left b ha i l;rw [← hj];exact hx _) c
  have hin (z : F) (hz : z ∈ Algebra.adjoin L (Set.range x)) : z ∈ M := by
    induction hz using Algebra.adjoin_induction with
    | mem z h => obtain ⟨j,rfl⟩ := h;exact hx _
    | algebraMap c => exact hc _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  let B := polynomial L t i
  letI : Algebra B F := (Subalgebra.inclusion (polynomial_le_field ha i)).toAlgebra
  haveI : IsFractionRing B F := polynomial_frac ha i
  have hm (z : B) : algebraMap B F z ∈ M :=
    hin _ ((chart_ring b ha i _).mp z.property)
  intro z _
  apply (hM z).mp
  obtain ⟨a,c,_,rfl⟩ := IsFractionRing.div_surjective B z
  exact div_mem (hm a) (hm c)

theorem chart_basis [Algebra.EssFiniteType k L] (hb : PBasis k b p) (ha : ∀ i, t i ≠ 0)
    (i : Fin (s+2)) (hi : AlgebraicIndependent L (coordinate t i))
    [Algebra k (LaurentField L t)] [IsScalarTower k L (LaurentField L t)] :
    PBasis k (combined b ha i) p := by
  let F := LaurentField L t
  haveI : Algebra.EssFiniteType L F := by
    unfold F
    rw [field_eq L ha i]
    infer_instance
  haveI : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k L F
  haveI : Algebra.FormallySmooth k F := Algebra.formallySmooth_of_perfectField _ _
  haveI : Algebra.FormallySmooth k L := Algebra.formallySmooth_of_perfectField _ _
  have hL : Algebra.trdeg k L = (r : Cardinal.{u}) := by
    have h := hb.finrank_compositumFrobenius
    rw [finrank_compositumFrobenius_eq_pow_trdeg p,Nat.card_fin] at h
    have he := Nat.pow_right_injective (Fact.out : p.Prime).one_lt h
    rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k L)]
  haveI := Fintype.ofFinite (BoundedExp (Fin (r+(s+1))) p)
  have hm := chart_span hb ha i
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hm ?_,hm⟩
  rw [← Nat.card_eq_fintype_card,card_boundedExp,Nat.card_fin,
    finrank_compositumFrobenius_eq_pow_trdeg p,← trdeg_add_eq k L (A := F),hL,chart_trdeg ha i hi]
  rw [← Nat.cast_add,Cardinal.toNat_natCast]

end BCHM.Graphs.Canonical
end
