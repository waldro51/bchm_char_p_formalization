module

public import BCHM.Session3.CharacterCharts
public import BCHM.Session3.WideSlots
public import BCHM.GraphsSteps
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Countable spanning sets on affine complements and their behavior
along ascending chains of affine charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Submodule
open scoped Classical Cardinal
universe u
namespace BCHM.Graphs.Wide
open Session3.Descent
variable {k : Type u} [Field k] {T X W : Variety k}
attribute [local instance] Variety.scalars

lemma charts_basis {R C : Subring X.F} (h : Charts (algebraMap k X.F) R C) :
    ∃ A : Set X.F, A.Countable ∧ A.Nonempty ∧ A ⊆ (C : Set X.F) \ {0} ∧
      (C : Set X.F) ⊆ Submodule.span k A := by
  let B : Subalgebra k X.F := { C with algebraMap_mem' := h.scalar_mem }
  let b := Module.Free.chooseBasis k B
  have : Countable (Module.Free.ChooseBasisIndex k B) :=
    Cardinal.mk_le_aleph0_iff.mp (b.mk_eq_rank''.le.trans (Charts.rank B h))
  let U := Set.range fun i => (b i).val
  refine ⟨insert 1 U,(Set.countable_range _).insert _,⟨1,Set.mem_insert _ _⟩,?_,?_⟩
  · rintro _ (rfl|⟨i,rfl⟩)
    · exact ⟨C.one_mem,one_ne_zero⟩
    exact ⟨(b i).property,fun e => b.ne_zero i (Subtype.ext e)⟩
  have hle : ⊤ ≤ (Submodule.span k (insert 1 U)).comap B.val.toLinearMap := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  exact fun x hx => hle (show (⟨x,hx⟩ : B) ∈ (⊤ : Submodule k B) from trivial)

lemma complement_span [IsAffine W.S] (a : Modification X W) (hw : IsNormal W.S)
    (D : Prime W) :
    ∃ A : Set X.F, A.Countable ∧ Complement a D ⊆ Submodule.span k A := by
  obtain ⟨C,hC,h,_⟩ := complement_charts hw a.pull (algebraMap k X.F)
    (fun t => a.pull_constants t) D
  obtain ⟨A,hA,_,_,hs⟩ := charts_basis h
  rw [hC] at hs
  exact ⟨A,hA,hs⟩

theorem chart_algebra (Z : Chart T) :
    ∃ B : Subalgebra k T.F, (B : Set T.F) = Z.C ∧
      ∃ R, Charts (algebraMap k T.F) R B.toSubring := by
  have := Z.affine
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  have hj (t : k) : e (scalar Z.W t) = algebraMap k T.F t :=
    Z.ι.symm_apply_eq.mpr ((Z.a.pull_constants t).trans (Z.const t).symm)
  obtain ⟨C,hC,h,_⟩ := complement_charts hw e _ hj Z.D
  refine ⟨{ C with algebraMap_mem' := h.scalar_mem },?_,_,h⟩
  change (C : Set T.F) = Z.C
  rw [hC]
  ext x
  change (x = 0 ∨ _) ↔ (Z.ι x = 0 ∨ _)
  rw [map_eq_zero_iff _ Z.ι.injective]
  rfl

theorem chart_basis (Z : Chart T) :
    ∃ A : Set T.F, A.Countable ∧ A.Nonempty ∧ A ⊆ Z.C \ {0} ∧ Z.C ⊆ Submodule.span k A := by
  obtain ⟨B,hB,R,h⟩ := chart_algebra Z
  rw [← hB]
  exact charts_basis h

theorem span_in_complement (Z : Chart T) {S : Set T.F} (hs : S ⊆ Z.C \ {0}) :
    (span k S : Set T.F) ⊆ Z.C := by
  obtain ⟨B,hB,_⟩ := chart_algebra Z
  rw [← hB] at hs ⊢
  exact (show span k S ≤ B.toSubmodule from Submodule.span_le.mpr
    fun _ h => (hs h).1)

theorem span_in_base (Z : Chart T) {S : Set T.F} (hs : S ⊆ Z.A) :
    (span k S : Set T.F) ⊆ Z.A := by
  obtain ⟨F,hF⟩ := (chartBase Z).1
  have he : Z.A = (Algebra.adjoin k (F : Set T.F) : Set T.F) := by
    ext x
    rw [hF]
    exact Algebra.mem_adjoin_iff.symm
  rw [he] at hs ⊢
  exact (show span k S ≤ (Algebra.adjoin k (F : Set T.F)).toSubmodule from
    Submodule.span_le.mpr hs)

theorem Spans.cofinal {Z : Chart T} {f : ℕ → T.F} (h : Spans Z.C f)
    (Y : ℕ → Chart T) (hY : Monotone fun i => (Y i).A) (ha : ∀ n, f n ∈ (Y (n+1)).A) :
    ∀ x ∈ Z.C, ∃ i, x ∈ (Y i).A := by
  intro x hx
  obtain ⟨F,hF,hx⟩ := Submodule.mem_span_finite_of_mem_span (h.2 hx)
  obtain ⟨i,hi⟩ := hY.directed_le.exists_mem_subset_of_finset_subset_biUnion
    (s := F) (fun y hy => by
      obtain ⟨n,rfl⟩ := hF hy
      exact Set.mem_iUnion.mpr ⟨_,ha n⟩)
  exact ⟨i,span_in_base _ hi hx⟩

end BCHM.Graphs.Wide
end
