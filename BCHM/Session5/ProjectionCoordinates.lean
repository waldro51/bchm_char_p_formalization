module

public import BCHM.Session5.ProjectionStep
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.Linarith

/-! Linear coordinate systems with just one equation. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NR.Projection
variable {k R E : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Field E] [Algebra k E] [Algebra R E] [IsScalarTower k R E]
  {m n : ℕ}

theorem reduce [Infinite k] (inj : Function.Injective (algebraMap R E))
    (hd : Algebra.trdeg k E = n) (hm : n+1 ≤ m)
    (x : Fin m → R) (hx : Avoids x)
    (hi : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) R) :
    ∃ w : Fin (n+1) → R, Avoids w ∧
      Algebra.IsIntegral (Algebra.adjoin k (Set.range w)) R ∧
      ∀ i, w i ∈ Submodule.span k (Set.range x) := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨x,hx,hi,fun i => Submodule.subset_span (Set.mem_range_self i)⟩
  | succ m hm ih =>
    obtain ⟨y,hy,hy',hs⟩ := eliminate inj (by rw [hd]; exact_mod_cast hm : Algebra.trdeg k E < m)
      x hx hi
    obtain ⟨w,hw,hw',h⟩ := ih y hy hy'
    refine ⟨w,hw,hw',fun i => ?_⟩
    have hle : Submodule.span k (Set.range y) ≤ Submodule.span k (Set.range x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hs j
    exact hle (h i)

theorem reorder [FaithfulSMul k R] (hr : Algebra.trdeg k R = n)
    (x : Fin (n+1) → R) (hi : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) R) :
    ∃ w : Fin (n+1) → R, Set.range w = Set.range x ∧
      AlgebraicIndependent k (fun i : Fin n => w i.succ) := by
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  letI := ((Set.finite_range x).subset hs).fintype
  have hc : Fintype.card s = n := by
    rw [← hb.cardinalMk_eq_trdeg,Cardinal.mk_fintype] at hr
    exact_mod_cast hr
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose t ht using fun i => hs (e i).property
  have ht' : Function.Injective t := fun i j h => e.injective
    (Subtype.ext ((ht i).symm.trans ((congrArg x h).trans (ht j))))
  obtain ⟨a,ha⟩ : ∃ a, a ∉ Set.range t := by
    by_contra! h
    have hh := Fintype.card_le_of_surjective t (fun a => h a)
    simp at hh
  let b := Fin.cons (α := fun _ => Fin (n+1)) a t
  have hin : Function.Injective b := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun _ => rfl
      | succ j => simp [b]; exact fun h => (ha ⟨j,h.symm⟩).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [b]; exact fun h => (ha ⟨i,h⟩).elim
      | succ j => simp only [b,Fin.cons_succ]; exact fun h => congrArg Fin.succ (ht' h)
  have hb' : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr ⟨hin,rfl⟩
  refine ⟨x ∘ b,by rw [Set.range_comp,Set.range_eq_univ.mpr hb'.2,Set.image_univ],?_⟩
  convert hb.1.comp e e.injective using 1
  funext i
  simp [b,ht]

theorem transDegree [FaithfulSMul R E] [Algebra.IsAlgebraic R E]
    [FaithfulSMul k R] (hd : Algebra.trdeg k E = n) : Algebra.trdeg k R = n := by
  rw [← trdeg_add_eq k R (A := E),trdeg_eq_zero (R := R) (A := E),add_zero] at hd
  exact hd

end BCHM.NR.Projection
end
