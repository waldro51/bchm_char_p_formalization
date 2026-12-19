module

public import BCHM.Session3.GStepsNormalized
import Mathlib.Tactic.Linarith

/-! The floor test on every selected successor depends only on ACC
and free-system averaging in strictly smaller dimension. The comparison
uses the very same gap even when the limiting coefficient is irrational. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Session4
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}
    {n p l : ℕ} {w : Fin n → ℝ} {c t : ℝ}

private theorem no_threshold_dim_zero (t : ℝ) : ¬ SystemThreshold.{u} p 0 w t := by
  rintro ⟨k,_,_,_,X,K,B,M,hd,_,_,_,hmax⟩
  refine (lt_add_one t).not_ge (hmax.2 ⟨hmax.1.1.trans (lt_add_one t).le,?_⟩)
  intro Y hy a E
  have h := Order.coheight_le_krullDim E.val
  rw [E.property,← Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := Y.S))] at h
  change (1 : WithBot ℕ∞) ≤ topologicalKrullDim Y.S at h
  rw [dimensionOfModification a,hd] at h
  norm_num at h

/-- Use the dimension of the normalized floor, including dimension zero. -/
theorem gap_below (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (B : Marks Z) (hc : 0 < c)
    (acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ l, l+1 = n → ∀ s,
      SystemThreshold.{u} p l (fun i => (weights B i:ℝ)) s → c-ρ < s → c ≤ s := by
  have hn' : n < p := by have h := hd.2; rw [hn] at h; exact_mod_cast h
  let S := {s : ℝ | SystemThreshold.{u} p (n-1) (fun i => (weights B i:ℝ)) s}
  have hacc (s : ℕ → ℝ) (hs : ∀ j, s j ∈ S) : ¬ StrictMono s := by
    by_cases h : n-1 = 0
    · have h0 : SystemThreshold.{u} p (n-1) _ _ := hs 0
      rw [h] at h0
      exact (no_threshold_dim_zero _ h0).elim
    exact acc (n-1) (by omega) (by omega) (max_lt hd.1 (by omega))
      (fun _ i => (weights B i:ℝ)) (fun j i => by exact_mod_cast weight_pos B i)
      (fun _ => monotone_const) s hs
  obtain ⟨ρ,hρ,hρc,hgap⟩ := acc_gap hc hacc
  refine ⟨ρ,hρ,hρc,fun l hl s hs => hgap _ ?_⟩
  change SystemThreshold.{u} p (n-1) _ _
  rwa [show n-1 = l by omega]

/-- The gap simultaneously improves the system coefficient on any
normalized chart of the common dimension. -/
theorem improve [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : InRange p T) (hn : topologicalKrullDim T.S = n)
    (B : Marks Z) (hc : 0 < c) {ρ : ℝ} (hρ : ρ < c)
    (hgap : ∀ l, l+1 = n → ∀ s, SystemThreshold.{u} p l
      (fun i => (weights B i:ℝ)) s → c-ρ < s → c ≤ s)
    (bound : ∀ l < n, 0 < l → max 5 l < p → ∀ v : Fin B.count → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, SystemThreshold.{u} p l v s →
      s ≤ l ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ)))
    {X : Variety k} {L Θ : Divisor X} {M : Fin (B.count+1) → Mark X}
    (hX : topologicalKrullDim T.S = topologicalKrullDim X.S + 1)
    (h : RationalPair L Θ) (hf : Fractions Θ (L+Θ) (fun i => (M i).G))
    (h0 : TestSystems L Θ M (Fin.cons 0 (fun i => (weights B i:ℝ))) true)
    (ht : c-ρ < t)
    (hs : TestSystems L Θ M (Fin.cons t (fun i => (weights B i:ℝ))) false) :
    TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false ∧
      ((¬∃ r : ℚ, c = r) → ∃ d > c, TestSystems L Θ M
        (Fin.cons d (fun i => (weights B i:ℝ))) false) := by
  obtain ⟨l,hl⟩ := dimensionNatural X
  have hn' : n < p := by have h := hd.2; rw [hn] at h; exact_mod_cast h
  have he : l+1 = n := by rw [hn,hl] at hX; exact_mod_cast hX.symm
  refine raise hc hρ (hgap l he) ?_ hl h hf h0 ht hs
  intro s hs
  rcases Nat.eq_zero_or_pos l with rfl|hl'
  · exact (no_threshold_dim_zero _ hs).elim
  exact (bound l (by omega) hl' (max_lt hd.1 (by omega))
    (fun i => (weights B i:ℝ)) (fun i => by exact_mod_cast (weight_pos B i).le)
    s hs).2 (fun i => ⟨_,rfl⟩)

theorem floor_gap_of_lower [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : InRange p T) (hn : topologicalKrullDim T.S = n)
    (B : Marks Z) (hc : 0 < c)
    (chart : ∀ Y : Chart T, topologicalKrullDim Y.Y.S = topologicalKrullDim T.S)
    (snc : ∀ (X : Variety k), IsNormal X.S → ∀ (F : Divisor X) (R : Prime X),
      ∃ V : X.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x)
    (acc : ∀ l < n, 0 < l → max 5 l < p → ∀ v : ℕ → Fin B.count → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, SystemThreshold.{u} p l (v j) (s j)) → ¬ StrictMono s)
    (average : ∀ (X : Variety k), topologicalKrullDim T.S = topologicalKrullDim X.S + 1 →
      ∀ L Θ : Divisor X, RationalPair L Θ → ∀ M : Fin (B.count+1) → Mark X,
        AdmitsAverages L Θ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (Y : Chart T) (I : Finset T.F) (t : ℚ),
      c-ρ < (t:ℝ) → MarkedPair Y B I t → ∀ d, 0 < d → d ≤ c → FloorTest Y B I d := by
  obtain ⟨ρ,hρ,hρc,hgap⟩ := gap_below hp hd hn B hc acc
  refine ⟨ρ,hρ,hρc,fun Y I t ht h d hd' hdc => ?_⟩
  have hy : InRange p Y.Y := ⟨hd.1,by rw [chart]; exact hd.2⟩
  obtain ⟨N,L,Θ,M,hN,hL,hf,h0,hs,hback⟩ := normalized_test hp hy
    (snc Y.Y Y.data.2.1.1.2.1.1) h ((sub_pos.mpr hρc).trans ht)
  rw [chart] at hN
  obtain ⟨l,hl⟩ := dimensionNatural N.T
  have he : l+1 = n := by rw [hn,hl] at hN; exact_mod_cast hN.symm
  have hi : TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false := by
    by_contra hfail
    obtain ⟨s,hst,hmax⟩ := maximum hL h0 ((sub_pos.mpr hρc).trans ht) hs ⟨c,hc.le,hfail⟩
    have hs' : SystemThreshold.{u} p l (fun i => (weights B i:ℝ)) s :=
      ⟨k,inferInstance,inferInstance,inferInstance,N.T,L,Θ,M,hl,hL,hf,h0,hmax⟩
    have hle := hgap l he _ hs' (ht.trans_le hst)
    exact hfail (hmax.1.2.decrease N.normal (by
      intro i
      cases i using Fin.cases <;> simp [hle]))
  refine hback d hd' (hi.decrease N.normal ?_) (average N.T hN L Θ hL M)
  intro i
  cases i using Fin.cases <;> simp [hdc]

end BCHM.Graphs.SystemGap
end
