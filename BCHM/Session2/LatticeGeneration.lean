module

public import BCHM.Session2.LatticeSum
import BCHM.Session2.SourceWeight
import BCHM.Session5.AmpleSums
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

/-! Descent of generation along a base point free ample multiple.
Surjectivity of multiplication in every nonnegative degree suffices,
since a section near a point extends after a nonvanishing twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X Z : Variety k} {r l : ℕ}
    {x : X.S} {D H : Divisor X} {v w : Fin r → X.F}
    (M : Lattice X r)

private def Generated (D : Divisor X) (x : X.S) (v : Fin r → X.F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → X.F) (b : Fin m → Fin r → X.F),
    (∀ i, Reg x (a i) ∧ ∀ y, Twist M D y (b i)) ∧ v = ∑ i, a i • b i

private theorem generated_mul {s : X.F} (hs : Reg x s) (hv : M.Generated D x v) :
    M.Generated D x (s • v) := by
  obtain ⟨m,a,b,h,rfl⟩ := hv
  exact ⟨m,fun i => s*a i,b,fun i => ⟨(ringAt x).mul_mem hs (h i).1,(h i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

private theorem generated_add (hv : M.Generated D x v) (hw : M.Generated D x w) :
    M.Generated D x (v+w) := by
  obtain ⟨m,a,b,h,rfl⟩ := hv
  obtain ⟨n,c,d,h',rfl⟩ := hw
  refine ⟨m+n,Fin.append a c,Fin.append b d,fun i => ?_,?_⟩
  · cases i using Fin.addCases
    · simpa using h _
    · simpa using h' _
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]

private theorem generated_sum (s : Finset (Fin l)) (f : Fin l → Fin r → X.F)
    (h : ∀ i, M.Generated D x (f i)) : M.Generated D x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,by simp⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact M.generated_add (h _) ih

theorem generate [IsAffine Z.S] (hx : IsNormal X.S) {π : X.S ⟶ Z.S}
    (hd : Cartier D) (ha : AmpleCartier π H)
    (s : Fin l → X.F) (hs : ∀ i, s i ∈ Sections H)
    (hg : ∀ y, ∃ i, GeneratesAt H 1 (s i) y)
    (hz : ∀ j : ℕ, H1Zero ((M.copies l).cut (LinearMap.ker (combine r s))) (D+j • H)) :
    TwistedGeneration M D := by
  intro x z hz'
  obtain ⟨t,ht⟩ := eqnAt ha.1 x
  have h (j : ℕ) (f : Fin r → X.F) (hf : ∀ y, Twist M (D+j • H) y f) :
      M.Generated D x (t^j • f) := by
    induction j generalizing f with
    | zero =>
      simp only [zero_smul,add_zero] at hf
      exact ⟨1,fun _ => 1,fun _ => f,fun _ => ⟨(ringAt x).one_mem,hf⟩,by simp⟩
    | succ j ih =>
      simp only [succ_nsmul,← add_assoc] at hf
      obtain ⟨w,hw,rfl⟩ := M.multiplication hx (cartierAdd hd (cartierNat ha.1 j)) s hg (hz j) f hf
      rw [Finset.smul_sum]
      apply M.generated_sum
      intro i
      have hi := M.generated_mul ((localEqn hx ht).mp (hs i x)) (ih _ (hw i))
      rwa [smul_smul, mul_comm (t * s i), ← mul_assoc, ← pow_succ, mul_smul] at hi
  obtain ⟨j,b,hb,hf⟩ := (M.twist hx D hd).nonvanishingPower hx ha (x := x) (v := z) hz'
  have hv := h j (b • z) (fun y => (M.twist_add hx hd (cartierNat ha.1 j)).mpr (hf y))
  have hu := (localEqn hx (eqnGen hb)).mp (invertLocal (eqnPow ht j))
  rw [smul_smul] at hv
  rw [← mul_inv_rev] at hu
  have hn := mul_ne_zero (pow_ne_zero j (eqn_ne ht)) hb.1
  have hg' := M.generated_mul hu hv
  rw [inv_smul_smul₀ hn] at hg'
  exact hg'

end BCHM.Comparison.Lattice
end
