module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirCuts
public import BCHM.Session4.StageOneComponent
public import BCHM.Session4.StageRestrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K B : Divisor X} {P : Prime X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 900000 in
/-- At any prime over the trace of a positive fractional component, the
different is positive. A unit component through the same generic point
would force the marked coefficient sum to exceed one. -/
theorem differentFraction (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (h : Dlt K (P.divisor+B)) (hb : 0 ≤ B) {N : PrimeNormalization P}
    {L G : Divisor N.T} (hg : IsDifferent N K B L G) (hl : LC L G)
    (hfloor : FloorLocus G = N.ν ⁻¹' FloorLocus B)
    (Q : Prime N.T) (R : Prime X) (hr₀ : 0 < B R) (hr₁ : B R ≠ 1)
    (hrq : N.ν Q.val ∈ R.locus) : 0 < G Q ∧ G Q ≠ 1 := by
  have h₀ := bare_plt hp hf h hb
  obtain ⟨K',he,hs,_⟩ := hg.2
  obtain ⟨D,hD⟩ := restrictAdjoint hp hr.inRange K 0 (by simpa using h₀.1) rfl N K' L he hs
  obtain ⟨m,l,hm,hd,hval,hpos⟩ := markedDifferent hp hr.inRange K B h₀ hf hb hg.1 N L D G
    ⟨rfl,K',he,hs,hD⟩ hg Q
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a (S : Prime X) := (l S : ℝ) * B S
  have ha (S : Prime X) : 0 ≤ a S := mul_nonneg (Nat.cast_nonneg _) (hb S)
  have hsum : ∑ S ∈ B.support, a S ≤ 1 := by
    apply (div_le_div_iff_of_pos_right hm').mp
    unfold a
    linarith only [hval,hd,Directed.coeff_le_one hl Q]
  have hR : R ∈ B.support := Finsupp.mem_support_iff.mpr hr₀.ne'
  have hr' : 0 < a R := mul_pos (Nat.cast_pos.mpr ((hpos R hR).mpr hrq)) hr₀
  constructor
  · have hsum' : 0 < ∑ S ∈ B.support, a S :=
      hr'.trans_le (Finset.single_le_sum (f := a) (fun S _ => ha S) hR)
    rw [hval,hd]
    refine add_pos_of_nonneg_of_pos (sub_nonneg.mpr ?_) (div_pos hsum' hm')
    exact div_le_self zero_le_one (by exact_mod_cast hm)
  intro hQ
  have hmem : N.ν Q.val ∈ FloorLocus B := by
    rw [← Set.mem_preimage,← hfloor]
    exact unit_iff_floor.mp hQ
  obtain ⟨S,hS,hSq⟩ := Set.mem_iUnion₂.mp hmem
  have hne : R ≠ S := fun he => hr₁ (he.symm ▸ hS)
  have hS' : S ∈ B.support := Finsupp.mem_support_iff.mpr (hS.trans_ne one_ne_zero)
  have hS1 : 1 ≤ a S := by
    unfold a
    rw [hS,mul_one]
    exact_mod_cast (hpos S hS').mpr hSq
  have hle : ∑ T ∈ ({R,S} : Finset (Prime X)), a T ≤ ∑ T ∈ B.support, a T := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl|hT
      · exact hR
      rw [Finset.mem_singleton.mp hT]
      exact hS'
    exact fun T _ _ => ha T
  simp only [Finset.mem_singleton,hne,not_false_eq_true,Finset.sum_insert,
    Finset.sum_singleton] at hle
  exact (not_lt.mpr (hle.trans hsum)) (hS1.trans_lt (lt_add_of_pos_left _ hr'))

end BCHM.BPF
end
