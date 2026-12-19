module

public import BCHM.Session2.ResolutionPencilAchieve
import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith

/-! Two bounds for the order of a restricted divisor at a prime on a
higher model. The lower estimate allows a fixed loss in the section
order independent of the power. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallCompare
variable {k : Type u} [Field k] {Y Z U F : Variety k} {L : Prime Y}
  {A : Divisor Y} {H : Divisor U} {ν : Normalization L U}

theorem le (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S)
    (hq : QCartier A) (ha : Ample π A) (h0 : A L = 0)
    (hr : Restriction ν.ι A H) (d : Modification F U) (hf : IsNormal F.S) (P : Prime F)
    {x y : ℝ} (hp : PullbackCoeff d H P x)
    (upper : ∀ (m : ℕ) (s : Y.F) (t : U.F), 0 < m → s ∈ Sections (m • A) →
      RestrictsFunction ν.ι s t → t ≠ 0 → 0 ≤ (ord P (d.pull t) : ℝ) + m*y) : x ≤ y := by
  obtain ⟨m,s,t,hm,hs,ht,ht0,he⟩ := PencilGraph.achieved hy π hz hq ha h0 hr d hf P hp
  have ho := upper m s t hm (fun z => sectionOn.mp hs z trivial) ht ht0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he' := (div_eq_iff hm'.ne').mp he
  apply le_of_mul_le_mul_left _ hm'
  linarith only [he',ho]

theorem ge (hy : IsNormal Y.S)
    (hr : Restriction ν.ι A H) (d : Modification F U) (hf : IsNormal F.S) (P : Prime F)
    {x y : ℝ} (hp : PullbackCoeff d H P x)
    (lower : ∃ b : ℝ, ∀ N : ℕ, ∃ (m : ℕ) (s : Y.F) (t : U.F), N < m ∧
      s ∈ Sections (m • A) ∧ RestrictsFunction ν.ι s t ∧ t ≠ 0 ∧
      (ord P (d.pull t) : ℝ) + m*y ≤ b) : y ≤ x := by
  obtain ⟨b,hb⟩ := lower
  by_contra! h
  have hpos := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_gt (b/(y-x))
  obtain ⟨m,s,t,hm,hs,ht,ht0,hb'⟩ := hb N
  have hbig := (div_lt_iff₀ hpos).mp (lt_trans hN (Nat.cast_lt.mpr hm))
  have hm' := lt_of_le_of_lt (Nat.zero_le _) hm
  have hsec : IsSection A ⊤ m s := sectionOn.mpr fun z _ => hs z
  have ho := PencilGraph.lower hy hr d hf P hp hm' hsec ht ht0
  have h' := (le_div_iff₀ (by exact_mod_cast hm' : (0 : ℝ) < m)).mp ho
  linarith only [hbig,hb',h']

end BCHM.Comparison.WallCompare
end
