module

public import BCHM.Session2.ResolutionFanRealized
import BCHM.Session2.ResolutionFanPrime
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Ring

/-! Cartier equations for the left determinant divisors recover
the individual components by determinant-one elimination. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

open FanBase Session1
variable {C : Crossing D} {E : Fin (m+1) → Prime Y}

theorem Realized.left_coeff (h : Realized C F a N E) (i j : Fin (m+1)) :
    (N • left F E i) (E j) = ((max ((N:ℤ)*det (F.v j) (F.v i)) 0 : ℤ) : ℝ) := by
  unfold left
  rw [Finsupp.smul_apply,Finset.sum_apply',Finset.sum_eq_single j]
  · by_cases hj : j < i
    · rw [ite_eq_left hj,max_eq_left
        (mul_nonneg (by positivity) (FanBase.positive F _ _ hj).le)]
      simp [nsmul_eq_mul,zsmul_eq_mul,Prime.divisor]
    have he : det (F.v j) (F.v i) ≤ 0 := by
      rcases (le_of_not_gt hj).eq_or_lt with rfl|hlt
      · simp [det,mul_comm]
      rw [show det (F.v j) (F.v i) = -det (F.v i) (F.v j) by unfold det;ring]
      exact neg_nonpos.mpr (FanBase.positive F _ _ hlt).le
    rw [ite_eq_right hj,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)]
    simp
  · intro k _ hk
    split
    · rw [Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply,ite_eq_right (h.inj.ne hk),smul_zero]
    · rfl
  · simp

theorem Realized.left_cartier (h : Realized C F a N E) (i : Fin (m+1)) :
    Cartier (N • left F E i) := by
  intro y
  obtain ⟨U,z,hU,hz,hsgn,hval⟩ := h.model.direction y i
  have he (P : Prime Y) (hp : P.val ∈ U) :
      (N • left F E i) P = ((max (ord P z) 0 : ℤ) : ℝ) := by
    by_cases hm : P ∈ Set.range E
    · obtain ⟨j,rfl⟩ := hm
      rw [h.left_coeff,hval _ hp _ (h.weight j)]
    have hh : left F E i P = 0 := by
      rw [left,Finset.sum_apply']
      refine Finset.sum_eq_zero (fun j _ => ?_)
      split
      · rw [Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply,
          ite_eq_right (show E j ≠ P from fun h => hm ⟨j,h⟩),smul_zero]
      · rfl
    rw [hval _ hp _ (h.outside P hm)]
    simp [det,Finsupp.smul_apply,hh]
  rcases hsgn with h|h
  · exact ⟨U,z,hU,hz,fun P hp => by rw [he P hp,max_eq_left (h P hp)]⟩
  exact ⟨U,1,hU,one_ne_zero,fun P hp => by rw [he P hp,max_eq_right (h P hp)];simp [ord]⟩

theorem descReal {A : Divisor Y} (hy : IsNormal Y.S) (h : RCartier A) :
    Desc (Modification.identity Y) A := by
  obtain ⟨G,hG,_⟩ := pullbackExists hy hy (Modification.identity Y) A h
  obtain rfl : G = A := Finsupp.ext fun P => identityCoeff _ _ (hG P)
  exact ⟨_,h,hG⟩

theorem Realized.real (h : Realized C F a N E) (i : Fin (m+1)) : RCartier (E i).divisor := by
  have hy := h.model.normal
  obtain ⟨hf,hs⟩ := h.total_real
  have hd := descReal hy hf
  have hdesc (j) : Desc (Modification.identity Y) (part F E j) := by
    have hh := realSmul (realCartier (h.left_cartier j)) ((N:ℝ)⁻¹)
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr h.model.positive)] at hh
    rw [part_left]
    exact (descReal hy hh).sub (hd.nat _)
  obtain ⟨A,hA,hp⟩ := recover F E hd (descReal hy hs) hdesc i
  exact (show (E i).divisor = A from Finsupp.ext fun P => identityCoeff _ _ (hp P)).symm ▸ hA

theorem Realized.factorial (h : Realized C F a N E) : QFactorial Y :=
  FanBase.factorial (q := a) D.dlt.1.2.1.1 h.model.normal D.factorial E h.inj h.real h.exceptional

end BCHM.Comparison.FanBlowup
end
end

