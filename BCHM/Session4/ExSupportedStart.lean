module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Effective
public import BCHM.Session4.ExFloorProgram
import BCHM.Session4.ExRationalLC
import BCHM.Session4.Mobile
import BCHM.Session2.DilutionRegular
import BCHM.Session5.Ample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Start scaling the prime outside the numerical representative. Relative
ampleness of the prime and the upper adjoint suffice for the program. -/
theorem floorSupportedWithRelativePrime {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hFlip : FloorFlipInput (p := p) U) (K B N : Divisor X)
    (hDlt : Dlt K B) (hSNC : ∀ x, SNCAt B x) (hN : 0 ≤ N) (hNum : NumEq π (K+B) N)
    (hFloor : ∀ P, N P ≠ 0 → B P = 1) (A : Prime X) (G : Divisor X) (γ : ℝ)
    (hA : Ample π A.divisor) (hGA : G A = 0) (hγ : 0 < γ) (hγ' : γ < 1/2)
    (hBG : B = G+γ • A.divisor) (hUpper : Ample π (K+G+(1/2 : ℝ) • A.divisor)) :
    ∃ φ : BirationalContraction π, StrictDlt φ K B N := by
  have hSub := hDlt.1.2.1
  have hx := hSub.1
  have hreal := Dilution.realCartierOnRegular hx (fun x => (hSNC x).1)
  have hFac : QFactorial X := fun D hD => rationalCartierOfReal (hreal D) <| by
    intro P
    obtain ⟨m,hm⟩ := hD P
    exact ⟨m,by exact_mod_cast hm⟩
  let d := (1/2 : ℝ)-γ
  have hd : 0 < d := sub_pos.mpr hγ'
  let C := d • A.divisor
  have hAeff : 0 ≤ A.divisor := by
    intro P
    simp only [Prime.divisor,Finsupp.single_apply,Finsupp.zero_apply]
    split_ifs <;> norm_num
  have hC : 0 ≤ C := smul_nonneg hd.le hAeff
  have hBa : B A = γ := by simp [hBG,hGA,Prime.divisor]
  have hCcoeff (t : ℝ) (P : Prime X) : (B+t • C) P = if P = A then γ+t*d else B P := by
    by_cases hP : P = A
    · simp [hP,C,Prime.divisor,hBa]
    · simp [hP,C,Prime.divisor,Ne.symm hP]
  have hBup (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ∀ P, (B+t • C) P ≤ 1 := by
    intro P
    rw [hCcoeff]
    split_ifs
    · have hm := mul_le_mul_of_nonneg_right ht.2 hd.le
      dsimp [d] at hm
      change γ+t*((1/2 : ℝ)-γ) ≤ 1
      linarith only [hm]
    · exact hDlt.1.2.bound P
  have hCoeff (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      Dlt K (B+t • C) ∧ AmpleFraction π (B+t • C) := by
    have hB₀ : 0 ≤ B+t • C := add_nonneg hDlt.1.1 (smul_nonneg ht.1 hC)
    have hS (P : Prime X) (hP : (B+t • C) P ≠ 0) : B P ≠ 0 := by
      by_cases hPA : P = A
      · simpa [hPA,hBa] using hγ.ne'
      · rw [hCcoeff,ite_eq_right hPA] at hP
        exact hP
    have hS' x := snc_of_subset (B+t • C) B hS x (hSNC x)
    have hLC : LC K (B+t • C) := ⟨hB₀,
      (sncSubLC K _ ⟨hx,hSub.2.1,hreal _⟩ hS').mpr (hBup t ht)⟩
    refine ⟨⟨hLC,⊤,fun x _ => hS' x,by simp⟩,
      γ • A.divisor,smul_nonneg hγ.le hAeff,ampleScale hA hγ,?_⟩
    intro P
    by_cases hPA : P = A
    · subst P
      have hh : γ+t*d ≤ (1/2 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right ht.2 hd.le
        dsimp [d] at hm
        change γ+t*((1/2 : ℝ)-γ) ≤ (1/2 : ℝ)
        linarith only [hm]
      have hne : (B+t • C) A ≠ 1 := by rw [hCcoeff,if_pos rfl]; linarith only [hh]
      rw [Fraction,Finsupp.filter_apply,ite_eq_left hne]
      simpa [hCcoeff,Prime.divisor] using
        (le_add_of_nonneg_right (mul_nonneg ht.1 hd.le) : γ ≤ γ+t*d)
    · have h₀ : 0 ≤ Fraction (B+t • C) P := by
        rw [Fraction,Finsupp.filter_apply]
        split_ifs <;> first | exact hB₀ P | exact le_rfl
      simpa [Prime.divisor,Ne.symm hPA] using h₀
  have hUpperEq : B+C = G+(1/2 : ℝ) • A.divisor := by
    rw [hBG,show C = d • A.divisor by rfl,add_assoc,← add_smul]
    have he : γ+d = (1/2 : ℝ) := by unfold d; ring
    rw [he]
  have hNef : Nef π (K+B+(1 : ℝ) • C) := by
    rw [one_smul,add_assoc,hUpperEq,← add_assoc]
    exact Session5.nefOfAmple hUpper
  let s : Stage U := ⟨X,π,hπ,hFac,K,B,C,hDlt⟩
  have hControl : 0 ≤ C ∧ ∃ η : ℝ, 0 < η ∧ η • C ≤ Fraction B := by
    refine ⟨hC,γ/d,div_pos hγ hd,?_⟩
    have hEq : (γ/d) • C = γ • A.divisor := by
      change (γ/d) • (d • A.divisor) = γ • A.divisor
      rw [smul_smul,div_mul_cancel₀ _ hd.ne']
    rw [hEq]
    intro P
    by_cases hPA : P = A
    · subst P
      have hBa' : B A ≠ 1 := by rw [hBa]; linarith only [hγ']
      rw [Fraction,Finsupp.filter_apply,ite_eq_left hBa']
      simp [hBa,Prime.divisor]
    · have h₀ : 0 ≤ Fraction B P := by
        rw [Fraction,Finsupp.filter_apply]
        split_ifs <;> first | exact hDlt.1.1 P | exact le_rfl
      simpa [Prime.divisor,Ne.symm hPA] using h₀
  exact floorSupportedProgram hp s hr hFlip N hN hNum hFloor 1 one_pos hNef hControl hCoeff

end BCHM.Session4
end
end
