module

public import BCHM.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k}

theorem nefOfAmple {π : X.S ⟶ U.S} {D : Divisor X} (h : Ample π D) :
    Nef π D := by
  obtain ⟨r, c, A, ha, rfl⟩ := h
  refine ⟨⟨r+1, c, A, fun i => (ha i).2.1, rfl⟩, ?_⟩
  rintro _ ⟨s, d, B, hb, rfl⟩ ε hε
  refine ⟨r+1+s, Fin.append (m := r+1) (n := s+1) c (fun i => ε * d i),
    Fin.append (m := r+1) (n := s+1) A B, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases (m := r+1) (n := s+1) with
    | left i => simpa only [Fin.append_left] using ha i
    | right i =>
      simp only [Fin.append_right]
      exact ⟨mul_pos hε (hb i).1, (hb i).2⟩
  · erw [Fin.sum_univ_add (a := r+1) (b := s+1)]
    simp only [Fin.append_left, Fin.append_right, Finset.smul_sum, mul_smul]

end BCHM.Session5
