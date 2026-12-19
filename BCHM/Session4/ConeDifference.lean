module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public noncomputable section
open Polynomial IsLocalRing
universe u
namespace BCHM.BPF.Line.Cone

theorem unitCoeff_of_unitDifference {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (p : Polynomial R) (φ : R →+* S) (t : R)
    (h : IsUnit (φ (p.eval t - p.eval 0))) :
    ∃ n, 0 < n ∧ IsUnit (φ (p.coeff n)) := by
  let g := (residue S).comp φ
  by_contra! hn
  have he : p.map g = C (g (p.coeff 0)) := by
    ext n
    rw [coeff_map,coeff_C]
    by_cases e : n = 0
    · simp [e]
    simp only [e,ite_false]
    exact not_not.mp ((residue_ne_zero_iff_isUnit _).not.mpr (hn n (Nat.pos_of_ne_zero e)))
  apply (residue_ne_zero_iff_isUnit _).mpr h
  change g (p.eval t - p.eval 0) = 0
  rw [map_sub,← eval_map_apply,← eval_map_apply,he,eval_C,eval_C,sub_self]

end BCHM.BPF.Line.Cone
end
