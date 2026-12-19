module

public import BCHM.Types.BasePointFree
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {P : Divisor U}

private theorem cartierMultiple (h : Cartier D) (n : ℕ) : Cartier (n • D) := by
  intro x
  obtain ⟨V, f, hv, hf, he⟩ := h x
  refine ⟨V, f^n, hv, pow_ne_zero _ hf, fun Q hQ => ?_⟩
  simp only [Finsupp.smul_apply, nsmul_eq_mul, he Q hQ, ord, Scheme.ord_pow,
    Int.cast_mul, Int.cast_natCast]

theorem QCartier.subDiv (h : QCartier D) (h' : QCartier H) : QCartier (D-H) := by
  obtain ⟨m, hm, ha⟩ := h
  obtain ⟨n, hn, hb⟩ := h'
  refine ⟨m*n, mul_pos hm hn, ?_⟩
  rw [smul_sub, mul_smul, mul_smul, smul_comm m n D, sub_eq_add_neg]
  exact cartier_add (cartierMultiple ha _) (cartier_neg (cartierMultiple hb _))

namespace BPF

theorem QPull.cartier (h : QPull π H P) : QCartier H := by
  obtain ⟨m, G, hm, hg, f, hf⟩ := h
  have hc : Cartier (m • H - G) := fun x => ⟨⊤, f, trivial, hf.1, fun Q _ => hf.2 Q⟩
  exact ⟨m, hm, by simpa using cartier_add hc hg.2.1⟩

theorem QPull.ofQLin (h : QPull π H P) (he : QLin D H) : QPull π D P := by
  obtain ⟨m, G, hm, hg, g, hG⟩ := h
  obtain ⟨n, hn, f, hF⟩ := he
  refine ⟨n*m, n • G, mul_pos hn hm, by rw [mul_smul]; exact restrict_nat hg n,
    f^m * g^n, mul_ne_zero (pow_ne_zero _ hF.1) (pow_ne_zero _ hG.1), fun E => ?_⟩
  have ha := hF.2 E
  have hb := hG.2 E
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, ord,
    Scheme.ord_mul (pow_ne_zero _ hF.1) (pow_ne_zero _ hG.1), Scheme.ord_pow,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at ha hb ⊢
  rw [← ha, ← hb]
  ring

end BPF
end BCHM
end
end
