module

public import BCHM.Session4.DirAmple
public import BCHM.Session4.DirMovable
public import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {f : X.S ⟶ Y.S} {M : Divisor X}

theorem mobileOver (ρ : Y.S ⟶ U.S) (he : f ≫ ρ = π) (hm : IsMobile π M) :
    IsMobile f M := by
  obtain ⟨hq, n, hn, hc, hs⟩ := hm
  refine ⟨hq, n, hn, hc, fun P => ?_⟩
  obtain ⟨V, hv, g, hg, hgen⟩ := hs P
  have ht : f P.val ∈ ρ ⁻¹ᵁ V.val := by rw [← he] at hv; exact hv
  obtain ⟨W, hw, hP, hsub⟩ := exists_isAffineOpen_mem_and_subset ht
  refine ⟨⟨W, hw⟩, hP, g, ?_, hgen⟩
  exact hg.imp_right fun h Q hQ => h Q (by rw [← he]; exact hsub hQ)

theorem mobileAmple (hx : IsNormal X.S) (hm : AmpleCartier f M) : IsMobile f M := by
  obtain ⟨n, hn, hc, hgen⟩ := Directed.ample_multiple hx M hm
  refine ⟨⟨n,hn,hc⟩, n, hn, hc, fun P => ?_⟩
  obtain ⟨V, hv, hp, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f P.val ∈ (⊤ : Y.S.Opens) from trivial)
  obtain ⟨s, hs, h⟩ := hgen ⟨V,hv⟩ P.val hp
  refine ⟨⟨V,hv⟩, hp, s, ?_, ?_⟩
  · simpa [IsSection, Finsupp.smul_apply, nsmul_eq_mul] using hs
  · simpa [GeneratesAt, Finsupp.smul_apply, nsmul_eq_mul] using h

theorem ampleScale {H : Divisor X} (h : Ample π H) {a : ℝ} (ha : 0 < a) :
    Ample π (a • H) := by
  obtain ⟨r, c, L, hl, rfl⟩ := h
  exact ⟨r, fun i => a*c i, L, fun i => ⟨mul_pos ha (hl i).1, (hl i).2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

/-- Perturb over the original base by a small multiple of H and keep
the remainder of A ample over the intermediate base. -/
theorem interpolateMobile [IsAlgClosed k] (hf : Contraction f)
    (ρ : Y.S ⟶ U.S) (hρ : ProjectiveOver ρ) (hc : f ≫ ρ = π)
    (hx : IsNormal X.S) (hq : QFactorial X) (D G : Divisor X) (hd : NumEq f D 0)
    (t : ℝ) (ht : 0 < t) (hm : Movable π ((1-t) • D + t • G)) : Movable f G := by
  have hπ : ProjectiveOver π := by
    rw [← hc]
    exact ⟨IsProjectiveMorphism.comp hf.1.1 hρ.1, by rw [Category.assoc, hρ.2, hf.1.2]⟩
  obtain ⟨H, hH⟩ := Directed.ample_exists hπ hx
  refine ⟨realCartierOfFactorial hq _, fun A hA => ?_⟩
  obtain ⟨ε, he, ho⟩ := ampleOpen f hf.1 hx A H hA (ampleReal hH)
  let b := ε / 2
  have hb : 0 < b := half_pos he
  obtain ⟨m, d, L, hL, heq⟩ := ho (-b) (by rw [abs_neg, abs_of_pos hb]; exact half_lt_self he)
  obtain ⟨n, c, F, hF, hn⟩ := hm.2 _ (ampleScale hH (mul_pos ht hb))
  refine ⟨n + (m+1), Fin.append (fun i => t⁻¹*c i) d, Fin.append F L, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using And.intro (mul_nonneg (inv_pos.mpr ht).le (hF j).1)
        (mobileOver ρ hc (hF j).2)
    · intro j
      simpa using And.intro (hL j).1.le (mobileAmple hx (hL j).2)
  refine ⟨realCartierOfFactorial hq _, fun C hC => ?_⟩
  have hv : C.Vertical π := by
    rw [← hc]
    exact fun x y => congrArg ρ.base (hC x y)
  have h0 := hd.2 C hC
  rw [sub_zero] at h0
  let R := ((1-t) • D + t • G + (t*b) • H) - ∑ i, c i • F i
  have hz : degree C R = 0 := hn.2 C hv
  have hsum : (∑ i, Fin.append (fun j => t⁻¹ * c j) d i • Fin.append F L i) =
      t⁻¹ • (∑ i, c i • F i) + (A + (-b) • H) := by
    rw [heq]
    simp [Fin.sum_univ_add, Finset.smul_sum, mul_smul]
  rw [hsum]
  have hh : G + A - (t⁻¹ • (∑ i, c i • F i) + (A + (-b) • H)) =
      t⁻¹ • R + (-(t⁻¹*(1-t))) • D := by
    simp only [R, smul_sub, smul_add, ← mul_smul, inv_mul_cancel₀ ht.ne',
      inv_mul_cancel_left₀ ht.ne', one_smul, neg_smul]
    abel
  rw [hh, linearDegree hx C _ _ _ (realSmul hn.1 _) (realCartierOfFactorial hq _),
    degree_smul hx C hn.1, h0, hz]
  simp

end BCHM.Session4
end
end
