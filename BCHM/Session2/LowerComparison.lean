module
public import BCHM.Session2.LowerTrace
import BCHM.Divisors

/-! Lower inclusion for the shifted residue test. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

-- @supports cmp:ceiling cmp:comparison
-- @proof cmp:lower | 3611 | research
/-- A shifted trace test with strict margins gives a generated ideal twist
inside the restricted system in all sufficiently late degrees. Its ideal is
the unit ideal wherever the chosen local trace is onto. -/
theorem lowerComparison [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (V : Chart M D) (S : ShiftTest M)
    (C Ξ : Divisor M.T) (hm : StrictMargins V S C Ξ)
    (e : ℕ) (he : 0 < e) (hc : Cartier ((p^e-1) • (S.K.K+Ξ)))
    (ha : Approximable A V.r V.B V.H) :
    ∃ I : M.T.S.IdealSheafData,
      (∀ x, SurjectiveTrace S.K Ξ (p^e) x → x ∉ I.support) ∧
      ∃ i₀, ∀ i ≥ i₀, GeneratedProduct I (S.C i+C) ∧
        IdealSections I (S.C i+C) ⊆ M.system S.J.J (S.m i) := by
  obtain ⟨hC,hΞ,hpos,P,P',R,H,hP,hP',hR,hH,hr,hs⟩ := hm
  have := A.affine
  have := A.finite
  have hu := isAffine_of_isAffineHom A.base
  have ht : Cartier ((1 - ((p^e : ℕ) : ℝ)) • (S.K.K + Ξ)) := by
    have hp' : 1 ≤ p^e := pow_pos hp.pos _
    have heq : (1 - ((p^e : ℕ) : ℝ)) • (S.K.K + Ξ) =
        (-1 : ℤ) • ((p^e-1) • (S.K.K + Ξ)) := by
      rw [neg_one_zsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub hp',Nat.cast_one,
        ← neg_smul,neg_sub]
    rw [heq]
    exact cartierInt hc _
  obtain ⟨I,hI,hg⟩ := uniformTrace hp he _ M.τ.projective hu M.normal S.K Ξ hpos hΞ ht
  obtain ⟨m,hm⟩ := hg (fun i => S.C i+C) (fun i => cartierAdd (S.cartier i) hC) (S.growth hC)
  obtain ⟨η,c,N,hη,hc',hN⟩ := S.late V (P' := P') hr fun Q hQ => hs Q
    (hQ.imp_right fun h => h.imp_right Or.inl)
  refine ⟨I,hI,max m N,fun i hi => ?_⟩
  obtain ⟨hb,E,he',h⟩ := hN i (le_of_max_le_right hi)
  obtain ⟨hgen,hsec⟩ := hm i (le_of_max_le_left hi)
  exact ⟨hgen,fun f hf => S.includeSection hp he V ha hC hP hP' hR hH hr
    (fun Q hQ => hs Q (.inr (.inr (.inr hQ)))) hη hb hc' he' h f (fun j => hsec j f hf)⟩

end BCHM.Comparison
end
