module

public import BCHM.Session1.BaseEquations
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem nonnegNear (a : Modification Y X) (hx : IsNormal X.S) {P : Prime Y}
    {D : Divisor X} {d : ℝ} (h : PullbackCoeff a D P d) (V : X.S.Opens)
    (hv : a.f P.val ∈ V) (hn : ∀ Q : Prime X, Q.val ∈ V → 0 ≤ D Q) : 0 ≤ d := by
  obtain ⟨W,r,c,f,hw,hf,he,hd⟩ := h
  have h' : PullbackCoeff a (D ⊔ 0) P d := by
    refine ⟨V ⊓ W,r,c,f,⟨hv,hw⟩,hf,fun Q hQ => ?_,hd⟩
    rw [Finsupp.sup_apply,Finsupp.zero_apply,sup_eq_left.mpr (hn Q hQ.1),he Q hQ.2]
  exact h'.nonneg hx le_sup_right

/-- Choose local generating sections for an ample real combination. Their
principal corrections can be written in the function field downstairs. -/
private theorem localSections (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (P : Prime Y) (V : X.S.affineOpens) (hv : a.f P.val ∈ V.val)
    {A : Divisor Y} (ha : Ample a.f A) :
    ∃ D : Divisor X, PullbackCoeff a D P (-(A P)) ∧
      ∀ (Q : Prime X) (E : Prime Y), Q.val ∈ V.val → a.f E.val = Q.val → 0 ≤ D Q + A E := by
  obtain ⟨n,c,H,hH,rfl⟩ := ha
  choose m f W hm hs hw _ hgen using fun i => (hH i).2.2 V _ hv
  have hg (i) := ((hgen i _).mp (hw i)).2
  let t (i) := a.pull.symm (f i)
  have ht (i) : t i ≠ 0 := (map_ne_zero_iff _ a.pull.symm.injective).mpr (hg i).1
  choose F hF _ using fun i => principalExists (t i) (ht i)
  let b (i) := c i / (m i : ℝ)
  have hmi (i) : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
  have he (i) : b i * (m i : ℝ) = c i := div_mul_cancel₀ _ (hmi i).ne'
  refine ⟨∑ i, b i • F i, ⟨⊤,n+1,b,t,trivial,ht,fun Q _ => ?_,?_⟩, fun Q E hQ hE => ?_⟩
  · simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,fun i => (hF i).2 Q]
  · rw [Finsupp.finsetSum_apply,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨_,U,hU,h⟩ := hg i
    rw [Finsupp.smul_apply,smul_eq_mul,show a.pull (t i) = f i from a.pull.apply_symm_apply _,
      eq_neg_of_add_eq_zero_left (h P hU),mul_neg,← mul_assoc,he]
  · rw [Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have h' := (unroundedSectionTest _ _ _ _ (hg i).1).mp (hs i) E
      (show a.f E.val ∈ V.val by rwa [hE])
    have hb := mul_nonneg (div_nonneg (hH i).1.le (hmi i).le) h'
    change 0 ≤ b i * _ at hb
    rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,(hF i).2,
      ← a.ord_pull hx hy E Q hE,show a.pull (t i) = f i from a.pull.apply_symm_apply _]
    rwa [mul_add,← mul_assoc _ _ (H i E),he] at hb

/-- Negativity over an arbitrary field. Dominate the pushforward of a fixed
polarization by a Cartier divisor downstairs. Each ample perturbation has
a local generator, which gives an upper bound tending to zero. -/
theorem nefNonpositive (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {G : Divisor Y} (hn : Nef a.f G)
    (hg : ∀ (Q : Prime X) (E : Prime Y), a.f E.val = Q.val → G E ≤ 0) :
    G ≤ 0 := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hy a.projective
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hx hy H
  obtain ⟨M,hM,hle⟩ := dominate_vertical hx (𝟙 X.S) (-J)
    (fun Q _ => prime_non_dominant hx (Modification.identity X) Q)
  obtain ⟨N,hN,_,_⟩ := pullbackExists hx hy a M (realCartier hM.1)
  intro P
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (show a.f P.val ∈ (⊤ : X.S.Opens) from trivial)
  have bound (ε : ℝ) (hε : 0 < ε) : G P ≤ ε * (N P - H P) := by
    obtain ⟨D,hD,hd⟩ := localSections a hx hy P ⟨V,hV⟩ hv
      (hn.2 _ (ampleOfCartier hH) ε hε)
    have h := nonnegNear a hx (hD.add_smul (hN P) ε) V hv (fun Q hQ => by
      obtain ⟨E,hE⟩ := (a.primeOver hx Q).exists
      have hq := hd Q E hQ hE
      have hl := hle Q
      simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.zero_apply,Finsupp.neg_apply,
        smul_eq_mul,hJ Q E hE] at hq hl ⊢
      linarith [hg Q E hE,mul_nonneg hε.le hl])
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
    linarith
  change G P ≤ 0
  by_contra! hp
  rcases le_or_gt (N P - H P) 0 with h | h
  · exact hp.not_ge ((bound 1 one_pos).trans (by simpa using h))
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos hp h)
  exact (bound ε hε).not_gt ((lt_div_iff₀ h).mp he)

end BCHM.Session4
end
end
