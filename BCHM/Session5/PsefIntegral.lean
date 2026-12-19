module

public import BCHM.Session5.PsefCharts
public import BCHM.Session5.BigBase
public import BCHM.FixedParts
import BCHM.Session1.RealDegree
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Abel

/-! Descending effective perturbations of actual Cartier pullbacks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X U Z : Variety k}
variable {g : X.S ⟶ Z.S} {ζ : Z.S ⟶ U.S}

/-- A single twist on the base works for all integral line bundles.
The original pullback may be in any rational frame. -/
structure SectionBound (g : X.S ⟶ Z.S) where
  A : Divisor X
  G : Divisor Z
  source : BB.AffineSystem A
  target : Cartier G
  positive : 0 ≤ G
  N : ℕ
  descend : ∀ {M : Divisor Z} {D : Divisor X}, RestrictsCartier g M D →
    ∀ d ≥ N, 0 ≤ D + d • A → ∃ b : Z.F, b ≠ 0 ∧ IsSection (M + d • G) ⊤ 1 b

theorem sectionBoundExists (hx : IsNormal X.S) (hg : Contraction g) :
    Nonempty (SectionBound g) := by
  have hs := hg.2.2.1
  have hz := hg.2.1
  obtain ⟨φ,hφ,h⟩ := surjectiveFieldMap hs
  letI := φ.toAlgebra
  obtain ⟨A,n,s,hA,hc⟩ := Standard.chartsExist hx hg.1 h
  obtain ⟨H,hH⟩ := Standard.affineSystemExists hz
  have hwt : Standard.Weights n := by
    intro a e f he hf hlt
    obtain ⟨j,hj,hle⟩ := hlt
    exact lexWeights a e f he hf j hj hle
  obtain ⟨_,N,G,_,hG,hpos,_,hex⟩ := Standard.relativeTwist (f := g)
    h hφ hg.1 hs hx hz hc hH hwt
  refine ⟨A,G,hA,hG,hpos,N,?_⟩
  intro M D hp d hd hD
  obtain ⟨L,_,hl⟩ := properCartierExists hs hz hp.1
  have hh : RestrictsCartier g 0 (D-L) := by
    simpa only [← sub_eq_add_neg,sub_self] using
      restrict_add hp (restrict_neg (properRestricts hs hz hl hp.1))
  obtain ⟨f,hf⟩ := restrict_principal hz hh
  have hsec : IsSection (L+d • A) ⊤ 1 f := by
    refine (unroundedSectionTest _ _ _ _ hf.1).mpr fun P _ => ?_
    have e := hf.2 P
    have he : 0 ≤ (D+d • A) P := hD P
    rw [Finsupp.sub_apply] at e
    rw [Finsupp.add_apply] at he
    rw [Nat.cast_one,one_mul,Finsupp.add_apply,← e,← add_assoc,sub_add_cancel]
    exact he
  obtain ⟨m,u,b,v,hb,he⟩ := hex M L hp.1 hl d hd f hsec
  by_contra hn
  apply hf.1
  rw [he]
  apply Finset.sum_eq_zero
  intro i _
  have h0 : b i = 0 := by_contra fun h => hn ⟨b i,h,(hb i).2.1⟩
  rw [← (hφ _ _).mp (hb i).2.2,h0,map_zero,zero_mul]

theorem SectionBound.integer (B : SectionBound g) {M : Divisor Z} {D : Divisor X}
    (h : RestrictsCartier g M D) {d : ℕ} (hd : B.N ≤ d)
    (hD : 0 ≤ D + d • B.A) : EffectiveOver ζ (M+d • B.G) := by
  obtain ⟨f,hf,he⟩ := B.descend h d hd hD
  obtain ⟨P,hP,_⟩ := principalExists f hf
  refine ⟨P+(M+d • B.G),?_,(RelLinEq.ofTwist (Session5.principalTwist hP ζ)).symm.congrDiff ?_⟩
  · intro Q
    rw [Finsupp.add_apply,hP.2]
    simpa only [Finsupp.zero_apply,Nat.cast_one,one_mul] using
      (unroundedSectionTest _ _ _ _ hf).mp he Q trivial
  · abel

theorem effectiveShrink {D : Divisor Z} {m : ℕ}
    (h : EffectiveOver ζ (m • D)) (hm : 0 < m) : EffectiveOver ζ D := by
  obtain ⟨G,hG,h⟩ := h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have e := h.smul (m : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm'.ne'] at e
  exact ⟨_,smul_nonneg (inv_nonneg.mpr hm'.le) hG,e⟩

theorem SectionBound.rational (B : SectionBound g) {n : ℕ} {M : Fin n → Divisor Z}
    {D : Fin n → Divisor X} (h : ∀ i, RestrictsCartier g (M i) (D i))
    {c : Fin n → ℝ} (hc : ∀ i, ∃ q : ℚ, c i = q)
    (he : 0 ≤ (∑ i, c i • D i) + B.A) : EffectiveOver ζ ((∑ i, c i • M i) + B.G) := by
  choose q hq using hc
  let m := (B.N+1) * ∏ i, (q i).den
  have hm : 0 < m := Nat.mul_pos (Nat.succ_pos _)
    (Finset.prod_pos fun i _ => (q i).den_pos)
  have hn : B.N ≤ m := (Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => (q i).den_pos))
  have clear (i) : ∃ z : ℤ, (m : ℝ) * c i = z := by
    have hd : (q i).den ∣ m := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    obtain ⟨b,hb⟩ := hd
    refine ⟨(b : ℤ)*(q i).num,?_⟩
    have e : (m : ℚ) * q i = ((b : ℤ)*(q i).num : ℤ) := by
      rw [hb,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (b : ℚ),mul_assoc,
        Rat.den_mul_eq_num]
    rw [hq]
    exact_mod_cast e
  choose z hz using clear
  have eq {Y : Variety k} (A : Fin n → Divisor Y) :
      m • (∑ i, c i • A i) = ∑ i, z i • A i := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,hz,Int.cast_smul_eq_zsmul]
  apply effectiveShrink (m := m) _ hm
  rw [smul_add,eq]
  apply B.integer (restrict_sum Finset.univ (fun i => z i • M i) (fun i => z i • D i)
    (fun i => restrict_int (h i) (z i))) hn
  rw [← eq D]
  simpa only [smul_add] using smul_nonneg (Nat.zero_le m) he

end BCHM.NV
end
