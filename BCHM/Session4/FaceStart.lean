module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceFactor
public import BCHM.Session4.Reserve
public import BCHM.Session4.Factor
public import BCHM.Session4.Mobile
public import BCHM.Session4.QuotientFrame
import BCHM.Session5.Relative
import BCHM.Session5.Vertices
import BCHM.Session5.MovNef
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
  {π : X.S ⟶ U.S} {K Δ M C : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- The upper bound is chosen in the original ample class, before the
representative is diluted. The same bound works for the new pair. -/
theorem firstModel (hp : p.Prime) (hd : InScope p X) (hfac : QFactorial X)
    (h : FaceConditions π K Δ M C) (ha : HasAmplePart π Δ) :
    ∃ (S : FaceModel U) (u : ℝ), InScope p S.s.X ∧ topologicalKrullDim S.s.X.S = topologicalKrullDim X.S ∧ 0 < u ∧
      Ample S.s.π S.s.C ∧ (∃ δ : ℝ, 0 < δ ∧ δ • S.s.C ≤ Fraction S.s.B) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ u → Dlt S.s.K (S.s.B+t • S.s.C)) ∧
      NefOnZero S.s.π S.M (S.s.D+u • S.s.C) ∧
      (SemiampleQ S.s.π S.M ↔ SemiampleQ π M) := by
  obtain ⟨hπ,hpair,hr,hfl,hm,hn,hc,hce,hcs,hq,hgen⟩ := h
  obtain ⟨A,hA,ha,hpos,hsmall⟩ := ha
  have hx := hpair.1.2.1.1
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ hx A (K+Δ) ha hpair.1.2.1.2.2
  obtain ⟨n,hn'⟩ := exists_nat_gt ε⁻¹
  have hnR : 0 < (n : ℝ) := (inv_pos.mpr hε).trans hn'
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hnR
  have hsmall' : |(n : ℝ)⁻¹| < ε := by
    rw [abs_of_pos (inv_pos.mpr hnR)]
    exact (inv_lt_comm₀ hnR hε).mpr hn'
  have hupper : Ample π (K+Δ+(n : ℝ) • A) := by
    simpa only [smul_add,smul_smul,mul_inv_cancel₀ hnR.ne',one_smul,add_comm] using
      ampleScale (hopen _ hsmall') hnR
  obtain ⟨B,H,hB,hlin,hH,hqc,he,hamp,hhalf,hfamily⟩ :=
    reserveWithClass hp hπ hpair hr A hA ha hpos hsmall n hnQ
  have hdlt (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ (n : ℝ)) : Dlt K (B+t • H) :=
    (hfamily t ht (by simpa using hle)).1
  have hb : Dlt K B := by simpa using hdlt 0 le_rfl hnR.le
  have hf : Floor B = Floor Δ := by
    simpa using (hfamily 0 le_rfl (by positivity)).2
  have hsupport (D : Divisor X) : support (Floor D) = FloorLocus D := by
    ext x
    simp [support,FloorLocus,Finsupp.mem_support_iff,Floor]
  have heq : FloorLocus B = FloorLocus Δ := by rw [← hsupport,← hsupport,hf]
  have hK := ratOfCanonical hpair.1.2.1.2.1
  have hKB := (RelLinEq.refl π K).add hlin
  have hcond : FaceConditions π K B M C := by
    refine ⟨hπ,hb,hB,by rwa [hf],hm,hn,hc,hce,by rwa [heq],?_,by rwa [heq]⟩
    exact (qRelOfReal (ratAdd hK hB) (ratAdd hK hr) hKB).compose hq
  let s : Stage U := ⟨X,π,hπ,hfac,K,B,H,hb⟩
  let S : FaceModel U := ⟨s,M,C,hcond,hqc,he⟩
  have hfrac : Fraction B = B - Floor B := by
    ext Q
    by_cases h : B Q = 1 <;> simp [Fraction,Floor,h]
  refine ⟨S,n,hd,rfl,hnR,hamp,⟨1/2,by norm_num,?_⟩,hdlt,?_,Iff.rfl⟩
  · change (1/2 : ℝ) • H ≤ Fraction B
    rwa [hfrac]
  · have hu := ampleOfRealEquivalent hx hπ (realCartierOfFactorial hfac _)
      hupper (hKB.add (hH.smul (n : ℝ)))
    have hv := nefOfAmple hu
    exact fun _ hα _ => cone_nonneg hv.1 ((nefCurveCriterion π hπ hx _ hv.1).mp hv) hα

end BCHM.BPF.Face
end
