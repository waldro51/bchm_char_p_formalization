module

public import BCHM.Session2.PencilNumericalLine
public import BCHM.Session2.ResolutionPencilPole
import BCHM.Session2.Sections
import BCHM.Session4.ExPullback
import BCHM.Session4.ExDimension
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The two strict transforms are the pullbacks of the two boundary
fibres of the pencil up to positive multiplicities. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open Session1 Session4 PencilReturn
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

theorem axes {S A : Prime B.Y} (hsa : S ≠ A)
    (hμ : Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ)) :
    Pole (B.r.pull J.μ) (J.m • S.divisor) ∧
    Pole (B.r.pull J.μ)⁻¹ (J.l • A.divisor) := by
  have h : Pole (B.r.pull J.μ) (J.m • S.divisor) := by
    intro P
    rw [← hμ.2 P,Finsupp.sub_apply]
    by_cases he : S = P
    · subst P
      simp [Prime.divisor,Ne.symm hsa,nsmul_eq_mul]
    have hn : 0 ≤ J.l • A.divisor := smul_nonneg (Nat.zero_le _) (primeEffective _)
    have he' : (J.m • S.divisor) P = 0 := by simp [Prime.divisor,he]
    rw [he',sub_zero,max_eq_right (neg_nonpos.mpr (hn P))]
  exact ⟨h,by simpa using h.inverse hμ⟩

theorem axisDegree (hy : QFactorial B.Y) (hf : Small B.f)
    {M : Divisor B.Y} {n : ℕ} (hn : 0 < n) {z : B.V.F} (hz : z ≠ 0)
    (hr : ∀ x, Reg x z ∨ Reg x z⁻¹) (h : Pole (B.f.pull z) (n • M))
    (E : Curve B.Y) (hv : E.Vertical B.f.f) : degree E M = 0 := by
  obtain ⟨L,hl⟩ := poleExists hz
  have hL := realCartier (hl.generated B.gw.1 hz hr B.s.f).1
  obtain ⟨G,hG,_,hp⟩ := pullbackExists B.gw.1 B.gx.1 B.f L hL
  have he : G = n • M := by
    ext P
    let Q : Prime B.V := ⟨_,hf P⟩
    rw [hp Q P rfl,hl Q,h P,B.f.ord_pull B.gw.1 B.gx.1 P Q rfl]
  have hd := degreePullConstant B.f B.gw.1 B.gx.1 E hv hL hG
  rw [he,← Nat.cast_smul_eq_nsmul ℝ,degree_smul B.gx.1 E (realCartierOfFactorial hy _)] at hd
  exact (mul_eq_zero.mp hd).resolve_left (Nat.cast_pos.mpr hn).ne'

theorem coordinate (B : Pencil J) :
    B.f.pull (B.s.pull (D.f.pull.symm J.μ)) = B.r.pull J.μ := by
  rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
    ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]

theorem axisData (hy : QFactorial B.Y) (hf : Small B.f) {S A : Prime B.Y}
    (hsa : S ≠ A) (hμ : Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ)) :
    (∀ E : Curve B.Y, E.Vertical B.f.f → degree E S.divisor = 0) ∧
    (∀ E : Curve B.Y, E.Vertical B.f.f → degree E A.divisor = 0) ∧
    ∀ x ∈ S.locus, Reg (B.f.f x) (B.s.pull (D.f.pull.symm J.μ))⁻¹ := by
  obtain ⟨hs,ha⟩ := axes hsa hμ
  let z := B.s.pull (D.f.pull.symm J.μ)
  have hz : z ≠ 0 := (map_ne_zero _).mp (by rw [show z = _ from rfl,coordinate];exact hμ.1 :
    B.f.pull z ≠ 0)
  refine ⟨axisDegree hy hf J.pos.1 hz B.gw.2.1 (by rw [coordinate];exact hs),
    axisDegree hy hf J.pos.2 (inv_ne_zero hz) (fun x => by
      rw [inv_inv];exact (B.gw.2.1 x).symm) (by rw [map_inv₀,coordinate];exact ha),?_⟩
  intro x hx
  apply (B.gw.2.1 (B.f.f x)).resolve_left
  intro he
  obtain ⟨u,hu⟩ := he
  have hr : Reg x (B.r.pull J.μ) := by
    rw [← coordinate]
    exact ⟨_,(B.f.pull_stalk x u).trans (congrArg B.f.pull hu)⟩
  apply (hs.away B.gx.1 hμ.1 x).mp hr
  exact Set.mem_iUnion₂.mpr ⟨S,Finsupp.mem_support_iff.mpr (by
    simp [Prime.divisor,nsmul_eq_mul,J.pos.1.ne']),hx⟩

end BCHM.Comparison.PencilNumerical
end
