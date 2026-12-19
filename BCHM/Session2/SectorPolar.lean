module

public import BCHM.Session2.SectorTest
public import BCHM.Session2.WallCoefficients
public import BCHM.Session2.WallAffine
import BCHM.Session2.FinalFan

/-! The correction has support strictly before the preceding ray.
It neither changes the affine chart nor the unit coefficient on the
immediate predecessor of the current ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m}
  {w i : Fin m}

def padding (F : Fan m) (w i : Fin m) : ℕ :=
  ∑ j : Fin (m+1), if j = 0 ∨ j = Fin.last m then 0
    else if j ≤ i.castSucc then factor F w j else 0

theorem polar_eq (E : Fin (m+1) → Prime X) :
    polar F w E i = wall F E i + padding F w i • left F E w.castSucc := by
  rw [polar,wall,padding,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold part
  split
  · simp
  split
  · rfl
  simp

variable (T : FanModel F W)

theorem polarRational (w i : Fin m) : RationalDiv (polar F w T.E i) := by
  intro P
  obtain ⟨a,ha⟩ := FinalFan.wallRational T i P
  choose b hb using fun j => primeIntegral (T.E j) P
  refine ⟨a + (padding F w i : ℚ) *
    ∑ j, if j < w.castSucc then (det (F.v j) (F.v w.castSucc) : ℚ) * b j else 0,?_⟩
  simp [polar_eq,left,Finsupp.finsetSum_apply,apply_ite (fun D : Divisor T.Y => D P),
    nsmul_eq_mul,zsmul_eq_mul,ha,hb,apply_ite (fun x : ℚ => (x : ℝ))]

theorem wall_le (w i : Fin m) : wall F T.E i ≤ polar F w T.E i := by
  rw [polar_eq]
  exact le_add_of_nonneg_right (nsmul_nonneg (FanBase.left_eff _ _ _) _)

theorem polarOff (w i : Fin m) {P : Prime T.Y} (h : P ∉ Set.range T.E) :
    polar F w T.E i P = 0 := by
  have ht (l) : T.E l ≠ P := fun he => h ⟨l,he⟩
  rw [polar_eq,Finsupp.add_apply,wallOff _ _ _ h,zero_add,Finsupp.smul_apply,
    left,Finsupp.finsetSum_apply,Finset.sum_eq_zero,smul_zero]
  intro j _
  split <;> simp [Prime.divisor,ht]

theorem polarAt (i : Fin m) {l : Fin (m+1)} (hl : w.castSucc ≤ l) :
    polar F w T.E i (T.E l) = wall F T.E i (T.E l) := by
  rw [polar_eq,Finsupp.add_apply,Finsupp.smul_apply,leftAt,if_neg hl.not_gt,smul_zero,add_zero]

theorem polarSupport [IsAlgClosed k] (hi : w.succ ≤ i.castSucc) :
    support (polar F w T.E i) = support (wall F T.E i) := by
  have hw : w.castSucc < w.succ := Fin.castSucc_lt_succ
  ext x
  constructor
  · intro hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    have hz := Finsupp.mem_support_iff.mp hP
    obtain ⟨l,rfl⟩ := of_not_not (fun he => hz (polarOff T w i he))
    by_cases hl : w.castSucc ≤ l
    · rw [polarAt T i hl] at hz
      exact Set.mem_iUnion₂.mpr ⟨_,Finsupp.mem_support_iff.mpr hz,hx⟩
    exact (support_iff x).mpr ⟨l,.inl ((lt_of_not_ge hl).trans (hw.trans_le hi)),hx⟩
  intro hx
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  have hp := lt_of_le_of_ne (effective T i P) (Finsupp.mem_support_iff.mp hP).symm
  exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (hp.trans_le (wall_le T w i P)).ne',hx⟩

end BCHM.Comparison.Sector
end
