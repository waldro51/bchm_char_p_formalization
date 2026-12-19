module

public import BCHM.Session2.SectorGeneratedVary
import BCHM.Session2.Joint
import BCHM.Session2.WallStart
import BCHM.Session2.WallRecords
import BCHM.Session4.ExPullback
import BCHM.Session4.ExRationalLC
import BCHM.Numerical
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Twisting by the original frame preserves ampleness. On any axis
at or after the central ray the correction restricts to zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {w i : Fin m}


theorem inFrame (hy : IsNormal U.Y.S) (hl : OldFrame C U L)
    (ha : ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • polar F w U.E i + n • adjusted F w U.E (Fin.last m))) :
    ∃ N : ℕ, ∀ n ≥ N, Ample U.f.f (C.h • polar F w U.E i + n • (L + correction F w U.E)) := by
  rw [adjustedLast] at ha
  obtain ⟨N,hN⟩ := ha
  refine ⟨N,fun n hn => ?_⟩
  have rc := realCartierOfFactorial U.fac
  have hp : QPrincipal (U.total-L) :=
    ⟨1,image U D C.t,one_pos,by simpa [OldFrame] using hl⟩
  have hnf : Nef U.f.f (n • (L-U.total)) := by
    apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
    intro A hA
    have hL := WallStart.degreeOfPrincipal U.f hy U.fac hp A hA
    rw [Session4.degreeSub hy A (rc _) (rc _),sub_eq_zero] at hL
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hy A (rc _),
      Session4.degreeSub hy A (rc _) (rc _),hL,sub_self,mul_zero]
  have h := hnf.2 _ (hN n hn) 1 one_pos
  rw [one_smul] at h
  convert h using 1
  rw [smul_sub,smul_add,smul_add]
  abel

theorem restrictCorrection (hi : w.succ ≤ i.castSucc)
    (μ : Normalization (U.E i.castSucc) Z) :
    Restriction μ.ι (correction F w U.E) 0 := by
  obtain ⟨d,hd,hc⟩ := indexCorrection U w
  refine ⟨d,hd,hc,by simpa using cartierZero (X := Z),fun Q =>
    ⟨1,1,?_,⟨1,map_one _,by simp⟩,one_ne_zero,by simp [ord]⟩⟩
  have he : (U.E i.castSucc).val ⤳ μ.ι Q.val := by
    rw [← μ.generic]
    exact (genericPoint_specializes _).map μ.ι.continuous
  have hclosed : IsClosed (support (correction F w U.E)) :=
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  refine ⟨⟨_,hclosed.isOpen_compl⟩,
    disjointCorrection U hi he.mem_closure,one_ne_zero,fun P hP => ?_⟩
  have hv : correction F w U.E P = 0 := by
    by_contra hz
    exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hz,subset_closure rfl⟩)
  simp [hv,ord]

end BCHM.Comparison.Sector
end
