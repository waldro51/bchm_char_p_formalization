module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExDimension
public import BCHM.Session4.Margin
public import BCHM.Session4.FanoSpan
public import BCHM.Session5.MovContractions
public import BCHM.BasePointFreeStages
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K B L : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- Reduce the margin problem on a contraction with affine target to a
factorial model and an integral multiple of the weight. Bigness of the
weight, when available, persists through both operations. -/
theorem reduceAffineMarginBounded (hp : p.Prime) (hd : InScope p X)
    (h : Margin π K B L) (hc : Contraction π) (hu : IsAffine U.S) :
    ∃ (Z : Variety k) (v : Z.S ⟶ U.S) (K' B' N : Divisor Z),
      InScope p Z ∧ topologicalKrullDim Z.S ≤ topologicalKrullDim X.S ∧
      ReducedSetting v K' B' N ∧ (Big π L → Big v N) ∧
      (SemiampleQ v N → SemiampleQ π L) := by
  obtain ⟨Z,a,G,D,M,hfac,_,_,_,_,hpM,hM,hdown⟩ := smallPull hp hd hc.1 h
  have hx := h.1.1.1
  have hz := hM.1.1.1
  have hproj := NV.contractionComp (NV.contractionOfModification a hx) hc
  obtain ⟨D',m,hm,hr,hk,ha⟩ := makeMargin hp hproj.1 hfac hM
  have hn := hM.2.2.1
  have hq : QCartier (m • M) := by
    apply Session5.qcOfRat hfac
    intro P
    obtain ⟨q,hq⟩ := Session5.ratOfQC hM.2.1 P
    exact ⟨m*q,by rw [Finsupp.smul_apply,nsmul_eq_mul,hq,Rat.cast_mul,Rat.cast_natCast]⟩
  have hnef : Nef (a.f ≫ π) (m • M) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine (nefCurveCriterion _ hproj.1 hz _ (realSmul hn.1 _)).mpr fun C hv => ?_
    rw [degree_smul hz C hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ hproj.1 hz M hn.1).mp hn C hv)
  refine ⟨Z,_,G,D',m • M,⟨hd.1, (dimensionOfModification a).trans_lt hd.2⟩,
    (dimensionOfModification a).le,
    ⟨hu,hproj,hfac,hk,hr,hq,hnef,ha⟩,?_,?_⟩
  · intro hb
    obtain ⟨A,hA,hle⟩ :=
      (birationalPositivity π hc.1 hx a hz _ _ h.2.2.1.1 hpM).1.mp hb
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ⟨_,Session5.scaleAmple hA (Nat.cast_pos.mpr hm),smul_le_smul_of_nonneg_left hle
      (Nat.cast_nonneg _)⟩
  · rintro ⟨r,hr,he⟩
    exact hdown ⟨r*m,Nat.mul_pos hr hm,by rwa [mul_smul]⟩

theorem reduceAffineMargin (hp : p.Prime) (hd : InScope p X)
    (h : Margin π K B L) (hc : Contraction π) (hu : IsAffine U.S) :
    ∃ (Z : Variety k) (v : Z.S ⟶ U.S) (K' B' N : Divisor Z),
      InScope p Z ∧ ReducedSetting v K' B' N ∧ (Big π L → Big v N) ∧
      (SemiampleQ v N → SemiampleQ π L) := by
  obtain ⟨Z,v,G,D,N,hd',_,hr,hb,hs⟩ := reduceAffineMarginBounded hp hd h hc hu
  exact ⟨Z,v,G,D,N,hd',hr,hb,hs⟩

end BCHM.Session4
end
end
