module

public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageSmall
public import BCHM.Session4.ExPullback
import BCHM.Session1.FrameRelations
import BCHM.Session1.Linear
import BCHM.Session5.Principal
import BCHM.Session5.DesGenerated
import BCHM.Session5.DesFreePull
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
  {D : Divisor X} {G : Divisor Y}

private theorem multipleIff {n : ℕ} (hn : 0 < n) :
    SemiampleQ π (n • D) ↔ SemiampleQ π D := by
  constructor
  · rintro ⟨m,hm,hg⟩
    exact ⟨m*n,Nat.mul_pos hm hn,by rwa [mul_smul]⟩
  · rintro ⟨m,hm,hg⟩
    exact ⟨m,hm,by rw [smul_comm]; exact NV.generatedNat hg _⟩

private theorem differenceIff {E : Divisor X} (hx : IsNormal X.S)
    (ht : BaseTwist π (D-E)) : SemiampleQ π D ↔ SemiampleQ π E := by
  obtain ⟨ha,hb⟩ := NV.generatedTwist hx ht
  constructor
  · rintro ⟨n,hn,h⟩
    refine ⟨n,hn,?_⟩
    simpa only [← smul_add,show D + -(D-E) = E by abel] using
      NV.generatedAdd h (NV.generatedNat hb n)
  · rintro ⟨n,hn,h⟩
    refine ⟨n,hn,?_⟩
    simpa only [← smul_add,sub_add_cancel] using NV.generatedAdd (NV.generatedNat ha n) h

/-- Even on a nonaffine base, a modification preserves and reflects
semiampleness for a rational pullback. Account for both changes of frame. -/
theorem QPull.birationalIff (a : Modification Y X) (hx : IsNormal X.S)
    (hy : IsNormal Y.S) (h : QPull a.f G D) :
    SemiampleQ (a.f ≫ π) G ↔ SemiampleQ π D := by
  obtain ⟨n,N,hn,hr,r,rh⟩ := h
  obtain ⟨J,hJ,_⟩ := pullbackExists hx hy a _ (realCartier hr.1)
  have hJ' := restrictsCartierOfPull a hx hy hr.1 hJ
  have hdiff := restrict_add hr (restrict_neg hJ')
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hdiff
  obtain ⟨t,ht⟩ := restrict_principal hx hdiff
  rw [← multipleIff (D := G) hn,← multipleIff (D := D) hn,
    differenceIff hy (Session5.principalTwist rh _),
    differenceIff hy (Session5.principalTwist ht _)]
  refine ⟨semiampleOfPull a hx hy ⟨1,one_pos,by simpa using hr.1⟩ hJ,?_⟩
  rintro ⟨m,hm,hg⟩
  refine ⟨m,hm,NV.generatedPull a hx hy hg ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hJ (m : ℝ)

theorem FaceStep.semiIff {S T : FaceModel U} {u : ℝ} (w : FaceStep S T u) :
    SemiampleQ S.s.π S.M ↔ SemiampleQ T.s.π T.M := by
  obtain ⟨P,_,hf,hg⟩ := w.weight
  rw [← w.«over».1,← w.«over».2]
  have hz := w.contraction.1.2.1
  exact (QPull.birationalIff w.f hz S.s.pair.1.2.1.1 hf).trans
    (QPull.birationalIff w.g hz T.s.pair.1.2.1.1 hg).symm

end BCHM.BPF
end
