module

public import BCHM.Session1.CriticalLength
public import BCHM.Session1.SystemsThresholdFloor
import BCHM.Session4.ExFloorThreshold
import BCHM.Session4.ExDimension
import BCHM.Session5.Ample

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.OrdinaryMarks
open Graphs Session4
variable {p : ℕ}
open ExceptionalSteps

/-- A failure of the marked floor conclusion produces a first scaling
threshold in dimension p. The extremal ray has a rational generator
whose length is bounded by twice the dimension of the floor. -/
theorem FloorFailure.firstRay (hp : p.Prime) (h5 : 5 < p) (h : FloorFailure.{u} p) :
    ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
      (X : Variety k) (K B : Divisor X),
      topologicalKrullDim X.S = p ∧ LC K B ∧ RationalDiv B ∧
      (∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B),
        ¬ Nef a.f (R.L+R.G) ∧ ∃ E, Exceptional a E ∧ 0 < R.error E) ∧
      ∃ (T : Variety k) (a : Modification T X) (R : FullFloor a K B)
        (C G : Divisor T) (δ u : ℝ) (α : CurveClass T) (Z : Curve T),
        0 < δ ∧ 0 < u ∧ 0 ≤ C ∧ G = R.G+δ • C ∧ δ • C ≤ Fraction G ∧
        Dlt R.L G ∧ AmpleFraction a.f G ∧
        IsLeast {t : ℝ | 0 ≤ t ∧ Nef a.f (R.L+G+t • C)} u ∧
        Extremal a.f α ∧ α (R.L+G) < 0 ∧ α (R.L+G+u • C) = 0 ∧ SeesFloor G α ∧
        Z.Vertical a.f ∧ Z.Rational ∧ OnRay α Z.cls ∧
          0 < -degree Z (R.L+G) ∧ -degree Z (R.L+G) ≤ 2*((p:ℝ)-1) := by
  obtain ⟨k,hk,ha,hchar,X,K,B,_,hd,hb,hr,_,_,_,_,_,_,hn⟩ := h.noCrepantModel hp
  refine ⟨k,hk,ha,hchar,X,K,B,hd,hb,hr,hn,?_⟩
  obtain ⟨T,a,R,J,hJ,hJe,hJa,hJx,_,_⟩ :=
    initialFullFloor hp hb.2.1 ⟨hb.1,hb.2.bound⟩ hr
  obtain ⟨P,_,hP⟩ := (hn T a R).2
  obtain ⟨C,m,δ,v,_,hδ,hv,hC,_,hU,hN,hF,_,hT⟩ :=
    preparePositiveFloorScaling hp hb.2.1 R J hJ hJe hJa hJx ⟨P,hP⟩
  let G := R.G+(δ:ℝ) • C
  have hδ' : (0:ℝ) < δ := Rat.cast_pos.mpr hδ
  have hv' : (δ:ℝ) < v := Rat.cast_lt.mpr hv
  obtain ⟨hg,haG⟩ := hT δ ⟨le_rfl,hv'.le⟩
  have hu := Session5.nefOfAmple hU
  have hn' : Nef a.f (R.L+G+((v:ℝ)-(δ:ℝ)) • C) := by
    unfold G
    rw [add_assoc,add_assoc,← add_smul,add_sub_cancel]
    rwa [← add_assoc]
  have ht : topologicalKrullDim T.S = p := (dimensionOfModification a).trans hd
  have hf (Q : Prime T) (hQ : R.G Q = 1) : G Q = 1 := by
    apply (hg.1.2.bound Q).antisymm
    exact hQ.ge.trans ((le_add_of_nonneg_right (a := R.G) (smul_nonneg hδ'.le hC)) Q)
  have hsees : ∀ α, Extremal a.f α → α (R.L+G) < 0 → SeesFloor G α := by
    intro α hα hneg
    exact shiftedFloorRay hb.2.1 (.inr hb) R C hδ'.le hv' hu hf α hα
      (by simpa only [G,add_assoc] using hneg)
  obtain ⟨u,α,hpos,_,hle,he,hneg,hw⟩ :=
    floorScalingThresholdOfLengths (n := p) hp a.projective R.fac R.L G C
      (sub_pos.mpr hv') hg hC ⟨δ,hδ',hF⟩ hn' (by simpa only [G,add_assoc] using hN)
      hsees (fun E hE => criticalLength hp h5 le_rfl ht R.fac a.f a.projective R.L E hE)
  have hα := hsees α he hneg
  obtain ⟨Z,hZ⟩ := criticalLength hp h5 le_rfl ht R.fac a.f a.projective R.L G hg α he hα hneg
  exact ⟨T,a,R,C,G,δ,u,α,Z,hδ',hpos,hC,rfl,hF,hg,haG,hle,he,hneg,hw,hα,hZ⟩

end BCHM.Bounded.OrdinaryMarks
end
