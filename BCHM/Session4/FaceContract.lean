module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceInputs
public import BCHM.Session4.FaceRestart
public import BCHM.Session4.FaceProgram
public import BCHM.Session4.FaceImage
public import BCHM.Session4.DirFibreDimension
import BCHM.Session4.ExPullback

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
  {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem Bare.generated (hp : p.Prime) {d : ℕ} (I : Inputs p k d) {S : FaceModel U} {v : ℝ}
    (w : Bare S v) (hd : InScope p S.s.X) (hlt : topologicalKrullDim S.s.X.S < d) :
    SemiOn w.t.π w.M (FloorLocus w.t.B) := by
  obtain ⟨_,_,hr,hfloor,_,_,_,_,_,_,hgen⟩ := S.valid
  obtain ⟨P,_,hf,hg⟩ := w.weight
  have hc := I.connected hd hlt w.contraction.1 S.s.pair hr hfloor w.signs.1
  have hclosed : IsClosed (FloorLocus w.t.B) := w.locus ▸ isClosedDivisorSupport w.C
  rw [← w.«over».1] at hgen
  rw [← w.«over».2]
  exact semiOnAcross hp S.s.pair.1.2.1.1 w.contraction.1.2.1 w.q w.proj w.f.f w.g.f
    w.contraction.1 w.contraction.2.1 hf hg _ _ hclosed w.floorImage hc hgen

/-- Contract the negative ray at the rational wall, retaining a common
pullback of the weight and the zero-face upper bound. -/
theorem contractStep (hp : p.Prime) {d : ℕ} (I : Inputs p k d) (A : State p U)
    (hI : Restart A.S.s 0 ∧ topologicalKrullDim A.S.s.X.S < d) (v : ℚ) (C : Curve A.S.s.X) (hv : 0 < v)
    (hr : Ray A.S.s.π C) (hz : degree C A.S.M = 0) (hn : degree C A.S.s.D < 0)
    (hw : degree C (A.S.s.D + (v : ℝ) • A.S.s.C) = 0)
    (hu : NefOnZero A.S.s.π A.S.M (A.S.s.D + (v : ℝ) • A.S.s.C)) :
    Mori A.S ∨ ∃ B : State p U,
      (Restart B.S.s 0 ∧ topologicalKrullDim B.S.s.X.S < d) ∧ B.upper = (v : ℝ) ∧
      Nonempty (FaceStep A.S B.S v) := by
  let s := A.S.s
  have hneg : C.cls (s.K+s.B) < 0 := by
    rw [Curve.cls,if_pos s.pair.1.2.1.2.2]
    exact hn
  obtain ⟨Z,f,⟨hc,hrank,⟨q,hq,he⟩,_⟩,ha,hd⟩ :=
    I.contract A.dim hI.2 s.proj s.K s.B s.pair s.fac C.cls hr.2 hneg
  have desc (D : Divisor s.X) (hd' : degree C D = 0) : BCHM.Descent f D := by
    have hD := realCartierOfFactorial s.fac D
    exact hd D hD (by rw [Curve.cls,if_pos hD,hd'])
  have hm := desc A.S.M hz
  rcases lt_or_ge (topologicalKrullDim Z.S) (topologicalKrullDim s.X.S) with hdim|hdim
  · left
    obtain ⟨m,H,hm',hH⟩ := hm.2 A.S.valid.2.2.2.2.1
    let P := (m : ℝ)⁻¹ • H
    have hP : m • P = H := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm'.ne') _
    exact ⟨Z,f,q,P,hc,hq,he,hrank,hdim,ha,⟨m,hm',by rw [hP]; exact hH.1⟩,
      QPull.ofExact hm' (by rw [hP]; exact hH)⟩
  right
  obtain ⟨a,rfl⟩ := Scaling.dimension_alternative hc s.pair.1.2.1.1 hdim
  obtain ⟨w⟩ := bareStep A.S hu a hc hrank q hq he ha
    (fun hs => I.flip A.dim hI.2 a hc hs hrank s.fac s.K s.B s.pair ha)
    (I.factorial A.dim hI.2 s.K s.B s.pair s.fac a hc hrank ha) (desc _ hw) hm
  obtain ⟨T,⟨wall⟩,hT,hEq⟩ := w.step hu (w.generated hp I A.dim hI.2)
  refine ⟨⟨T,v,Rat.cast_pos.mpr hv,range wall A.dim,hT⟩,?_,rfl,⟨wall⟩⟩
  constructor
  · change Restart T.s 0
    rw [hEq]
    exact w.restart hI.1
  · change topologicalKrullDim T.s.X.S < d
    rw [dimensionOfModification wall.g,← dimensionOfModification wall.f]
    exact hI.2

end BCHM.BPF.Face
end
