module

public import BCHM.Session5.WitnessSeries
import BCHM.FixedParts
import BCHM.Session5.IdealComparison
import BCHM.Session5.MovConvergence
import BCHM.Session5.PartsComparison
import BCHM.Session5.PsefCharts
import BCHM.Session1.BBVeryAmple
import BCHM.Numerical

/-! Absolute comparison on the two projective varieties before taking traces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

theorem projectiveW : IsHProjective D.W.toSpec := by
  rw [← D.a.projective.2]
  exact IsProjectiveMorphism.comp D.a.projective.1 P.totalProjective

theorem projectiveV : IsHProjective D.V.toSpec :=
  projectiveImage D.contraction.1 D.contraction.2.2.1 D.projectiveW

theorem polarization (hx : IsNormal V.S) (hp : IsHProjective V.toSpec) :
    ∃ H : Divisor V, VeryAmple H := by
  obtain ⟨A,hA⟩ := Standard.affineSystemExists hx
  obtain ⟨m,_,hm⟩ := BB.veryAmplePower hx hp (H := A) ⟨1,one_pos,by simpa using hA⟩
  exact ⟨_,hm⟩

theorem coordinates [IsAlgClosed k] (hp : IsHProjective D.W.toSpec) :
    ∃ C : CartierCoordinates (D.g ≫ absoluteMap D.V),
      Tendsto (fun s => C.coord ((D.system s).T - (D.N-D.E))) atTop (𝓝 0) := by
  have he : D.g ≫ absoluteMap D.V = absoluteMap D.W := D.contraction.1.2
  change ∃ C : CartierCoordinates (D.g ≫ absoluteMap D.V),
    Tendsto (fun s => C.coord ((D.trace s).T - (D.N-D.E))) atTop (𝓝 0)
  rw [he]
  obtain ⟨C⟩ := numericalLattice _ (absoluteProjective hp) (normalOfRegular D.regW)
  exact ⟨C,D.traceConvergence C⟩

theorem existsSeries [IsAlgClosed k] : Nonempty D.Series := by
  have hp := D.projectiveW
  have hq := D.projectiveV
  have hu : IsAffine (Dimension.CurveTheory.point k).S := by
    change IsAffine (Spec (.of k))
    infer_instance
  have hn := normalOfRegular D.regW
  have hn' := D.contraction.2.1
  have hs := D.contraction.2.2.1
  obtain ⟨A,hA⟩ := polarization hn hp
  obtain ⟨H,hH⟩ := polarization hn' hq
  obtain ⟨c,d₀,G,hc,hG,he,hl,h⟩ := twistedExpansion D.g (absoluteMap D.V) hu
    D.contraction.1 (absoluteProjective hq) hs hn hn' A H hA hH
  have hi := compareFromExpansion hs hn hn' h
  obtain ⟨C,hC⟩ := D.coordinates hp
  obtain ⟨B,hB⟩ := rationalApproximation D.closed.1 S.tends (fun i => (S.T i).pos)
  exact D.selectSeries hA hH hG he B hB (compareParts D.g (absoluteMap D.V) hu
    D.contraction.1 (absoluteProjective hq) hs D.regW hn' A D.E H G D.B hA hH
    ⟨hG,he,c,hc,hl⟩ D.closed.1 D.eff ⟨d₀,hi⟩ D.system D.N D.pull C hC S.t S.tends
    (fun i => (S.T i).pos) S.rational B hB)

end BCHM.NV.FreeLimit
end
