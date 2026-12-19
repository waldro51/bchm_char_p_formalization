module

public import BCHM.Session1.CriticalRun
public import BCHM.Session1.CriticalFlip
public import BCHM.Session4.ExFloorFlipGiven
import BCHM.Session5.DimCurve
import BCHM.Types.Quotient

/-! Apply the prime-floor flip over the ground field to the rational
lowering of a dlt pair. Only the program through dimension n − 1
enters the proof of the prime-floor flip in dimension n. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y : Variety k}
theorem flipAlongFloor_through_char [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hr : ThroughChar p X) (a : Modification X Y) (ha : Contraction a.f)
    (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
    (K B : Divisor X) (h : Dlt K B) (hb : IsBoundary B)
    (S : Prime X) (hS : B S = 1) (hSneg : Ample a.f (-S.divisor))
    (hNeg : Ample a.f (-(K+B))) : FlipExists a K B := by
  refine flipAlongFloorOfPrime hp a ha hs hrank hf K B h hb S hS hSneg hNeg ?_
  intro H hFloor
  let O := Dimension.CurveTheory.point k
  let v : Y.S ⟶ O.S := Y.toSpec
  have hv : v ≫ O.toSpec = Y.toSpec := Category.comp_id _
  haveI : Subsingleton O.S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hdom : DenseRange v := (Function.surjective_to_subsingleton v).denseRange
  have hreg : NV.Regular O := by
    intro x
    change IsRegularLocalRing ((Spec (CommRingCat.of k)).presheaf.stalk x)
    rw [show x = IsLocalRing.closedPoint k from Subsingleton.elim _ _]
    exact IsRegularLocalRing.of_ringEquiv
      (stalkClosedPointIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  exact (Graphs.primeFloorFlip_through_char hp hr a S K H hFloor v hv hreg hdom).2
    (show IsIso O.toSpec from inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k)))))

theorem primeFloorFlipInput_through_char [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (U : Variety k) : FloorFlipInput_through_char (p := p) U := by
  intro s Z f hr hc hs hrank ha P hP hPneg
  exact flipAlongFloor_through_char hp hr f hc hs hrank s.fac s.K s.B s.pair
    ⟨s.pair.1.1,s.pair.1.2.bound⟩ P hP hPneg ha

end BCHM.Session4
end
