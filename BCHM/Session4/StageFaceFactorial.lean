module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageFaceConnected
public import BCHM.Session4.StageRelativePull
import BCHM.Session4.FaceAmple
import BCHM.Session4.DirUnitModel
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders
import BCHM.Session3.GStepsSupport

import BCHM.Session4.Lengths
import BCHM.Session5.MovContractions
import BCHM.Session5.Vertices
import BCHM.Session4.ExDimension
import BCHM.Session1.Linear

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K Δ C : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem floorComplement (D : Divisor X) : D-Fraction D = Floor D := by
  ext Q
  change D Q - (D.filter fun P => D P ≠ 1) Q = if D Q = 1 then 1 else 0
  by_cases h : D Q = 1 <;> simp [Finsupp.filter_apply,h]

private theorem floorSupport (D : Divisor X) : support (Floor D) = FloorLocus D := by
  ext x
  change (x ∈ ⋃ P ∈ (Floor D).support, P.locus) ↔ _
  simp [Finsupp.mem_support_iff,Floor,FloorLocus,Finsupp.mapRange_apply]

/-- Keep a Cartier floor separation on a small factorial model, restoring the
ample fractional summand in the same relative class. -/
theorem splitAmpleFactorialization (hp : p.Prime) (hin : InScope p X)
    (hc : Contraction π) (hu : IsAffine U.S) (hd : Dlt K Δ) (hD : RationalDiv Δ)
    (hF : QCartier (Floor Δ)) (ha : HasAmplePart π Δ)
    (he : 0 ≤ C) (hC : QCartier C) (hS : support C = FloorLocus Δ)
    (hrel : QRel π (K+Δ) (-C)) {A B : Set X.S}
    (hAB : SplitSupport π A B) (hcov : A ∪ B = FloorLocus Δ) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G C' : Divisor Y),
      InScope p Y ∧ QFactorial Y ∧ Contraction (a.f ≫ π) ∧ Dlt L G ∧ RationalDiv G ∧
      HasAmplePart (a.f ≫ π) G ∧ 0 ≤ C' ∧ QCartier C' ∧ support C' = FloorLocus G ∧
      QRel (a.f ≫ π) (L+G) (-C') ∧ SplitSupport (a.f ≫ π) (a.f ⁻¹' A) (a.f ⁻¹' B) ∧
      a.f ⁻¹' A ∪ a.f ⁻¹' B = FloorLocus G := by
  obtain ⟨Y,a,L,B',hs,hfac,hpair,hL,hPull,_⟩ :=
    Directed.restoreFloor hp hin K Δ hd ((floorComplement Δ).symm ▸ hF)
  let f := a.f ≫ π
  have hx := hd.1.2.1.1
  have hy := hpair.1.2.1.1
  have hf : Contraction f := NV.contractionComp (NV.contractionOfModification a hx) hc
  have hinY : InScope p Y := ⟨hin.1,by rw [dimensionOfModification a]; exact hin.2⟩
  obtain ⟨C',hC',hC'r,_⟩ := pullbackExists hx hy a C (realOfQ hC)
  have hC'q : QCartier C' := by
    obtain ⟨m,hm,hD⟩ := hC
    have hmp : PullsTo a (m • C) (m • C') := by
      simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul a hC' (m : ℝ)
    exact ⟨m,hm,cartierPull a hx hy hD hmp⟩
  have hC'0 := effectivePullback a hx hy C C' (realOfQ hC) he hC'
  have hBcoeff (P : Prime X) (Q : Prime Y) (hQ : a.f Q.val = P.val) : B' Q = Δ P := by
    have hh := (hPull.pushesTo hx hy) P Q hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,hL P Q hQ] at hh
    exact add_left_cancel hh
  have hB' : RationalDiv B' := fun Q => by
    rw [hBcoeff ⟨_,hs Q⟩ Q rfl]
    exact hD _
  obtain ⟨F,hFp,_,hFpush⟩ := pullbackExists hx hy a _ (realOfQ hF)
  have hFp' : PullsTo a (Floor Δ) (Floor B') := by
    have h : F = Floor B' := by
      ext Q
      rw [hFpush ⟨_,hs Q⟩ Q rfl]
      change (if Δ ⟨a.f Q.val,hs Q⟩ = 1 then (1:ℝ) else 0) =
        if B' Q = 1 then 1 else 0
      rw [hBcoeff ⟨_,hs Q⟩ Q rfl]
    exact h ▸ hFp
  obtain ⟨D,hDp,hDf,hDa,hDq⟩ := Face.ampleGap hp hc.1 hu hd ha a hs hy hfac
    hL hpair hPull hf.1
  obtain ⟨G,hG,hGr,hGf,hGa,hGq⟩ := Face.restoreAmple hp hf.1 hfac hDp hB' hDf hDa hDq
  have hR : RelLinEq f (L+B') (-C') :=
    pullRelative a hx hy hd.1.2.1.2.2 (by simpa only [neg_one_smul] using realSmul (realOfQ hC) (-1)) hPull
      (by simpa only [neg_one_smul] using pullsSmul a hC' (-1)) (realOfQRel hrel)
  have hRG : RelLinEq f (L+G) (-C') := ((realOfQRel hGq).congrDiff
    (show (L+G)-(L+B') = G-B' by abel)).trans hR
  have hCR : RationalDiv (-C') := fun Q => by
    obtain ⟨o,ho⟩ := ratOfQC hC'q Q
    exact ⟨-o,by rw [Finsupp.neg_apply,ho,Rat.cast_neg]⟩
  have hfloor : a.f ⁻¹' FloorLocus Δ = FloorLocus G := by
    rw [← floorSupport Δ,← floorSupport G,hGf]
    exact (Graphs.pull_support_eq hx hy hF (Face.floorNonneg _) hFp').symm
  refine ⟨Y,a,L,G,C',hinY,hfac,hf,hG,hGr,hGa,hC'0,hC'q,?_,
    qRelOfReal (ratAdd (ratOfCanonical hG.1.2.1.2.1) hGr) hCR hRG,?_,?_⟩
  · rw [Graphs.pull_support_eq hx hy hC he hC',hS,hfloor]
  · obtain ⟨hA,hB,hd,hmeet⟩ := hAB
    refine ⟨hA.preimage a.f.continuous,hB.preimage a.f.continuous,
      Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd hx hy),?_⟩
    obtain ⟨u,⟨x,hx',hxu⟩,⟨y,hy',hyu⟩⟩ := hmeet
    obtain ⟨x',rfl⟩ := Resolution.surjective a x
    obtain ⟨y',rfl⟩ := Resolution.surjective a y
    exact ⟨u,⟨x',hx',hxu⟩,⟨y',hy',hyu⟩⟩
  · rw [← Set.preimage_union,hcov,hfloor]

end BCHM.BPF
end
