module

public import BCHM.Session2.SectorGeneratedFrame
public import BCHM.Session2.AxisReturn
import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallSubtract
import BCHM.Session2.WallVaryLift
import BCHM.Session2.WallCoefficients
import BCHM.Session2.WallRecordGraph
import BCHM.Session2.WallRecords
import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallJoint
import BCHM.Session2.BundlePositive
import BCHM.Session2.Joint
import BCHM.Session4.ExRationalLC
import BCHM.Divisors
import BCHM.Adjunction

/-! Recover the original weight on every axis from the central ray
onwards by comparing the growing adjusted systems. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {w i : Fin m}


open Axis

theorem compareAxis (s : Status D U w (Fin.last m)) (hi : w.succ ≤ i.castSucc)
    (hc : Retained C) (hg : G.Valid)
    {J : Joint C R q i} {ν : Normalization (R.E i.castSucc) Y}
    (K : Joint.Coordinates G J ν) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L)
    (ha : ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m)))
    (μ : Normalization (U.E i.castSucc) Z) (A : Source S G n) : Compared L A μ := by
  have hy := s.dlt.1.2.1.1
  obtain ⟨σ,V,c,d,hσ,hV,_,hcd⟩ := K.graph hc hg tr hy μ
  obtain ⟨hH,hZ⟩ := K.polarIndices
  have hs : Spans K.H n (fun i => K.e (K.ι (A.s i))) := by
    simp only [K.coeff]
    exact A.second.restrict G.normal K.U.π K.pol _ (fun i => K.U.pull _) (fun _ _ h =>
      (map_ne_zero _).mpr h.1)
  have pos : 0 ≤ slope D.ρ (F.v i.castSucc) := by
    rcases hi.eq_or_lt with he|he
    · rw [← he,s.center.zero]
    exact (s.center.later he).le
  have hw : QCartier (Sector.polar F w U.E i) :=
    rationalSystem _ (realCartierOfFactorial U.fac _) (polarRational U w i)
  have hi' : w.castSucc ≤ i.castSucc :=
    (show w.castSucc < w.succ from Fin.castSucc_lt_succ).le.trans hi
  have h0 : (C.h • Sector.polar F w U.E i) (U.E i.castSucc) = 0 := by
    rw [Finsupp.smul_apply,polarAt U i hi',wallZero U i _ le_rfl (Nat.le_succ _),smul_zero]
  have hz : (L + correction F w U.E) (U.E i.castSucc) = 0 := by
    rw [Finsupp.add_apply,hl.zero J.start tr,correctionAt U hi',zero_add]
  obtain ⟨N,hN⟩ := inFrame hy hl ha
  obtain ⟨_,M,_,P,_,hr,_,_,hd,hc'⟩ := WallCompare.compareSystems hy U.f.f D.affine μ
    (WallCompare.scaleIndex hw C.h)
    (WallCompare.addIndex (WallPair.index hl) (indexCorrection U w)) h0 hz
    K.U.normal (WallCompare.scaleIndex hZ C.h) hH c d hV (σ := σ) (τ := K.e) hcd
    ⟨N+1,fun l h => ⟨hN l (by omega),K.suffixAbove hi hc hg hj tr hl hσ l,
      (K.varyBelow pos hc hg tr hl hσ l (by omega)).mono
        (add_le_add (nsmul_le_nsmul_right (wall_le U w i) _)
          (nsmul_le_nsmul_right (le_add_of_nonneg_right
            (nsmul_nonneg (FanBase.left_eff _ _ _) _)) _))⟩⟩
  have hm : QCartier M := by
    obtain ⟨b,hb,_,he,_⟩ := hr
    exact ⟨b,hb,he⟩
  have hr' : Restriction μ.ι L M := by simpa using restrictionSub hr (restrictCorrection hi μ)
  exact ⟨M,_,hr',hs.across c d K.U.normal μ.normal hV hH hm hc' hd
    (fun j => hcd (K.ι (A.s j))),fun j => hσ _ _ (K.res (A.cut j))⟩

theorem eachAxis (s : Status D U w (Fin.last m)) (hi : w.succ ≤ i.castSucc)
    (hc : Retained C) (hg : G.Valid) (A : Source S G n)
    (a : InitialMap C R q) (tr : Tracks R U) (hl : OldFrame C U L)
    (ha : ∃ N : ℕ, ∀ n ≥ N,
      Ample U.f.f (C.h • Sector.polar F w U.E i + n • adjusted F w U.E (Fin.last m)))
    (μ : Normalization (U.E i.castSucc) Z) : Compared L A μ := by
  obtain ⟨y,hy,h₁,h₂⟩ := WallChart.adjacent a i
  have hpos : 0 < i.val := (Nat.zero_lt_succ w.val).trans_le hi
  let J : WallChart.Joint C R q i := ⟨a,hpos,y,hy,h₁,h₂⟩
  obtain ⟨N,_⟩ := reducedPrime (R.E i.castSucc)
  obtain ⟨K⟩ := Joint.coordinates hg J N.comparison
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
  exact compareAxis s hi hc hg K hj tr hl ha μ A

end BCHM.Comparison.Sector
end
