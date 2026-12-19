module
public import BCHM.Session2.WallBounds
public import BCHM.Session2.WallPolar

public import BCHM.Session2.AxisAmple
public import BCHM.Session2.AxisTransfer
public import BCHM.Session2.AxisSource
import BCHM.Session2.WallCurrentCurve
import BCHM.Session2.WallSubtract
import BCHM.Session2.WallVary
import BCHM.Session2.WallCoefficients
import BCHM.Session2.WallBaseDegree
import BCHM.Session2.WallRecordGraph
import BCHM.Session2.WallSideGraph
public import BCHM.Session2.WallUpper
public import BCHM.Session2.WallCoordinates
import BCHM.Session2.FinalFan
import BCHM.Session2.Sections
import BCHM.Session2.WallRecords
import BCHM.Session2.BundlePositive
import BCHM.Session4.ExRationalLC
import BCHM.Divisors

/-! Identify the restricted weight on a common graph with the first
target or with the compactified bundle of an interior prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}

theorem transfer {V J : Variety k} {K : Type u} [Field K]
    (s : WallStart.State D U (Fin.last m)) (ht : Reached C (Fin.last m) U)
    (hl : OldFrame C U L) (hz : L (U.E i.castSucc) = 0)
    (μ : Normalization (U.E i.castSucc) Z)
    {B H : Divisor V} (hv : IsNormal V.S) (hb : QCartier B) (hh : QCartier H)
    (c : Modification J V) (d : Modification J Z) (hj : IsNormal J.S)
    (σ : K ≃+* Z.F) (τ : K ≃+* V.F) (hcd : ∀ t, c.pull (τ t) = d.pull (σ t))
    (upper : ∀ l : ℕ, WallCompare.Upper μ σ τ (C.h • wall F U.E i + l • L) (B+l • H))
    (lower : ∀ l : ℕ, 0 < l →
      WallCompare.Lower μ σ τ (C.h • wall F U.E i + l • L) (B+l • H))
    {r : ℕ} (v : Fin r → K) (hs : Spans H n (fun j => τ (v j))) :
    ∃ M : Divisor Z, Restriction μ.ι L M ∧ Spans M n (fun j => σ (v j)) := by
  have hw : QCartier (wall F U.E i) :=
    rationalSystem _ (realCartierOfFactorial U.fac _) (FinalFan.wallRational U i)
  have h0 : (C.h • wall F U.E i) (U.E i.castSucc) = 0 := by
    rw [Finsupp.smul_apply,wallZero U i _ le_rfl (Nat.le_succ _),smul_zero]
  obtain ⟨N,hN⟩ := varyingAmple s ht hl i
  obtain ⟨_,M,_,P,_,hr,_,_,hd,hc⟩ := WallCompare.compareSystems s.dlt.1.2.1.1 U.f.f D.affine μ
    (WallCompare.scaleIndex hw C.h) (WallPair.index hl) h0 hz hv hb hh c d hj
    (σ := σ) (τ := τ) hcd ⟨N+1,fun l h => ⟨hN l (by omega),upper l,lower l (by omega)⟩⟩
  have hm : QCartier M := by
    obtain ⟨b,hb,_,he,_⟩ := hr
    exact ⟨b,hb,he⟩
  exact ⟨M,hr,hs.across c d hv μ.normal hj hh hm hc hd (fun j => hcd (v j))⟩

def Compared (L : Divisor U.Y) (A : Source S G n)
    (μ : Normalization (U.E i.castSucc) Z) : Prop :=
  ∃ (M : Divisor Z) (s : Fin A.r → Z.F), Restriction μ.ι L M ∧ Spans M n s ∧
    ∀ j, RestrictsFunction μ.ι (image U D (A.f j)) (s j)

theorem first (s : WallStart.State D U (Fin.last m)) (ht : Reached C (Fin.last m) U)
    (a : InitialMap C R q) (tr : Tracks R U) (hl : OldFrame C U L) (hi : i.val = 0)
    (M : WallChart.Marked S G) {B : View R i Y} (P : Polar B C)
    (μ : Normalization (U.E i.castSucc) Z) (A : Source S G n) : Compared L A μ := by
  obtain ⟨σ,J,c,d,hσ,hJ,_,hcd⟩ := firstGraph a tr s.dlt.1.2.1.1 hi μ S
  have he : QCartier (0 : Divisor S.T) := ⟨1,one_pos,by simpa using cartierZero (X := S.T)⟩
  obtain ⟨N,hr,hs⟩ := transfer s ht hl (hl.zero a tr _) μ S.normal he M.valid.1
    c d hJ σ S.field hcd (varyFirstUpper a tr hl hi M P hσ)
    (varyFirstLower a tr hl M.valid hσ) A.c A.first
  exact ⟨N,_,hr,hs,fun j => hσ _ _ (A.side j)⟩

theorem interior (s : WallStart.State D U (Fin.last m)) (ht : Reached C (Fin.last m) U)
    (pos : 0 ≤ D.ρ) (hc : Retained C) (hg : G.Valid)
    {J : Joint C R q i} {ν : Normalization (R.E i.castSucc) Y}
    (K : Joint.Coordinates G J ν) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L)
    (μ : Normalization (U.E i.castSucc) Z) (A : Source S G n) : Compared L A μ := by
  obtain ⟨σ,V,c,d,hσ,hV,_,hcd⟩ := K.graph hc hg tr s.dlt.1.2.1.1 μ
  obtain ⟨hH,hZ⟩ := K.polarIndices
  have hs : Spans K.H n (fun i => K.e (K.ι (A.s i))) := by
    simp only [K.coeff]
    exact A.second.restrict G.normal K.U.π K.pol _ (fun i => K.U.pull _) (fun _ _ h =>
      (map_ne_zero _).mpr h.1)
  obtain ⟨N,hr,hs'⟩ := transfer s ht hl (hl.zero J.start tr _) μ K.U.normal
    (WallCompare.scaleIndex hZ C.h) hH c d hV σ K.e hcd (K.varyAbove hc hg hj tr hl hσ)
    (K.varyBelow (slopeNonneg _ pos) hc hg tr hl hσ) (fun i => K.ι (A.s i)) hs
  exact ⟨N,_,hr,hs',fun j => hσ _ _ (K.res (A.cut j))⟩

end BCHM.Comparison.Axis
end
