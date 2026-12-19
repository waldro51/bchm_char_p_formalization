module

public import BCHM.Session2.WallEndpoint
import BCHM.Session2.SourceWeight
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Uniform

/-! Nonnegative degrees on the two comparison spaces over the affine base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}

theorem sideDegree {S : Side C D.S} (hs : S.Valid) (Q : Curve S.T) :
    0 ≤ degree Q S.H := by
  have := D.affine
  obtain ⟨l,hl,ha⟩ := finiteSpans hs.2.1 hs.1
  obtain ⟨hc,_,_,hf,hg⟩ := ha l (dvd_refl l)
  obtain ⟨j,hj⟩ := hg (Q.f (genericPoint Q.T.S))
  exact degreeGeneratedAt S.normal Q S.H l hl hc _ (hf j) hj

namespace Joint.Coordinates
variable (A : Coordinates G T ν)

theorem polarIndices : QCartier A.H ∧ QCartier A.U.Zᵢ.divisor := by
  obtain ⟨m,hm,_,hc,_⟩ := A.pol
  obtain ⟨_,⟨d,hd,_,hn,_⟩,h⟩ := A.U.divisor
  exact ⟨⟨m,hm,hc⟩,d,hd,A.U.axisCartier h hn⟩

theorem baseDegree (hg : G.Valid) (Q : Curve A.U.T) : 0 ≤ degree Q A.H := by
  have := D.affine
  obtain ⟨l,hl,ha⟩ := finiteSpans hg.2.2.1 hg.2.1
  obtain ⟨d,hd,_,hc,_⟩ := A.pol
  obtain ⟨_,_,s,hf,hg'⟩ := ha (l*d) (dvd_mul_right _ _)
  let x := Q.f (genericPoint Q.T.S)
  obtain ⟨j,hj⟩ := hg' (A.U.π x)
  have hs : A.U.ι (s j) ∈ Sections ((l*d) • A.H) := fun y =>
    A.U.pullLocal G.normal (restrictionNat A.pol _) (hf j _)
  apply degreeGeneratedAt A.U.normal Q A.H (l*d) (Nat.mul_pos hl hd)
    (by rw [mul_smul];exact cartierNat hc _) _ hs
  exact (Bundle.generator_iff ((map_ne_zero _).mpr hj.1) (hs x)).mpr (A.pullInverse hj)

end Joint.Coordinates
end BCHM.Comparison.WallChart
end
