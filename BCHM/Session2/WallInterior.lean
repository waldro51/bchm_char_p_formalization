module

public import BCHM.Session2.WallReached
import BCHM.Session2.WallChartJet
import BCHM.Session2.WallCoordinates
import BCHM.Session2.WallLocalIndex
public import BCHM.Session2.WallMatch
public import BCHM.Session2.WallAffine
import BCHM.Session2.WallView
import BCHM.Session2.WallFixed
import BCHM.Session2.WallSideWitness
import BCHM.Session2.WallJoint
import BCHM.Session2.WallValues
import BCHM.Session2.WallPolar
import BCHM.Adjunction

/-! The numerical jet bound on any interior wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {m : ℕ}
variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}

theorem interiorAt (hc : Retained C) (G : Cut C) (hg : G.Valid)
    (R : Side C D.S) (U : Side C D.A) (hs : G.OnSide R 0 1 C.u) (ha : G.OnSide U 1 0 C.t)
    (hr' : R.Valid) (hu : U.Valid) (b : ℕ) (hb : 0 < b)
    (hS : SourceWeight G R b) (hA : SourceWeight G U b)
    (i : Fin m) (hi : 0 < i.val) (T : FanModel F W)
    (hy : IsNormal T.Y.S) (A : Datum T i) {R₀ : FanModel F W} (h₀ : Starts C R₀)
    (tr : Tracks R₀ T) (pos : 0 ≤ slope D.ρ (F.v i.castSucc))
    (pos' : 0 < slope D.ρ (F.v i.succ)) (cover : ∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ A.chart) :
    IsIso A.g.f ∨ ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : WallBase Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      (∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ Set.range (⇑j)) ∧
      j B.E.val = A.g.f (T.E i.castSucc).val ∧
      (B.d : ℚ) / B.e = slope D.ρ (F.v i.succ) ∧
      B.Jets b (max (F.v i.castSucc).1 (F.v i.castSucc).2) := by
  have := D.affine
  obtain ⟨p,a⟩ := initialMap h₀
  obtain ⟨z,hz,h₁,h₂⟩ := adjacent a i
  let J : Joint C R₀ p i := ⟨a,hi,z,hz,h₁,h₂⟩
  obtain ⟨N,_⟩ := reducedPrime (R₀.E i.castSucc)
  obtain ⟨L⟩ := Joint.coordinates hg J N.comparison
  obtain ⟨Y,j,B,hj,hbase,hj',he,_⟩ := A.view hy tr
  obtain ⟨P⟩ := polar B C
  obtain ⟨π,hp,heπ,hπ⟩ := L.projectionAt hc hg pos (allPowers hc G hg) P
  have hind (x : Y.S) (hx : Order.coheight x < 3) :
      ∃ (d : ℕ) (t : Y.F), 0 < d ∧ LocalEquation (d • P.P) x t := by
    have ht : Order.coheight (j x) ≤ 2 := by
      rw [coheight_eq_of_isOpenImmersion j]
      exact (ENat.lt_add_one_iff (by simp)).mp (by norm_num; exact hx)
    obtain ⟨V,hV,hgV⟩ := smallIsoAt A.g hy A.proper.2.1.2.1 A.proper.1 (j x) (.inl ht)
    exact localIndex A.g.f T.fac j x hV P.integral
  refine .inr ⟨Y,j,L.boxAt hc hg pos' P hp heπ hπ,hj,hbase,fun y h => ?_,he,
    weight_ratioAt C _ pos'.le,?_⟩
  · rw [hj']
    exact cover y h
  rcases le_total (F.v i.castSucc).2 (F.v i.castSucc).1 with hs' | ha'
  · rw [max_eq_left hs']
    obtain ⟨W',_,hoff⟩ := markedSide hc hg hr' hs
    exact L.jetTestAt hc hg pos' P hp heπ hπ hind W' hoff hb hS C.avoids.1 C.divt
      (a.firstValue _)
  · rw [max_eq_right ha']
    obtain ⟨W',_,hoff⟩ := markedSide hc hg hu ha
    exact L.jetTestAt hc hg pos' P hp heπ hπ hind W' hoff hb hA C.avoids.2 C.divu
      (a.secondValue _)

theorem interior (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C) (G : Cut C) (hg : G.Valid)
    (R : Side C D.S) (U : Side C D.A) (hs : G.OnSide R 0 1 C.u) (ha : G.OnSide U 1 0 C.t)
    (hr' : R.Valid) (hu : U.Valid) (b : ℕ) (hb : 0 < b)
    (hS : SourceWeight G R b) (hA : SourceWeight G U b)
    (i : Fin m) (hi : 0 < i.val) (T : FanModel F W)
    (ht : Reached C i.castSucc T) (A : WallMap T i) :
    IsIso A.g.f ∨ ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : WallBase Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      (∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ Set.range (⇑j)) ∧
      j B.E.val = A.g.f (T.E i.castSucc).val ∧
      (B.d : ℚ) / B.e = slope D.ρ (F.v i.succ) ∧
      B.Jets b (max (F.v i.castSucc).1 (F.v i.castSucc).2) := by
  obtain ⟨s⟩ := stateOfReached hr pos hc ht
  obtain ⟨R₀,h₀,tr⟩ := origin ht
  exact interiorAt hc G hg R U hs ha hr' hu b hb hS hA i hi T s.dlt.1.2.1.1 (datum A)
    h₀ tr (slopeNonneg _ pos) (slopeNext F i pos) (covers A s pos)

end BCHM.Comparison.WallChart
end
