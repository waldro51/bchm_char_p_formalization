module

public import BCHM.Types.BasePointFree
import BCHM.Session4.FibreDimensions
import BCHM.Session4.DirAmple
import BCHM.Session5.AmpleSums
import BCHM.Session5.DimCurve
import BCHM.Session5.MovStrict
import BCHM.Session5.MovCovers
import BCHM.Session5.Vertices
import BCHM.Session1.SystemsOrders
import BCHM.Session4.Mobile
import StacksFrontier.Topology.Dimension.DimensionLEOne
import Mathlib.Tactic.Ring
import BCHM.GeographySteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Dimension.CurveTheory
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {K Δ L : Divisor X}

private theorem semiampleOfAmpleCartierMultiple (hx : IsNormal X.S) (hq : QCartier L)
    (ha : Ample π L) : SemiampleQ π L := by
  obtain ⟨m,hm,hma⟩ := ampleMultiple (ratOfQC hq) ha
  obtain ⟨n,hn,hng⟩ := Directed.ample_multiple hx _ hma
  exact ⟨n*m,Nat.mul_pos hn hm,by simpa only [mul_smul] using hng⟩

private theorem ampleWithoutVerticalCurves [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : ProjectiveOver π) (hL : RCartier L)
    (hno : ∀ C : Curve X, ¬ C.Vertical π) : Ample π L := by
  refine (ampleConeCriterion π hp hx L hL).mpr fun α hα hne => ?_
  have hzero : Cone π ⊆ ({0} : Set (CurveClass X)) := by
    apply closure_minimal _ isClosed_singleton
    rintro _ ⟨r,C,c,hC,rfl⟩
    cases r with
    | zero => simp
    | succ n => exact (hno (C 0) (hC 0).1).elim
  exact (hne (hzero hα)).elim

private theorem curveRangeOfDimension [IsAlgClosed k]
    (hd : topologicalKrullDim X.S ≤ 1) (C : Curve X) : Set.range (⇑C.f) = Set.univ := by
  have := X.quasiProjective.isSeparated
  have : IsProper (C.f ≫ X.toSpec) := by
    rw [C.overK]
    exact isProper_of_isProjectiveMorphism _ C.proper
  have := IsProper.of_comp C.f X.toSpec
  have hirr : IsIrreducible (Set.range (⇑C.f)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ C.f.continuous.continuousOn
  obtain ⟨x,hx⟩ := QuasiSober.sober hirr C.f.isClosedMap.isClosed_range
  by_cases hcomp : closure ({x} : Set X.S) ∈ irreducibleComponents X.S
  · rw [irreducibleComponents_eq_singleton] at hcomp
    exact hx.def.symm.trans (Set.mem_singleton_iff.mp hcomp)
  · have hcl := Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
      (T := closure ({x} : Set X.S)) hd isClosed_closure
      (fun C hC hCsub => hcomp (by rwa [← hC.eq_of_le isIrreducible_singleton.closure hCsub]))
      (subset_closure (Set.mem_singleton x))
    have hr : Set.range C.f = {x} := hx.def.symm.trans hcl.closure_eq
    obtain ⟨s,t,hst⟩ := C.nonconstant
    exact (hst ((Set.mem_singleton_iff.mp (hr ▸ Set.mem_range_self s)).trans
      (Set.mem_singleton_iff.mp (hr ▸ Set.mem_range_self t)).symm)).elim

private theorem generatedPrincipal {D : Divisor X} {s : X.F} (hs : Principal D s) :
    Generated π D := by
  have h0 := inv_ne_zero hs.1
  have hord (E : Prime X) : (ord E s⁻¹ : ℝ) + 1 * D E = 0 := by
    rw [one_mul,hs.2 E,ord,ord,Scheme.ord_inv,Int.cast_neg,neg_add_cancel]
  refine ⟨fun x => ⟨⊤,s,trivial,hs.1,fun E _ => hs.2 E⟩,
    fun V x hx => ⟨s⁻¹,?_,h0,⊤,trivial,fun E _ => ?_⟩⟩
  · refine (unroundedSectionTest _ _ _ _ h0).mpr fun E _ => ?_
    simpa using (hord E).ge
  · simpa using hord E

theorem smallDimensionProof [IsAlgClosed k] (h : ReducedSetting π K Δ L)
    (hd : topologicalKrullDim X.S ≤ 1) : SemiampleQ π L := by
  obtain ⟨hU,hc,_,hk,_,hq,hn,ha⟩ := h
  have hx := hk.1.1
  by_cases hπ : (Set.range (⇑π)).Subsingleton
  · have hsubs : Subsingleton U.S := ⟨fun y z => hπ (hc.2.2.1 y) (hc.2.2.1 z)⟩
    obtain ⟨u,hu⟩ := dimensionNatural U
    have hle := topologicalKrullDim_zero_of_discreteTopology U.S
    rw [hu] at hle
    have hu0 : u = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    have hPoint : PointBase U := by simpa [PointBase,hu0] using hu
    have hp := projectiveOfPoint hc.1 hU hPoint
    obtain ⟨d,hDim⟩ := dimensionNatural X
    have hd1 : d ≤ 1 := by rw [hDim] at hd; exact_mod_cast hd
    by_cases hd0 : d = 0
    · have hXsub : Subsingleton X.S := pointSubsingleton (by simpa [PointBase,hd0] using hDim)
      apply semiampleOfAmpleCartierMultiple hx hq
      exact ampleWithoutVerticalCurves hx hc.1 hn.1 (fun C _ => by
        obtain ⟨x,y,hxy⟩ := C.nonconstant
        exact hxy (Subsingleton.elim _ _))
    have hd1' : d = 1 := by omega
    have hXd : topologicalKrullDim X.S = 1 := by simpa [hd1'] using hDim
    let C₀ := asCurve hp hXd hx
    have hV (C : Curve X) : C.Vertical π := fun _ _ => Subsingleton.elim _ _
    have htotal (D : Divisor X) (hD : RCartier D) : degree C₀ D = total D := by
      simpa only [Curve.cls,ite_eq_left hD] using clsTotal hp hXd hx D hD
    let H := L - (K+Δ)
    have hHr : RCartier H := ampleReal ha
    obtain ⟨ε,hε,hlow⟩ := Geography.positiveDegree hx H ha
    have hHpos : 0 < total H := (htotal H hHr) ▸ hε.trans_le (hlow C₀ (hV C₀))
    have hLnon : 0 ≤ total L := (htotal L hn.1) ▸
      (nefCurveCriterion π hc.1 hx L hn.1).mp hn C₀ (hV C₀)
    by_cases hL0 : total L = 0
    · have hKneg : total K < 0 := by
        change 0 < total (L - (K+Δ)) at hHpos
        rw [totalSub,totalAdd,hL0] at hHpos
        linarith [totalNonneg hk.2.1]
      obtain ⟨_,_,hpr⟩ := negativeCanonical hp hXd hx K hk.1.2.1 hKneg
      obtain ⟨m,hm,hmc⟩ := hq
      obtain ⟨s,hs⟩ := hpr (m • L) hmc (by rw [totalNat,hL0,mul_zero])
      exact ⟨m,hm,generatedPrincipal hs⟩
    let c := total L / total H
    have hc0 : 0 < c := div_pos (lt_of_le_of_ne hLnon (Ne.symm hL0)) hHpos
    have hnum (C : Curve X) (_ : C.Vertical π) : degree C L = degree C (c • H) := by
      let g : C.T.S ⟶ C₀.T.S := C.f
      have hnC : ∃ x y, g x ≠ g y := C.nonconstant
      obtain ⟨hgf,hgs⟩ := NV.curveCoverOfNonconstant C C₀ g C.overK hnC
      have := hgf
      obtain ⟨d,e,_,hde,hfin⟩ := NV.coverDegree g hgs
      have hg : g ≫ C₀.f = C.f := Category.comp_id _
      rw [degree_smul hx C hHr,degreeCover hx C₀ C g hg d e hde hfin _ hn.1,
        degreeCover hx C₀ C g hg d e hde hfin _ hHr,htotal L hn.1,htotal H hHr]
      dsimp [c]
      field_simp [hHpos.ne'] <;> ring
    have hcr := realSmul hHr c
    have hcamp := Session4.ampleScale ha hc0
    refine semiampleOfAmpleCartierMultiple hx hq
      ((ampleConeCriterion π hc.1 hx L hn.1).mpr fun α hα hne => ?_)
    rw [cone_eq hn.1 hcr hnum hα]
    exact (ampleConeCriterion π hc.1 hx _ hcr).mp hcamp α hα hne
  · apply semiampleOfAmpleCartierMultiple hx hq
    refine ampleWithoutVerticalCurves hx hc.1 hn.1 fun C hv => ?_
    apply hπ
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have hRange := curveRangeOfDimension hd C
    obtain ⟨a,rfl⟩ : x ∈ Set.range C.f := hRange.symm ▸ Set.mem_univ x
    obtain ⟨b,rfl⟩ : y ∈ Set.range C.f := hRange.symm ▸ Set.mem_univ y
    exact hv a b

end BCHM.BPF
end
