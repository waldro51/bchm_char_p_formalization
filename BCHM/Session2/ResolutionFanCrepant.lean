module

public import BCHM.Session2.ResolutionFanTransition
import BCHM.Divisors
import BCHM.Session3.GStepsSupport
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import Mathlib.Tactic.Linarith

/-! Exceptional primes in the toric charts have log discrepancy zero. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}


open Graphs
attribute [local instance] Variety.scalars
variable {C : Crossing D} {E : Prime Y} {s t : X.S.presheaf.stalk C.x}
  {u v : Y.S.presheaf.stalk E.val} {r p : Ray}

theorem Pair.pull_log (h : Pair C s t) (e : a.f E.val = C.x) :
    PullbackCoeff a (D.S.divisor + D.A.divisor + D.B) E
      ((ord E (a.pull (germ X C.x s)) : ℝ) + ord E (a.pull (germ X C.x t))) := by
  have hb : PullbackCoeff a D.B E 0 := by
    have hout : C.x ∉ support D.B := by
      intro hm
      obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hm
      exact (Finsupp.mem_support_iff.mp hQ) (no_boundary C Q hx)
    refine ⟨⟨(support D.B)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,0,Fin.elim0,Fin.elim0,
      e.symm ▸ hout,fun i => i.elim0,fun P hP => ?_,by simp⟩
    have hz : D.B P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simp [hz]
  have hc := ((local_order e h.first).add_smul (local_order e h.second) 1).add_smul hb 1
  rwa [one_smul,one_smul,one_mul,mul_zero,add_zero,centreMap.comm,centreMap.comm] at hc

theorem RegularRay.crepant [IsAlgClosed k] (h : RegularRay C a E r p)
    (hy : IsNormal Y.S) (e : a.f E.val = C.x) :
    LogDiscrepancy a D.K (D.S.divisor + D.A.divisor + D.B) E 0 := by
  obtain ⟨s,t,hp⟩ := pair C
  obtain ⟨u,v,hu,hv,_,_,_,hg,hi,_⟩ := h e s t hp
  have hn := D.dlt.1.2.1.1
  have hK := D.dlt.1.2.1.2.1
  obtain ⟨d,hd,hpos⟩ := D.dlt.1.2.2 Y hy a E
  suffices d ≤ 0 from le_antisymm this hpos ▸ hd
  obtain ⟨L,hL,hk,hpull⟩ := hd
  have hcan := canonicalLift a hn hy D.K hK
  obtain ⟨n,hn',ω,hω,hmin⟩ := hK
  obtain ⟨hy',ν,hν,hform,hcomp⟩ := a.liftFrame hn hy hn' ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hy hy' ν hν
  have hpush : PushesTo a A D.K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨z,hz,hz'⟩ := hmin P
    rw [hcomp F P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  have HA : A = L := hcan.unique ⟨⟨n,hy',ν,hν,hA⟩,hpush⟩ ⟨hL,hk⟩
  subst A
  obtain ⟨m,hm,hM⟩ := hA E
  have := primeDVR hy E
  let R := X.S.presheaf.stalk C.x
  let S := Y.S.presheaf.stalk E.val
  let := X.stalkScalars C.x
  let := Y.stalkScalars E.val
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top C.x) _).symm
  have : IsScalarTower k S Y.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top E.val) _).symm
  obtain ⟨x,i,hi',hx⟩ := X.parameters C.x hn' ![s,t]
    (by rw [ringKrullDim_stalk_eq_coheight,C.codim];norm_num)
    (by simpa [Matrix.range_cons,Set.pair_comm] using hp.span)
  obtain ⟨y,j,hj,hy0⟩ := Y.parameters E.val hy' ![u]
    (by rw [ringKrullDim_stalk_eq_coheight,E.property];norm_num)
    (by simpa [Matrix.range_cons] using
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer u).mp hi).symm)
  let ξ (b : Fin n) := germ X C.x (x b)
  let η (b : Fin n) := germ Y E.val (y b)
  let w := exteriorPower.ιMulti X.F n (fun b => KaehlerDifferential.D k X.F (ξ b))
  let z := exteriorPower.ιMulti Y.F n (fun b => KaehlerDifferential.D k Y.F (η b))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn') hω w
  obtain ⟨g,hg'⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine n hy') hν z
  have hf0 : f ≠ 0 := by
    intro he
    have hw : w ≠ 0 := generator_nonzero x hx (X.topLine n hn')
    exact hw (by rw [← hf,he,zero_smul])
  have hg0 : g ≠ 0 := by
    intro he
    have hz : z ≠ 0 := generator_nonzero y hy0 (Y.topLine n hy')
    exact hz (by rw [← hg',he,zero_smul])
  obtain ⟨V,hV,hf'⟩ := canonicalParameterEquation hn C.x x hx ω hω hmin hf0 hf.symm
  have hm' : -m = ord E g := hM.unique
    (parameter_frame_order hy E.val y hy0 ν hν hg0 hg'.symm E (specializes_refl _))
  have hcy : L E = -(ord E g : ℝ) := by rw [hm,← hm',Int.cast_neg,neg_neg]
  obtain ⟨c,hc⟩ := hp.change e (r := r) (p := p) hu hv hg x (i 0) (i 1)
    (fun e => (by decide : (0 : Fin 2) ≠ 1) (i.injective e)) (hi' 0) (hi' 1) hx y (j 0) (hj 0)
  change (germ Y E.val u)⁻¹ • z =
    _ • exteriorPower.ιMulti Y.F n (fun b => KaehlerDifferential.D k Y.F (a.pull (ξ b))) at hc
  rw [← hg',hform ξ f hf.symm,smul_smul,smul_smul] at hc
  have hcmp := transition_order hy hi ((map_ne_zero_iff _ a.pull.injective).mpr hf0) hg0
    ((map_ne_zero_iff _ a.pull.injective).mpr (Scheme.algebraMap_functionField_ne_zero hp.axes.2.2.1))
    ((map_ne_zero_iff _ a.pull.injective).mpr (Scheme.algebraMap_functionField_ne_zero hp.axes.2.2.2))
    (smul_left_injective Y.F hν hc)
  have htot := (hf'.pullCoeff a E (by rwa [e])).add_smul (hp.pull_log e) 1
  rw [one_smul,one_mul,map_inv₀,ord,Scheme.ord_inv,Int.cast_neg] at htot
  have he := hpull.unique htot hn
  rw [hcy] at he
  unfold ord at *
  linarith

end BCHM.Comparison.FanBlowup
end
end

