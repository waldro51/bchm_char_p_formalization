module

public import BCHM.Session2.ResolutionFanOpen
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula

/-! Every exceptional prime lies above the generic crossing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

theorem equation_nonunit {P : Prime X} (hn : 0 < N) {x : X.S} (hx : x ∈ P.locus)
    {s : X.S.presheaf.stalk x}
    (hs : LocalEquation (N • P.divisor) x (algebraMap _ X.S.functionField s)) :
    s ∈ maximalIdeal _ := by
  let h : P.val ⤳ x := specializes_iff_mem_closure.mpr hx
  intro hu
  have he : algebraMap _ X.S.functionField (X.S.presheaf.stalkSpecializes h s) =
      algebraMap _ X.S.functionField s := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) h)) s
  obtain ⟨U,hU,_,he'⟩ := hs
  have ho := he' P (h.mem_open U.isOpen hU)
  rw [← he,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit
    (hu.map (X.S.presheaf.stalkSpecializes h).hom)] at ho
  simpa [Prime.divisor,hn.ne'] using ho

theorem Model.localChart (h : Model D F a N) (y : Y.S)
    {s t : X.S.presheaf.stalk (a.f y)} {n : ℕ} (hn : n ≠ 0)
    (hs : LocalEquation (N • D.S.divisor) (a.f y) (algebraMap _ X.S.functionField (s^n)))
    (ht : LocalEquation (N • D.A.divisor) (a.f y) (algebraMap _ X.S.functionField (t^n))) :
    ∃ (i : Fin m) (u v : Y.S.presheaf.stalk y), Coordinates (a.f.stalkMap y).hom u v ∧
      a.f.stalkMap y s = u^(F.v i.castSucc).1*v^(F.v i.succ).1 ∧
      a.f.stalkMap y t = u^(F.v i.castSucc).2*v^(F.v i.succ).2 := by
  have := h.normal.stalk_normal y
  refine (h.charts y s t n hs ht).chart hn ?_ ?_
  · obtain ⟨_,_,hs,_⟩ := hs
    exact (map_ne_zero_iff _ (stalk_injective a y)).mpr (fun h => hs (by rw [h,zero_pow hn,map_zero]))
  · obtain ⟨_,_,ht,_⟩ := ht
    exact (map_ne_zero_iff _ (stalk_injective a y)).mpr (fun h => ht (by rw [h,zero_pow hn,map_zero]))

theorem Model.degree (h : Model D F a N) (y : Y.S)
    (hy : a.f y ∈ D.S.locus ∩ D.A.locus) :
    letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
    Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))
      ≤ 1 := by
  have := h.normal.stalk_normal y
  obtain ⟨s,hs,_⟩ := valueInRing D.dlt.1.2.1.1 h.first (a.f y)
  obtain ⟨t,ht,_⟩ := valueInRing D.dlt.1.2.1.1 h.second (a.f y)
  obtain ⟨i,u,v,hc,he,he'⟩ := h.localChart y (s := s) (t := t) one_ne_zero
    (by rwa [pow_one]) (by rwa [pow_one])
  by_cases hu : IsUnit u
  · apply hc.swap.trdeg
    intro hv
    exact equation_nonunit (Nat.pos_of_ne_zero h.positive) hy.1 hs
      ((isUnit_map_iff (a.f.stalkMap y).hom _).mp (he.symm ▸ ((hu.pow _).mul (hv.pow _))))
  exact hc.trdeg hu

theorem Model.exceptional (h : Model D F a N) (C : Crossing D) (E : Prime Y)
    (he : Order.coheight (a.f E.val) ≠ 1) : a.f E.val = C.x := by
  have hy : a.f E.val ∈ D.S.locus ∩ D.A.locus := by
    by_contra hn
    have hh := (RingEquiv.ofBijective _ (h.away E.val hn)).ringKrullDim
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,E.property] at hh
    exact he (WithBot.coe_injective hh)
  have hd := codimension a E.val
  let := (ResidueField.map (a.f.stalkMap E.val).hom).toAlgebra
  have hp : Order.coheight (a.f E.val) ≤ 2 := by
    rw [hd,E.property]
    exact (add_le_add_left (OrderHomClass.mono Cardinal.toENat (h.degree E.val hy)) 1).trans
      (by rw [map_one];norm_num)
  have hlo : a.f E.val ≤ C.x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr (show a.f E.val ∈ closure {C.x} from C.cut ▸ hy))
  by_contra hn
  have hlt := lt_of_le_not_ge hlo (fun hge => hn (((Scheme.le_iff_specializes.mp hge).antisymm
    (Scheme.le_iff_specializes.mp hlo)).eq))
  have hh := Order.coheight_add_one_le hlt
  rw [C.codim] at hh
  exact (show ¬ ((2:ℕ∞)+1 ≤ 2) by norm_num) (hh.trans hp)

end BCHM.Comparison.FanBlowup
end
end

