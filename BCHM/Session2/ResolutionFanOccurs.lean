module

public import BCHM.Session2.ResolutionFanBinomial
public import BCHM.Session2.ResolutionFanExistence
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import Mathlib.Tactic.Ring

/-! The order of the ratio along any boundary through the branch
is zero, so the corresponding ray occurs. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}


variable {C : Crossing D} {s t : X.S.presheaf.stalk C.x} {r p : Ray}

theorem equal_order {y : Y.S} {u v z : Y.S.presheaf.stalk y} (hv : v ≠ 0) (hz : IsUnit z)
    (e : u = v*z) {P : Prime Y} (hp : P.val ⤳ y) :
    ord P (algebraMap _ Y.S.functionField u) = ord P (algebraMap _ Y.S.functionField v) := by
  rw [e,map_mul,ord,Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hv)
    (Scheme.algebraMap_functionField_ne_zero hz.ne_zero),← sp_comm (X := Y) hp z,
    Scheme.ord_algebraMap_eq_zero_of_isUnit (hz.map (Y.S.presheaf.stalkSpecializes hp).hom),add_zero]
  rfl

theorem Pair.intercept (h : Pair C s t) (a : Modification Y X)
    (hr : 0 < r.1) (hr' : 0 < r.2)
    (hd : ∀ (y : Y.S) (e : a.f y = C.x),
      centreMap a e s^r.2 ∣ centreMap a e t^r.1 ∨ centreMap a e t^r.1 ∣ centreMap a e s^r.2) :
    ∃ (y : Y.S), a.f y = C.x ∧ ∀ P : Prime Y, y ∈ P.locus →
      (r.2 : ℤ) * ord P (a.pull (algebraMap _ X.S.functionField s)) =
      (r.1 : ℤ) * ord P (a.pull (algebraMap _ X.S.functionField t)) := by
  obtain ⟨y,e,hu⟩ := h.meeting a hr' hr
  have hs := (map_ne_zero_iff _ (centreMap.inj e)).mpr h.axes.2.2.1
  have ht := (map_ne_zero_iff _ (centreMap.inj e)).mpr h.axes.2.2.2
  refine ⟨y,e,fun P hp => ?_⟩
  have hp' : P.val ⤳ y := specializes_iff_mem_closure.mpr hp
  have he : ord P (algebraMap _ Y.S.functionField (centreMap a e s^r.2)) =
      ord P (algebraMap _ Y.S.functionField (centreMap a e t^r.1)) := by
    rcases hd y e with ⟨z,hz⟩|⟨z,hz⟩
    · exact (equal_order (pow_ne_zero _ hs) (hu z (Or.inr hz)) hz hp').symm
    exact equal_order (pow_ne_zero _ ht) (hu z (Or.inl hz)) hz hp'
  unfold ord at *
  rwa [map_pow,map_pow,centreMap.comm,centreMap.comm,Scheme.ord_pow,Scheme.ord_pow] at he

theorem Model.occurs (h : Model D F a N) (C : Crossing D) (i : Fin (m+1)) :
    ∃ P, Weight D a P (F.v i) := by
  by_cases hi : i = 0
  · obtain ⟨_,_,P,hp,_⟩ := (h.endpoints C).1
    exact ⟨P,hi.symm ▸ hp⟩
  by_cases hi' : i = Fin.last m
  · obtain ⟨_,_,P,hp,_⟩ := (h.endpoints C).2
    exact ⟨P,hi'.symm ▸ hp⟩
  have hl := FanBase.positive F 0 i ((Fin.zero_le i).lt_of_ne (Ne.symm hi))
  have hr := FanBase.positive F i _ ((Fin.le_last i).lt_of_ne hi')
  have hl' : 0 < (F.v i).2 := by simpa [F.first,det] using hl
  have hr' : 0 < (F.v i).1 := by simpa [F.last,det] using hr
  obtain ⟨s,t,hp⟩ := pair C
  obtain ⟨y,e,hv⟩ := hp.intercept a (r := F.v i) hr' hl' (by
    intro y e
    have := h.normal.stalk_normal y
    have hh := h.over e s t hp.first hp.second
    have he := Simple.of_prod (I := fun j => binomial s t N (F.v j)) hh.1 i
    rw [binomial,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      map_pow,map_pow,map_pow,map_pow] at he
    simpa only [IsIntegrallyClosed.pow_dvd_pow_iff h.positive] using he.divide)
  obtain ⟨j,P,hP,hy⟩ := h.cover C e
  have hxy : a.f P.val ⤳ C.x := e ▸ (specializes_iff_mem_closure.mpr hy).map a.f.continuous
  obtain ⟨U,hU,hs⟩ := hp.first
  obtain ⟨V,hV,ht⟩ := hp.second
  have hs' : ord P (a.pull (algebraMap _ X.S.functionField s)) = (F.v j).1 := by
    exact_mod_cast (hs.pullCoeff a P (hxy.mem_open U.isOpen hU)).unique hP.1 D.dlt.1.2.1.1
  have ht' : ord P (a.pull (algebraMap _ X.S.functionField t)) = (F.v j).2 := by
    exact_mod_cast (ht.pullCoeff a P (hxy.mem_open V.isOpen hV)).unique hP.2 D.dlt.1.2.1.1
  have hh := hv P hy
  rw [hs',ht'] at hh
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h0 : det (F.v i) (F.v j) = 0 := sub_eq_zero.mpr hh.symm
    exact ((FanBase.positive F i j hij).ne h0.symm).elim
  · exact ⟨P,hP⟩
  have h0 : det (F.v j) (F.v i) = 0 := sub_eq_zero.mpr
    (by rw [mul_comm,mul_comm ((F.v j).2:ℤ),hh])
  exact ((FanBase.positive F j i hji).ne h0.symm).elim

theorem Model.allRays (h : Model D F a N) (C : Crossing D) : ∃ E, Realized C F a N E := by
  choose E he using h.occurs C
  exact ⟨E,h,he⟩

end BCHM.Comparison.FanBlowup
end
end

