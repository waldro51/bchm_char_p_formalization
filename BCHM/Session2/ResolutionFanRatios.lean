module

public import BCHM.Session2.ResolutionFanExceptional
import BCHM.Divisors
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! A fixed unimodular complement gives canonical coordinates at
every exceptional prime of a given weight. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {C : Crossing D} {s t : X.S.presheaf.stalk C.x} {E : Prime Y}

theorem divides {u v : Y.S.presheaf.stalk E.val} (hy : IsNormal Y.S) (hu : u ≠ 0) (hv : v ≠ 0)
    (hle : ord E (algebraMap _ Y.S.functionField u) ≤ ord E (algebraMap _ Y.S.functionField v)) :
    u ∣ v := by
  have := primeDVR hy E
  let f := algebraMap _ Y.S.functionField v
  let g := algebraMap _ Y.S.functionField u
  have hg : g ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu
  have hf : f ≠ 0 := Scheme.algebraMap_functionField_ne_zero hv
  obtain ⟨d,hd⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := E.val) (f/g)).mpr
    (by rw [Scheme.ord_div _ hf hg];exact sub_nonneg.mpr hle)
  exact ⟨d,IsFractionRing.injective _ Y.S.functionField
    (by rw [map_mul,hd];exact (mul_div_cancel₀ f hg).symm)⟩

theorem Pair.ratio (h : Pair C s t) (hy : IsNormal Y.S) (e : a.f E.val = C.x)
    {r p : Ray} (hr : Weight D a E r) (hp : det r p = 1) :
    let f := centreMap a e
    ∃ u v, f s^p.2 = f t^p.1*u ∧ f t^r.1 = f s^r.2*v ∧
      u ∈ maximalIdeal _ ∧ f s = u^r.1*v^p.1 ∧ f t = u^r.2*v^p.2 := by
  let f := centreMap a e
  have hs : f s ≠ 0 := (map_ne_zero_iff _ (centreMap.inj e)).mpr h.axes.2.2.1
  have ht : f t ≠ 0 := (map_ne_zero_iff _ (centreMap.inj e)).mpr h.axes.2.2.2
  have hs' : ord E (algebraMap _ Y.S.functionField (f s)) = r.1 := by
    exact_mod_cast (local_order e h.first).unique hr.1 D.dlt.1.2.1.1
  have ht' : ord E (algebraMap _ Y.S.functionField (f t)) = r.2 := by
    exact_mod_cast (local_order e h.second).unique hr.2 D.dlt.1.2.1.1
  have hlt : (p.1:ℤ)*r.2 < p.2*r.1 := by
    rw [mul_comm,mul_comm (p.2:ℤ)]
    exact sub_pos.mp (show 0 < det r p by rw [hp];exact one_pos)
  have hval : ord E (algebraMap _ Y.S.functionField (f t^p.1)) <
      ord E (algebraMap _ Y.S.functionField (f s^p.2)) := by
    unfold ord at *
    rwa [map_pow,map_pow,Scheme.ord_pow,Scheme.ord_pow,ht',hs']
  obtain ⟨u,hu⟩ := divides hy (pow_ne_zero _ ht) (pow_ne_zero _ hs) hval.le
  obtain ⟨v,hv⟩ := divides (E := E) hy (pow_ne_zero r.2 hs) (pow_ne_zero r.1 ht) (by
    unfold ord at *
    rw [map_pow,map_pow,Scheme.ord_pow,Scheme.ord_pow,ht',hs',mul_comm])
  refine ⟨u,v,hu,hv,?_,interpolate r p hp hs ht hu hv⟩
  intro hl
  rw [hu,map_mul] at hval
  unfold ord at hval
  rw [Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero (pow_ne_zero _ ht))
    (Scheme.algebraMap_functionField_ne_zero hl.ne_zero),Scheme.ord_algebraMap_eq_zero_of_isUnit hl,
    add_zero] at hval
  exact lt_irrefl _ hval

def RegularRay (C : Crossing D) (a : Modification Y X) (E : Prime Y) (r p : Ray) : Prop :=
  ∀ (e : a.f E.val = C.x) (s t : X.S.presheaf.stalk C.x), Pair C s t →
  let f := centreMap a e
  ∃ u v, f s^p.2 = f t^p.1*u ∧ f t^r.1 = f s^r.2*v ∧
    u ∈ maximalIdeal _ ∧ f s = u^r.1*v^p.1 ∧ f t = u^r.2*v^p.2 ∧
    generated f u v ∧ Irreducible u ∧ Free f v

theorem Model.regularRay (h : Model D F a N) (i : Fin m) (hr : Weight D a E (F.v i.castSucc)) :
    RegularRay C a E (F.v i.castSucc) (F.v i.succ) := by
  intro e s t hp
  let f := centreMap a e
  obtain ⟨u,v,hu,hv,hm,hs,ht⟩ := hp.ratio h.normal e hr (F.regular i)
  have hc : Coordinates f u v := by
    refine (h.over e _ _ hp.first hp.second).coordinates u v ?_
    intro A _ _ g hg hu hv
    have h' (z) : A.subtype (g z) = f z := DFunLike.congr_fun hg z
    refine chart_simple i g (fun h => hp.axes.2.2.1 ?_) (fun h => hp.axes.2.2.2 ?_)
      ⟨u,hu⟩ ⟨v,hv⟩ ?_ ?_
    · exact centreMap.inj e (by rw [← h',h,map_zero,map_zero])
    · exact centreMap.inj e (by rw [← h',h,map_zero,map_zero])
    · apply Subtype.val_injective
      change A.subtype (g s) = u^(F.v i.castSucc).1*v^(F.v i.succ).1
      exact (h' s).trans hs
    · apply Subtype.val_injective
      change A.subtype (g t) = u^(F.v i.castSucc).2*v^(F.v i.succ).2
      exact (h' t).trans ht
  obtain ⟨hg,hi,hf,_⟩ := hp.single h.normal e (r := F.v i.castSucc) (p := F.v i.succ) hc hm hs ht
  exact ⟨u,v,hu,hv,hm,hs,ht,hg,hi,hf⟩

end BCHM.Comparison.FanBlowup
end
end

