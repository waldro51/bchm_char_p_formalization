module

public import BCHM.Session2.ResolutionFanBasis
import BCHM.Divisors
import BCHM.Session3.ParameterForms
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On a regular cone the orders of the two new parameters form
the inverse unimodular matrix. Nonnegative order then forces a
ray through the chart to be one of its two bounding rays. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {C : Crossing D} {E : Fin (m+1) → Prime Y} {y : Y.S}

def atField (Y : Variety k) (y : Y.S) := algebraMap (Y.S.presheaf.stalk y) Y.S.functionField

structure Cone (D : TwoFloors X W) (F : Fan m) (a : Modification Y X) (y : Y.S)
    (i : Fin m) (u v : Y.S.presheaf.stalk y) : Prop where
  nonzero : u ≠ 0 ∧ v ≠ 0
  monomials : ∃ s t : X.S.presheaf.stalk (a.f y),
    LocalEquation D.S.divisor (a.f y) (atField X (a.f y) s) ∧
    LocalEquation D.A.divisor (a.f y) (atField X (a.f y) t) ∧
    a.f.stalkMap y s = u^(F.v i.castSucc).1*v^(F.v i.succ).1 ∧
    a.f.stalkMap y t = u^(F.v i.castSucc).2*v^(F.v i.succ).2

variable {i : Fin m} {u v : Y.S.presheaf.stalk y}

theorem ord_quad (l p r : Ray) (h : det l p = 1) (x y : ℤ)
    (hx : (l.1:ℤ)*x+p.1*y = r.1) (hy : (l.2:ℤ)*x+p.2*y = r.2) :
    x = det r p ∧ y = det l r := by
  unfold det at *
  constructor
  · linear_combination (p.2:ℤ)*hx - (p.1:ℤ)*hy - x*h
  · linear_combination (l.1:ℤ)*hy - (l.2:ℤ)*hx - y*h

theorem Cone.order (h : Cone D F a y i u v) {P : Prime Y} (hp : P.val ⤳ y)
    {r : Ray} (hr : Weight D a P r) :
    ord P (atField Y y u) = det r (F.v i.succ) ∧
    ord P (atField Y y v) = det (F.v i.castSucc) r := by
  obtain ⟨s,t,hs,ht,he,he'⟩ := h.monomials
  have aux {x : X.S.presheaf.stalk (a.f y)} {B : Divisor X} {n l w : ℕ}
      (hx : LocalEquation B (a.f y) (atField X (a.f y) x))
      (he : a.f.stalkMap y x = u^n*v^l)
      (hp' : PullbackCoeff a B P (w:ℝ)) :
      (n:ℤ)*BCHM.ord P (atField Y y u)+l*BCHM.ord P (atField Y y v) = w := by
    obtain ⟨U,hU,hx⟩ := hx
    have he' : BCHM.ord P (a.pull (atField X (a.f y) x)) = (w:ℤ) := by
      exact_mod_cast (hx.pullCoeff a P ((hp.map a.f.continuous).mem_open U.isOpen hU)).unique hp'
        D.dlt.1.2.1.1
    unfold atField BCHM.ord at *
    rw [← a.pull_stalk,he,map_mul,map_pow,map_pow,Scheme.ord_mul
      (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero h.nonzero.1))
      (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero h.nonzero.2)),
      Scheme.ord_pow,Scheme.ord_pow] at he'
    exact he'
  exact ord_quad _ _ _ (F.regular i) _ _ (aux hs he hr.1) (aux ht he' hr.2)

theorem nonneg_near {P : Prime Y} (hp : P.val ⤳ y) (hu : u ≠ 0) :
    0 ≤ ord P (atField Y y u) := by
  have he : atField Y P.val (Y.S.presheaf.stalkSpecializes hp u) = atField Y y u :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Y.S.presheaf.stalkSpecializes_comp
      (genericPoint_specializes P.val) hp)) u
  rw [← he]
  exact Scheme.ord_algebraMap_nonneg (fun hz => Scheme.algebraMap_functionField_ne_zero hu
    (he.symm.trans (by rw [hz,map_zero])))

theorem Cone.locate (h : Cone D F a y i u v) {P : Prime Y} (hp : P.val ⤳ y)
    {j : Fin (m+1)} (hr : Weight D a P (F.v j)) : j = i.castSucc ∨ j = i.succ := by
  obtain ⟨hu,hv⟩ := h.order hp hr
  have h₁ : i.castSucc ≤ j := by
    by_contra! hl
    have hlt := FanBase.positive F _ _ hl
    rw [show det (F.v j) (F.v i.castSucc) = -det (F.v i.castSucc) (F.v j) by unfold det;ring,
      ← hv,neg_pos] at hlt
    exact hlt.not_ge (nonneg_near hp h.nonzero.2)
  have h₂ : j ≤ i.succ := by
    by_contra! hl
    have hlt := FanBase.positive F _ _ hl
    rw [show det (F.v i.succ) (F.v j) = -det (F.v j) (F.v i.succ) by unfold det;ring,
      ← hu,neg_pos] at hlt
    exact hlt.not_ge (nonneg_near hp h.nonzero.1)
  have : i.castSucc.val+1 = i.succ.val := rfl
  omega

theorem Cone.equations (h : Cone D F a y i u v) (he : Realized C F a N E) :
    LocalEquation (E i.castSucc).divisor y (atField Y y u) ∧
    LocalEquation (E i.succ).divisor y (atField Y y v) := by
  have aux (P : Prime Y) (hp : P.val ⤳ y) :
      (E i.castSucc).divisor P = (ord P (atField Y y u):ℝ) ∧
      (E i.succ).divisor P = (ord P (atField Y y v):ℝ) := by
    by_cases hm : P ∈ Set.range E
    · obtain ⟨j,rfl⟩ := hm
      obtain ⟨hu,hv⟩ := h.order hp (he.weight j)
      rw [hu,hv]
      have hne : i.castSucc ≠ i.succ := ne_of_lt (Nat.lt_succ_self _ : i.castSucc < i.succ)
      have hf := F.regular i
      rcases h.locate hp (he.weight j) with rfl|rfl
      · rw [hf]
        simp [Prime.divisor,he.inj.eq_iff,hne.symm,det,mul_comm]
      rw [hf]
      simp [Prime.divisor,he.inj.eq_iff,hne,det,mul_comm]
    have hn (j) : E j ≠ P := fun e => hm ⟨j,e⟩
    obtain ⟨hu,hv⟩ := h.order hp (he.outside P hm)
    simp [hu,hv,det,Prime.divisor,hn]
  exact ⟨equation_of_generization _ _ (Scheme.algebraMap_functionField_ne_zero h.nonzero.1)
      (fun P hp => (aux P hp).1),
    equation_of_generization _ _ (Scheme.algebraMap_functionField_ne_zero h.nonzero.2)
      (fun P hp => (aux P hp).2)⟩

end BCHM.Comparison.FanBlowup
end
end

