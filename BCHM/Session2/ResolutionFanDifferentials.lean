module

public import BCHM.Types.Comparison
public import BCHM.Session2.ResolutionFanGenerators
public import BCHM.Session3.GStepsDifferentials
import BCHM.Session3.ParameterForms
import Mathlib.Tactic.FieldSimp

/-! Logarithmic determinants of a chart whose two coordinates
are monomial ratios of the old parameters. -/

@[expose] public section
noncomputable section
open IsLocalRing KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

open Graphs
variable {k K R S : Type u} [Field k] [Field K] [CommRing R] [CommRing S]
  [Algebra k K] [Algebra k R] [Algebra R K] [IsScalarTower k R K] [Algebra S K]
  [Algebra R S] [IsScalarTower R S K] {n : ℕ}

theorem logRatio {V : Submodule S (KaehlerDifferential k K)}
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : logIntegral V 1 x)
    (g : logIntegral V 1 y) {m l : ℕ} (e : x^m = y^l*z) : logIntegral V 1 z := by
  have hz : z = x^(m:ℤ)*y^(-(l:ℤ)) := by
    rw [zpow_neg,zpow_natCast,zpow_natCast,e,mul_comm (y^l),mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero l hy),mul_one]
  rw [hz]
  exact logIntegral.mul (zpow_ne_zero _ hx) (zpow_ne_zero _ hy) (h.zpow hx _) (g.zpow hy _)

theorem usualDerivative {V : Submodule S (KaehlerDifferential k K)}
    {x : S} (hx : logIntegral V 1 (algebraMap S K x)) :
    D k K (algebraMap S K x) ∈ V := by
  by_cases h : algebraMap S K x = 0
  · rw [h,map_zero];exact V.zero_mem
  have hl := V.smul_mem x hx
  rwa [← IsScalarTower.algebraMap_smul K,smul_smul,one_div,mul_inv_cancel₀ h,one_smul] at hl

theorem baseDerivative (g : Fin n → R) (hg : Submodule.span R (Set.range fun i => D k R (g i)) = ⊤)
    {V : Submodule S (KaehlerDifferential k K)}
    (h : ∀ i, D k K (algebraMap R K (g i)) ∈ V) (x : R) :
    D k K (algebraMap R K x) ∈ V := by
  rw [← KaehlerDifferential.map_D k k R K]
  have hm : D k R x ∈ Submodule.span R (Set.range fun i => D k R (g i)) := by rw [hg];trivial
  generalize D k R x = y at hm ⊢
  induction hm using Submodule.span_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi;rw [KaehlerDifferential.map_D];exact h i
  | zero => rw [map_zero];exact V.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add];exact V.add_mem h₁ h₂
  | smul c _ _ h =>
    rw [map_smul,← IsScalarTower.algebraMap_smul K,IsScalarTower.algebraMap_apply R S K,
      IsScalarTower.algebraMap_smul]
    exact V.smul_mem _ h

omit [Algebra k R] [IsScalarTower k R K] in
theorem generated.derivative {V : Submodule S (KaehlerDifferential k K)}
    {u v : S} (hg : generated (algebraMap R S) u v) (h : ∀ x, D k K (algebraMap R K x) ∈ V)
    (hu : logIntegral V 1 (algebraMap S K u)) (hv : logIntegral V 1 (algebraMap S K v)) (x : S) :
    D k K (algebraMap S K x) ∈ V := by
  have hi (a : S) (ha : a ∈ Algebra.adjoin R ({u,v} : Set S)) :
      D k K (algebraMap S K a) ∈ V := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases (show a = u ∨ a = v from ha) with rfl | rfl
      · exact usualDerivative hu
      · exact usualDerivative hv
    | algebraMap r => rw [← IsScalarTower.algebraMap_apply R S K];exact h _
    | add _ _ _ _ ha hb => rw [map_add,map_add];exact V.add_mem ha hb
    | mul _ _ _ _ ha hb =>
      rw [map_mul,Derivation.leibniz,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
      exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  obtain ⟨d,hd,hdu,hxd⟩ := hg x
  have H := hi _ hxd
  rw [map_mul,Derivation.leibniz,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul] at H
  have hm := (V.add_mem_iff_right (V.smul_mem x (hi d hd))).mp H
  obtain ⟨b,hb⟩ := hdu.exists_left_inv
  have hm' := V.smul_mem b hm
  rwa [smul_smul,hb,one_smul] at hm'

theorem integralColumn (f g : Fin n → KaehlerDifferential k K)
    (h : ∀ i, g i ∈ Submodule.span S (Set.range f)) :
    ∃ c : S, exteriorPower.ιMulti K n g = algebraMap S K c • exteriorPower.ιMulti K n f := by
  have hv (q : Fin n → Fin n) : ∃ c : S, (1 : K) • exteriorPower.ιMulti K n (f ∘ q) =
      algebraMap S K c • exteriorPower.ιMulti K n f := by
    by_cases hq : Function.Injective q
    · let e := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq)
      refine ⟨((Equiv.Perm.sign e).val : S),?_⟩
      change (1 : K) • exteriorPower.ιMulti K n (f ∘ e) = _
      rw [one_smul,AlternatingMap.map_perm,Units.smul_def,map_intCast,Int.cast_smul_eq_zsmul]
    · have h' : ¬ Function.Injective (f ∘ q) := fun hi => hq (fun _ _ he => hi (congrArg f he))
      exact ⟨0,by rw [AlternatingMap.map_eq_zero_of_not_injective _ _ h'];simp⟩
  obtain ⟨c,hc⟩ := integral_determinants f 1 _ hv _ h
  exact ⟨c,(one_smul _ _).symm.trans hc⟩

theorem logarithmicChange {s t : R} {u v : S} {r p : Ray}
    (hs : algebraMap R K s ≠ 0) (ht : algebraMap R K t ≠ 0)
    (hu : algebraMap R S s^p.2 = algebraMap R S t^p.1*u)
    (hv : algebraMap R S t^r.1 = algebraMap R S s^r.2*v) (hg : generated (algebraMap R S) u v)
    (x : Fin n → R) (i j : Fin n) (hij : i ≠ j) (hi : x i = s) (hj : x j = t)
    (hx : Submodule.span R (Set.range fun a => D k R (x a)) = ⊤)
    (y : Fin n → S) (l : Fin n) (hl : y l = u) :
    ∃ c : S, (algebraMap S K u)⁻¹ •
      exteriorPower.ιMulti K n (fun a => D k K (algebraMap S K (y a))) =
      (algebraMap S K c * (algebraMap R K s * algebraMap R K t)⁻¹) •
      exteriorPower.ιMulti K n (fun a => D k K (algebraMap R K (x a))) := by
  let f (a : Fin n) := (if a = i then (algebraMap R K s)⁻¹ else 1) *
    (if a = j then (algebraMap R K t)⁻¹ else 1)
  let g (a : Fin n) := f a • D k K (algebraMap R K (x a))
  let V := Submodule.span S (Set.range g)
  have hm (a) : g a ∈ V := Submodule.subset_span ⟨_,rfl⟩
  have hs' : logIntegral V 1 (algebraMap R K s) := by
    simpa [logIntegral,g,f,hij,hi] using hm i
  have ht' : logIntegral V 1 (algebraMap R K t) := by
    simpa [logIntegral,g,f,hij.symm,hj] using hm j
  have hu' : logIntegral V 1 (algebraMap S K u) := by
    refine logRatio hs ht hs' ht' (m := p.2) (l := p.1) ?_
    simpa only [map_pow,map_mul,← IsScalarTower.algebraMap_apply R S K]
      using congrArg (algebraMap S K) hu
  have hv' : logIntegral V 1 (algebraMap S K v) := by
    refine logRatio ht hs ht' hs' (m := r.1) (l := r.2) ?_
    simpa only [map_pow,map_mul,← IsScalarTower.algebraMap_apply R S K]
      using congrArg (algebraMap S K) hv
  have h (a) : D k K (algebraMap R K (x a)) ∈ V := by
    by_cases ha : a = i
    · rw [ha,hi,IsScalarTower.algebraMap_apply R S K]
      rw [IsScalarTower.algebraMap_apply R S K] at hs'
      exact usualDerivative hs'
    by_cases hb : a = j
    · rw [hb,hj,IsScalarTower.algebraMap_apply R S K]
      rw [IsScalarTower.algebraMap_apply R S K] at ht'
      exact usualDerivative ht'
    simpa [g,f,ha,hb] using hm a
  let d (a : Fin n) := if a = l then (algebraMap S K u)⁻¹ else 1
  have hy (a : Fin n) : d a • D k K (algebraMap S K (y a)) ∈ V := by
    by_cases ha : a = l
    · simpa [logIntegral,d,ha,hl] using hu'
    simpa [d,ha] using hg.derivative (baseDerivative x hx h) hu' hv' (y a)
  obtain ⟨c,hc⟩ := integralColumn g _ hy
  refine ⟨c,?_⟩
  unfold g at hc
  rw [AlternatingMap.map_smul_univ,AlternatingMap.map_smul_univ,smul_smul] at hc
  have hd : ∏ a, d a = (algebraMap S K u)⁻¹ := by simp [d]
  have hprod : ∏ a, f a = (algebraMap R K s * algebraMap R K t)⁻¹ := by
    unfold f
    rw [Finset.prod_mul_distrib,mul_inv]
    simp
  rwa [hd,hprod] at hc

end BCHM.Comparison.FanBlowup
end
end

