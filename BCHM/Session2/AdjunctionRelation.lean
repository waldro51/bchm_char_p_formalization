module

public import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.Sections
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Real relations between Cartier equations survive restriction

A zero real relation on a neighbourhood can be tested using integer
relations. The corresponding product of rational functions is a unit
at the point and remains so after pullback.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y : Variety k} {f : Y.S ⟶ X.S} {r : ℕ}

private theorem restrictZpow {a : X.F} {b : Y.F} (h : RestrictsFunction f a b) (hb : b ≠ 0)
    (m : ℤ) : RestrictsFunction f (a ^ m) (b ^ m) := by
  cases m with
  | ofNat n => simpa using Comparison.restrictPow h n
  | negSucc n =>
    simpa [zpow_negSucc] using Session1.restrict_inv (Comparison.restrictPow h (n+1))
      (pow_ne_zero _ hb)

theorem restrictProd (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, RestrictsFunction f (a i) (b i)) (hb : ∀ i, b i ≠ 0)
    (m : Fin r → ℤ) (S : Finset (Fin r)) :
    RestrictsFunction f (∏ i ∈ S, a i ^ m i) (∏ i ∈ S, b i ^ m i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨1,map_one _,map_one (f.stalkMap _).hom⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Session1.restrict_mul (restrictZpow (h i) (hb i) _) ih

theorem integralOrder (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (m : Fin r → ℤ)
    (hm : ∀ i, φ (c i) = m i) (t : Fin r → X.F) (ht : ∀ i, t i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (t i) : ℝ)) = (ord P (∏ i, t i ^ m i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ht i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hm, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

theorem relationOrder (hx : IsNormal X.S) (c : Fin r → ℝ) (Q : Prime Y)
    (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (hz' : ∀ P : Prime X, P.val ⤳ f Q.val → (∑ i, c i * (ord P (a i) : ℝ)) = 0) :
    (∑ i, c i * (ord Q (b i) : ℝ)) = 0 := by
  by_contra hn
  let y := ∑ i, c i * (ord Q (b i) : ℝ)
  obtain ⟨φ,m,hφ,hm⟩ := integerFunctional c {|y|} (by simp [y,hn])
  let t := ∏ i, a i ^ m i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (h i).1
  have hgen (P : Prime X) (hp : P.val ⤳ f Q.val) : ord P t = 0 := by
    have h' := integralOrder c φ m hm a (fun i => (h i).1) P
    rw [hz' P hp,map_zero] at h'
    exact_mod_cast h'.symm
  obtain ⟨V,hv,_,hv'⟩ := equation_of_generization (0 : Divisor X) (f Q.val) ht
    (fun P hp => by rw [hgen P hp,Finsupp.zero_apply,Int.cast_zero])
  have hz (P : Prime X) (hp : P.val ∈ V) : ord P t = 0 := by
    have h' := hv' P hp
    rw [Finsupp.zero_apply] at h'
    exact_mod_cast h'.symm
  obtain ⟨u,hu',he'⟩ := Session1.germ_unit_of_order_zero hx hv t ht hz
  have hres := Session1.restrict_germ f Q.val u
  rw [he'] at hres
  have hp := Session1.restrict_unique
    (restrictProd a b (fun i => (h i).2.1) (fun i => (h i).2.2) m Finset.univ) hres
  have hzero : φ y = 0 := by
    unfold y
    rw [integralOrder c φ m hm b (fun i => (h i).2.2) Q, hp, ord,
      Scheme.ord_algebraMap_eq_zero_of_isUnit (hu'.map (f.stalkMap Q.val).hom), Int.cast_zero]
  have hy := hφ _ (Finset.mem_singleton_self _)
  rcases le_total 0 y with h|h
  · simp [abs_of_nonneg h,hzero] at hy
  · simp [abs_of_nonpos h,hzero] at hy

theorem properZero (hx : IsNormal X.S) (c : Fin r → ℝ) (A : Fin r → Divisor X)
    (hA : (0 : Divisor X) = ∑ i, c i • A i) (Q : Prime Y)
    (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, LocalEquation (A i) (f Q.val) (a i) ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0) :
    (∑ i, c i * (ord Q (b i) : ℝ)) = 0 := by
  choose U hu he using fun i => (h i).1
  refine relationOrder hx c Q a b (f := f) (fun i => ⟨(he i).1,(h i).2⟩) (fun P hp => ?_)
  have h' := congrArg (fun D : Divisor X => D P) hA
  simp only [Finsupp.zero_apply, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at h'
  rw [h']
  exact Finset.sum_congr rfl fun i _ => by rw [(he i).2 P (hp.mem_open (U i).isOpen (hu i))]

theorem compareOrder {s : ℕ} (hx : IsNormal X.S) (c : Fin r → ℝ) (d : Fin s → ℝ)
    (Q : Prime Y) (a : Fin r → X.F) (b : Fin r → Y.F) (u : Fin s → X.F) (v : Fin s → Y.F)
    (ha : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (hu : ∀ i, u i ≠ 0 ∧ RestrictsFunction f (u i) (v i) ∧ v i ≠ 0)
    (he : ∀ P : Prime X, P.val ⤳ f Q.val →
      (∑ i, c i * (ord P (a i) : ℝ)) = ∑ i, d i * (ord P (u i) : ℝ)) :
    (∑ i, c i * (ord Q (b i) : ℝ)) = ∑ i, d i * (ord Q (v i) : ℝ) := by
  have h : ∑ i, Fin.append c (fun j => -d j) i *
      (ord Q (Fin.append b v i) : ℝ) = 0 := by
    apply relationOrder hx _ Q (Fin.append a u) (Fin.append b v) (f := f)
    · intro i
      cases i using Fin.addCases
      · simpa using ha _
      · simpa using hu _
    · intro P hp
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul,
        Finset.sum_neg_distrib, he P hp,add_neg_cancel]
  simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg,sub_eq_zero] using h

end BCHM.Adjunction
end
end
