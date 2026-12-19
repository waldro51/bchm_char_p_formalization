module

public import BCHM.Session1.BoundedAmple
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Translate an equation on a projective chart to a divisor with the
prescribed multiplicity and disjointness conditions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
variable {k : Type u} [Field k] {X : Variety k} {P : Prime X} {D : Divisor X}
    {s : X.F} {x : X.S} {d : ℕ}

theorem divisor (hs : s ≠ 0) (h : IsSection D ⊤ 1 s) (hx : GeneratesAt D 1 s x)
    (hp : 1 ≤ (ord P s : ℝ) + D P) :
    ∃ G, LinEq G D ∧ P.divisor ≤ G ∧ x ∉ support G := by
  obtain ⟨A,ha,_⟩ := principalExists s hs
  refine ⟨A + D,⟨s,by rwa [add_sub_cancel_right]⟩,fun Q => ?_,?_⟩
  · rw [Finsupp.add_apply,ha.2]
    by_cases he : P = Q
    · subst Q
      simpa [Prime.divisor] using hp
    simpa [Prime.divisor,he] using (unroundedSectionTest _ _ _ _ hs).mp h Q trivial
  obtain ⟨_,V,hV,hg⟩ := hx
  intro h
  obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp h
  have hQV : Q.val ∈ V := (specializes_iff_mem_closure.mpr hx).mem_open V.isOpen hV
  apply Finsupp.mem_support_iff.mp hQ
  simpa [ha.2] using hg Q hQV

theorem powerGenerates (hx : GeneratesAt D 1 s x) (d : ℕ) :
    GeneratesAt (d • D) 1 (s^d) x := by
  obtain ⟨hs,V,hV,hv⟩ := hx
  refine ⟨pow_ne_zero d hs,V,hV,fun Q hQ => ?_⟩
  have h := hv Q hQ
  simp only [ord, Nat.cast_one, one_mul] at h
  simp only [ord,Scheme.ord_pow,Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,← mul_add,h,mul_zero]

theorem missingChart (hc : Cartier D) (hs : s ≠ 0) (h : IsSection D ⊤ 1 s)
    (hx : GeneratesAt D 1 s x) (hp : ¬GeneratesAt D 1 s P.val) :
    ∃ G, LinEq G D ∧ P.divisor ≤ G ∧ x ∉ support G := by
  apply divisor hs h hx
  have h₀ : 0 ≤ (ord P s : ℝ) + D P := by
    simpa using (unroundedSectionTest _ _ _ _ hs).mp h P trivial
  have h₁ : (ord P s : ℝ) + D P ≠ 0 := fun e =>
    hp (Bounded.generatesAtPrime hs (by simpa using e))
  have h₂ := lt_of_le_of_ne h₀ h₁.symm
  obtain ⟨U,a,hu,_,he⟩ := hc P.val
  rw [he P hu] at h₂ ⊢
  have hz : (0 : ℤ) < ord P s + ord P a := by exact_mod_cast h₂
  exact_mod_cast (show (1 : ℤ) ≤ ord P s + ord P a by omega)

theorem withEquation (hn : IsNormal X.S) (hx : GeneratesAt D 1 s x)
    (hp : GeneratesAt D 1 s P.val) {U : X.S.Opens} [Nonempty U] (hP : P.val ∈ U)
    (r : Γ(X.S,U)) (hr : x ∈ X.S.basicOpen r) (hr' : P.val ∉ X.S.basicOpen r)
    (h : IsSection D ⊤ 1 (s * X.S.germToFunctionField U r)) :
    ∃ G, LinEq G D ∧ P.divisor ≤ G ∧ x ∉ support G := by
  have hu := (X.S.mem_basicOpen r x (X.S.basicOpen_le _ hr)).mp hr
  have hr0 : X.S.germToFunctionField U r ≠ 0 := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le _ hr)]
    exact Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  have hne := mul_ne_zero hx.1 hr0
  apply divisor hne h
  · obtain ⟨hs,V,hV,hv⟩ := hx
    refine ⟨hne,V ⊓ X.S.basicOpen r,⟨hV,hr⟩,fun Q hQ => ?_⟩
    have h₀ := Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((X.S.mem_basicOpen _ _ (X.S.basicOpen_le _ hQ.2)).mp hQ.2)
    rw [X.S.algebraMap_germ_eq_germToFunctionField] at h₀
    rw [ord,Scheme.ord_mul hs hr0,h₀,add_zero]
    exact hv Q hQ.1
  have := primeStalkDVR hn P
  have hn' : X.S.presheaf.germ U P.val hP r ≠ 0 := by
    intro hz
    apply hr0
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hP,hz,map_zero]
  have hm := (Scheme.mem_maximalIdeal_iff_one_le_ord hn').mp
    (show X.S.presheaf.germ U P.val hP r ∈ IsLocalRing.maximalIdeal _ from
      fun he => hr' ((X.S.mem_basicOpen _ _ hP).mpr he))
  rw [X.S.algebraMap_germ_eq_germToFunctionField] at hm
  obtain ⟨hs,V,hV,hv⟩ := hp
  have h' := hv P hV
  rw [ord,Scheme.ord_mul hs hr0,Int.cast_add]
  rw [ord,Nat.cast_one,one_mul] at h'
  linarith only [h', show (1 : ℝ) ≤ (X.S.ord (X.S.germToFunctionField U r) P.val : ℝ) by
    exact_mod_cast hm]

end BCHM.NR.Projection
end
