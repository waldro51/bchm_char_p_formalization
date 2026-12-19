module

public import BCHM.Session1.BoundedAmple
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pulling back a birational system, and bounds on a single graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

private theorem pullRational (a : Modification Y X) (x : X.F) (y : Y.F)
    (h : RestrictsFunction a.f x y) : y = a.pull x := by
  obtain ⟨s,rfl,rfl⟩ := h
  have h := a.pull_stalk (genericPoint Y.S) s
  rw [← h]
  simp [RingHom.algebraMap_toAlgebra]

private theorem pullSections {H : Divisor X} {M : Divisor Y} (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hm : RestrictsCartier a.f H M) :
    ∃ u : Y.F, u ≠ 0 ∧ ∀ n : ℕ, ∀ s ∈ complete H n, u^n * a.pull s ∈ complete M n := by
  obtain ⟨_,_,t,v,⟨V,_,ht,_⟩,hv,h⟩ := hm
  have ht' := (map_ne_zero_iff a.pull a.pull.injective).mpr ht
  refine ⟨a.pull t / v,div_ne_zero ht' hv,fun n s hs => ?_⟩
  by_cases hs0 : s = 0
  · exact Or.inl (by rw [hs0,map_zero,mul_zero])
  have hs' := (map_ne_zero_iff a.pull a.pull.injective).mpr hs0
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero (pow_ne_zero n (div_ne_zero ht' hv)) hs')).mpr
  intro Q _
  obtain ⟨f,g,⟨U,hU,hf,he⟩,hg,hg0,hQ⟩ := h Q
  have hpos (P : Prime X) (hP : P.val ∈ U) : 0 ≤ ord P (f^n*s) := by
    have hi := (unroundedSectionTest H ⊤ n _ hs0).mp hs P trivial
    rw [he P hP, add_comm] at hi
    unfold ord at *
    rw [Scheme.ord_mul (pow_ne_zero _ hf) hs0,Scheme.ord_pow]
    exact_mod_cast hi
  have := primeStalkDVR hy Q
  have ho := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) _).mp
    (pullRegularGerm a hx U Q.val hU _ hpos)
  have hf' := (map_ne_zero_iff a.pull a.pull.injective).mpr hf
  have heq := pullRational a _ _ hg
  rw [map_div₀] at heq
  rw [map_mul,map_pow, Scheme.ord_mul (pow_ne_zero _ hf') hs', Scheme.ord_pow] at ho
  unfold ord at hQ ⊢
  rw [hQ, Scheme.ord_mul (pow_ne_zero n (div_ne_zero ht' hv)) hs', Scheme.ord_pow,
    Scheme.ord_div _ ht' hv, Scheme.ord_mul hv hg0, heq, Scheme.ord_div _ hf' ht']
  push_cast
  have hn : (0 : ℝ) ≤ (n : ℝ) * Scheme.ord (a.pull f) Q.val + Scheme.ord (a.pull s) Q.val :=
    by exact_mod_cast ho
  linarith only [hn]

private theorem graphRatio {H : Divisor X} {M : Divisor Y} {d : ℕ} {r : Fin d → X.F}
    (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hm : RestrictsCartier a.f H M) (he : Embedding H r) (x : Y.F) :
    ∀ᶠ n : ℕ in atTop, x ∈ ratios (complete M n) := by
  obtain ⟨u,hu,h⟩ := pullSections a hx hy hm
  filter_upwards [embeddingRatio hx he (a.pull.symm x)] with n hn
  obtain ⟨s,hs,t,ht,ht',hf⟩ := hn
  refine ⟨_,h n s hs,_,h n t ht,mul_ne_zero (pow_ne_zero _ hu)
    ((map_ne_zero_iff a.pull a.pull.injective).mpr ht'), ?_⟩
  rw [mul_div_mul_left _ _ (pow_ne_zero n hu), ← map_div₀, ← hf, RingEquiv.apply_symm_apply]

private theorem sectionAtPrime {M : Divisor Y} (hy : IsNormal Y.S)
    (hr : ∀ x : Y.F, ∀ᶠ n : ℕ in atTop, x ∈ ratios (complete M n))
    (P : Prime Y) (d : ℝ) :
    ∃ (n : ℕ) (s : Y.F), 0 < n ∧ s ≠ 0 ∧ s ∈ complete M n ∧
        d ≤ (ord P s : ℝ) + n*M P := by
  have := primeStalkDVR hy P
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk P.val)
  let x := algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField v
  obtain ⟨m,hm⟩ := exists_nat_gt d
  have hx : x ≠ 0 := Scheme.algebraMap_functionField_ne_zero hv.ne_zero
  obtain ⟨n,hn,t,ht,s,hs,hs',h⟩ := ((eventually_gt_atTop 0).and (hr (x^m)⁻¹)).exists
  have ht' : t ≠ 0 := by
    intro h0
    rw [h0,zero_div] at h
    exact inv_ne_zero (pow_ne_zero _ hx) h
  have hh := (unroundedSectionTest _ _ _ _ ht').mp ht P trivial
  have ho := congrArg (fun z => Scheme.ord z P.val) h
  change Scheme.ord ((x^m)⁻¹) P.val = Scheme.ord (t/s) P.val at ho
  rw [Scheme.ord_inv,Scheme.ord_pow, Scheme.ord_div _ ht' hs',
    show Scheme.ord x P.val = 1 from Scheme.ord_algebraMap_irreducible hv,mul_one] at ho
  refine ⟨n,s,hn,hs',hs,?_⟩
  have hcast : -(m : ℝ) = (ord P t : ℝ) - ord P s := by exact_mod_cast ho
  linarith only [hcast,hm,hh]

theorem graphDomination {H : Divisor X} {M : Divisor Y} {d : ℕ} {r : Fin d → X.F}
    (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hm : RestrictsCartier a.f H M) (he : Embedding H r) (G : Divisor Y) :
    ∃ c : ℕ, 0 < c ∧ ∃ z ∈ complete (c • M - G) 1, z ≠ 0 := by
  have hr := graphRatio a hx hy hm he
  have hs (S : Finset (Prime Y)) :
      ∃ (c : ℕ) (z : Y.F), 0 < c ∧ z ≠ 0 ∧ z ∈ complete M c ∧
        ∀ P ∈ S, G P ≤ (ord P z : ℝ) + c*M P := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨n,hn,_,_,t,ht,ht',_⟩ := ((eventually_gt_atTop 0).and (hr 1)).exists
      exact ⟨n,t,hn,ht',ht,by simp⟩
    | @insert P S _ ih =>
      obtain ⟨n,t,hn,ht,ht',h₁⟩ := sectionAtPrime hy hr P (G P)
      obtain ⟨m,s,hm,hs,hs',h₂⟩ := ih
      refine ⟨n+m,t*s,Nat.add_pos_left hn _,mul_ne_zero ht hs,sectionMul M ⊤ _ _ _ _ ht' hs',
        fun Q hQ => ?_⟩
      have h₃ := (unroundedSectionTest _ _ _ _ ht).mp ht' Q trivial
      have h₄ := (unroundedSectionTest _ _ _ _ hs).mp hs' Q trivial
      unfold ord at h₁ h₂ h₃ h₄ ⊢
      rw [Scheme.ord_mul ht hs,Int.cast_add,Nat.cast_add]
      rcases Finset.mem_insert.mp hQ with rfl|hQ
      · linarith only [h₁,h₄]
      · linarith only [h₂ Q hQ,h₃]
  obtain ⟨c,z,hc,hz,hz',h⟩ := hs G.support
  refine ⟨c,hc,z,(unroundedSectionTest _ _ _ _ hz).mpr ?_,hz⟩
  intro P _
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]
  by_cases hp : G P = 0
  · rw [hp,sub_zero]
    exact (unroundedSectionTest _ _ _ _ hz).mp hz' P trivial
  linarith only [h P (Finsupp.mem_support_iff.mpr hp)]

private theorem eventualEquations {n : ℕ} (I : Ideal (Poly n k)) :
    ∀ᶠ B : ℕ in atTop, Equations I B := by
  obtain ⟨m,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have hd : ∀ᶠ B : ℕ in atTop, ∀ i, (s i).totalDegree ≤ B :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop m,hd] with B hB hb
  let t (i : Fin B) : Poly n k := if h : i.val < m then s ⟨i,h⟩ else 0
  refine ⟨t,fun i => ?_,?_⟩
  · unfold t
    split
    · exact hb _
    · simp
  · rw [← hs]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.castLE hB,by simp [t]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      unfold t
      split
      · exact Submodule.subset_span (Set.mem_range_self _)
      · exact zero_mem _

theorem eventuallyBoundedGraph {m n : ℕ} (a : Modification Y X)
    (s : Fin n → X.F) (t : Fin m → Y.F) : ∀ᶠ B : ℕ in atTop, BoundedGraph a s t B := by
  unfold BoundedGraph
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let r := Fin.append (fun l => a.pull (s l / s i)) (fun l => t l / t j)
  filter_upwards [eventualEquations (RingHom.ker
    (MvPolynomial.aeval r : Poly (n+m) k →ₐ[k] Y.F).toRingHom)] with B hB
  exact ⟨r,Fin.append_left _ _,Fin.append_right _ _,hB⟩

end BCHM.Bounded
end
end
