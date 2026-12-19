module

public import BCHM.Session5.DesDominant
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Local equations for an actual pullback along a surjection. Integer
relations suffice to show that the pullback respects local equality. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W V U : Variety k} {f : W.S ⟶ V.S}
variable {D H : Divisor V} {G L : Divisor W}

lemma properAdd (h : ProperRestriction f D G) (h' : ProperRestriction f H L) :
    ProperRestriction f (D + H) (G + L) := by simpa using properLinear h h' 1

lemma properSub (h : ProperRestriction f D G) (h' : ProperRestriction f H L) :
    ProperRestriction f (D - H) (G - L) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using properLinear h h' (-1)

lemma properNat (h : ProperRestriction f D G) (m : ℕ) :
    ProperRestriction f (m • D) (m • G) := by
  have h0 : ProperRestriction f 0 0 := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
    by simp, fun _ => ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩⟩
  simpa only [zero_add, Nat.cast_smul_eq_nsmul] using properLinear h0 h m

lemma integerOrder {r : ℕ} (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ)
    (hn : ∀ i, φ (c i) = n i) (t : Fin r → X.F) (ht : ∀ i, t i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (t i) : ℝ)) = (ord P (∏ i, t i ^ n i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ht i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hn, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

lemma properAtZero (hs : Function.Surjective f) (hv : IsNormal V.S)
    (h : ProperRestriction f D G) (F : Prime W) (O : V.S.Opens)
    (ho : f F.val ∈ O) (h0 : ∀ P : Prime V, P.val ∈ O → D P = 0) : G F = 0 := by
  by_contra hne
  obtain ⟨r, c, A, _, hD, hG⟩ := h
  obtain ⟨a, b, hab, he⟩ := hG F
  choose B hb hB using fun i => (hab i).1
  let U : V.S.Opens := ⟨⋂ i, (B i : Set V.S), isOpen_iInter_of_finite fun i => (B i).isOpen⟩
  obtain ⟨φ, n, hp, hn⟩ := integerFunctional c {|G F|} (by simp [hne])
  let t := ∏ i, a i ^ n i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hB i).1
  have hz (P : Prime V) (hP : P.val ∈ O ⊓ U) : ord P t = 0 := by
    have hsum : (∑ i, c i * (ord P (a i) : ℝ)) = 0 := by
      rw [← h0 P hP.1, hD, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finsupp.smul_apply, smul_eq_mul, (hB i).2 P (Set.mem_iInter.mp hP.2 i)]
    have hz := integerOrder c φ n hn a (fun i => (hB i).1) P
    rw [hsum, map_zero] at hz
    exact_mod_cast hz.symm
  obtain ⟨u, hu, heq⟩ := Session1.germ_unit_of_order_zero hv (V := O ⊓ U)
    (x := f F.val) ⟨ho,Set.mem_iInter.mpr hb⟩ t ht hz
  obtain ⟨ψ, hψ, H⟩ := inducedFieldMap hs
  have hprod : (∏ i, b i ^ n i) = ψ t := by
    simp only [t, map_prod, map_zpow₀]
    exact Finset.prod_congr rfl fun i _ => by rw [hψ _ _ (hab i).2.1]
  have hφ : φ (G F) = 0 := by
    rw [he, integerOrder c φ n hn b (fun i => (hab i).2.2) F, hprod,
      ← heq, H, ord, Scheme.ord_algebraMap_eq_zero_of_isUnit
        (hu.map (f.stalkMap F.val).hom), Int.cast_zero]
  have hpos := hp _ (Finset.mem_singleton_self _)
  rcases le_total 0 (G F) with h|h
  · simp [abs_of_nonneg h,hφ] at hpos
  · simp [abs_of_nonpos h,hφ] at hpos

lemma properUnique (hs : Function.Surjective f) (hv : IsNormal V.S)
    (h : ProperRestriction f D G) (h' : ProperRestriction f D L) : G = L :=
  Finsupp.ext fun F => sub_eq_zero.mp (properAtZero hs hv (properSub h h') F ⊤ trivial
    fun _ _ => by simp)

lemma properFrame (hs : Function.Surjective f) (hv : IsNormal V.S)
    (h : ProperRestriction f D G) (φ : V.F →+* W.F)
    (hφ : ∀ t s, RestrictsFunction f t s ↔ φ t = s) {x : W.S} {u : V.F}
    (ht : LocalEquation D (f x) u) : LocalEquation G x (φ u) := by
  obtain ⟨O, ho, hu, he⟩ := ht
  have hu' := (map_ne_zero φ).mpr hu
  obtain ⟨A, ha, _⟩ := principalExists u hu
  obtain ⟨B, hb, _⟩ := principalExists (X := W) _ hu'
  have h' : ProperRestriction f A B :=
    ⟨1, fun _ => 1, fun _ => A, fun _ _ => ⟨⊤,u,trivial,hu,fun P _ => ha.2 P⟩, by simp,
      fun F => ⟨fun _ => u, fun _ => φ u, fun _ =>
        ⟨⟨⊤,trivial,hu,fun P _ => ha.2 P⟩, (hφ _ _).mpr rfl, hu'⟩, by simp [hb.2 F]⟩⟩
  refine ⟨f ⁻¹ᵁ O, ho, hu', fun F hp => ?_⟩
  rw [← hb.2 F]
  exact sub_eq_zero.mp (properAtZero hs hv (properSub h h') F O hp
    fun P hP => by rw [Finsupp.sub_apply, he P hP, ha.2 P, sub_self])

lemma properCartier (hs : Function.Surjective f) (hv : IsNormal V.S)
    (h : ProperRestriction f D G) (hd : Cartier D) : Cartier G := by
  obtain ⟨φ,hφ,_⟩ := surjectiveFieldMap hs
  apply Session1.cartier_of_frames
  intro x
  obtain ⟨u, hu⟩ := Session1.frames_of_cartier hd (f x)
  exact ⟨φ u, properFrame hs hv h φ hφ hu⟩

lemma properRestricts (hs : Function.Surjective f) (hv : IsNormal V.S)
    (h : ProperRestriction f D G) (hd : Cartier D) : RestrictsCartier f D G := by
  obtain ⟨φ,hφ,_⟩ := surjectiveFieldMap hs
  obtain ⟨u, hu⟩ := Session1.frames_of_cartier hd (f (genericPoint W.S))
  have hu0 : u ≠ 0 := by obtain ⟨_,_,h0,_⟩ := hu; exact h0
  have hu' := (map_ne_zero φ).mpr hu0
  refine ⟨hd, properCartier hs hv h hd, u, φ u, hu, hu', fun P => ?_⟩
  obtain ⟨t, ht⟩ := Session1.frames_of_cartier hd (f P.val)
  obtain ⟨O, ho, ht', he⟩ := properFrame hs hv h φ hφ ht
  refine ⟨t, φ t / φ u, ht, (hφ _ _).mpr (map_div₀ _ _ _), div_ne_zero ht' hu', ?_⟩
  rw [mul_div_cancel₀ _ hu', he P ho]

end BCHM.NV
end
end
