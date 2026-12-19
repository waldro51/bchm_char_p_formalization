module

public import BCHM.Session2.LeadingMap
import BCHM.Session2.Shifts
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regrade leading terms for a wall. If div(t) = dP − eE and w is a
uniformizer, the unit w^e t controls the correction to the rational
frame on the target. This also handles weights not divisible by e. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Leading
open BCHM.Residues
attribute [local instance] FiniteCover.topNonempty
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X}
  {P : Divisor X} {ι : Y.S ⟶ X.S} {t w : X.F} {H : Divisor Y} {d e : ℕ}

theorem uniformizer (hx : IsNormal X.S) (L : Prime X) : ∃ w : X.F, w ≠ 0 ∧ ord L w = 1 := by
  have := primeDVR hx L
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk L.val)
  exact ⟨_, Scheme.algebraMap_functionField_ne_zero hv.ne_zero,
    Scheme.ord_algebraMap_irreducible hv⟩

private theorem unitResidue (hx : IsNormal X.S) (hι : ι (genericPoint Y.S) = L.val)
    (hw : w ≠ 0) (ho : ord L w = 1) (hP : P L = 0)
    (ht : Principal (d • P - e • L.divisor) t) :
    ∃ v : Y.F, v ≠ 0 ∧ RestrictsFunction ι (w^e*t) v ∧
      RestrictsFunction ι (w^e*t)⁻¹ v⁻¹ := by
  have h : ord L (w^e*t) = 0 := by
    have h' := ht.2 L
    simp [hP,Prime.divisor] at h'
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hw) ht.1,Scheme.ord_pow,
      show Scheme.ord w L.val = 1 from ho,mul_one]
    suffices h'' : (e : ℝ) + (ord L t : ℝ) = 0 by exact_mod_cast h''
    linarith
  have hn := mul_ne_zero (pow_ne_zero e hw) ht.1
  have := primeDVR hx L
  have hu : Reg L.val (w^e*t) := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr h.ge
  have hi : Reg L.val (w^e*t)⁻¹ :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (by
      rw [Scheme.ord_inv,show Scheme.ord _ L.val = 0 from h]; simp)
  rw [← hι] at hu hi
  obtain ⟨u,hu⟩ := hu
  obtain ⟨b,hb⟩ := hi
  let φ := (ι.stalkMap (genericPoint Y.S)).hom
  have he : φ u * φ b = 1 := by
    rw [← map_mul]
    apply (congrArg φ _).trans (map_one _)
    apply IsFractionRing.injective _ X.S.functionField
    rw [map_mul, hu, hb, mul_inv_cancel₀ hn, map_one]
  exact ⟨φ u, left_ne_zero_of_mul_eq_one he, ⟨u,hu,rfl⟩, b,hb,
    (inv_eq_of_mul_eq_one_right he).symm⟩

private theorem scaleUp (L : Prime X) (ht : Principal (d • P - e • L.divisor) t)
    (n : ℕ) : Principal ((n*d) • P - (n*e) • L.divisor) (t^n) := by
  rw [mul_smul,mul_smul,← smul_sub]
  exact principalPow ht n

theorem wall (hx : IsNormal X.S) [IsAffine X.S] (L : Prime X)
    (hι : ι (genericPoint Y.S) = L.val) (hπ : ProjectiveOver ι) (hy : IsNormal Y.S)
    (hP : P L = 0) (hd : 0 < d) (he : 0 < e)
    (ht : LinEq (d • P) (e • L.divisor))
    (hu : ∀ (i : ℤ) f s, f ∈ Sections (i • P) → RestrictsFunction ι f s →
      s ∈ Sections (i • H))
    (m : ℕ) (hm : 0 < m)
    (hg : ∀ y : Y.S, ∃ f ∈ Sections (m • P), ∃ b, RestrictsFunction ι f b ∧ GeneratesAt H m b y) :
    FinitelyGeneratedOver (𝟙 X.S) L.divisor := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨w,hw,ho⟩ := uniformizer hx L
  obtain ⟨v,hv,hr,hi⟩ := unitResidue hx hι hw ho hP ht
  obtain ⟨J,hJ,_⟩ := principalExists v hv
  let G := (e : ℝ)⁻¹ • (d • H - J)
  have hG (Q : Prime Y) : e * G Q = d * H Q - (ord Q v : ℝ) := by
    simp only [G,Finsupp.smul_apply,smul_eq_mul,Finsupp.sub_apply,nsmul_eq_mul,hJ.2]
    exact mul_inv_cancel_left₀ (by positivity) _
  have hup (n : ℕ) (s : X.F) (hs : s ∈ Sections (n • L.divisor)) (b : Y.F)
      (hb : RestrictsFunction ι (w^n*s) b) : b ∈ Sections (n • G) := by
    have hsec : s^e/t^n ∈ Sections ((n*d) • P) := by
      intro y
      apply principalReturn (scaleUp L ht n)
      rw [Nat.mul_comm n e,mul_smul]
      exact localPow (hs y) _
    have hres : RestrictsFunction ι (s^e/t^n) (b^e*(v⁻¹)^n) := by
      have eq : s^e/t^n = (w^n*s)^e * ((w^e*t)⁻¹)^n := by
        rw [mul_pow, inv_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n e]
        field_simp [ht.1]
      rw [eq]
      exact restrictMul (restrictPow hb _) (restrictPow hi _)
    have hU := hu (n*d : ℕ) _ _ (by rwa [natCast_zsmul]) hres
    rw [natCast_zsmul] at hU
    by_cases hb0 : b = 0
    · exact fun _ => .inl hb0
    intro y
    refine .inr fun Q _ => ?_
    have h := sectionAtPrime hU
      (mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ (inv_ne_zero hv))) Q
    rw [ord, Scheme.ord_mul (pow_ne_zero _ hb0) (pow_ne_zero _ (inv_ne_zero hv)),
      Scheme.ord_pow, Scheme.ord_pow, Scheme.ord_inv, Finsupp.smul_apply, nsmul_eq_mul] at h
    push_cast at h
    apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < e)
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    unfold ord
    have h' := hG Q
    unfold ord at h'
    linear_combination h - (n:ℝ)*h'
  have hp : Principal (L.divisor-L.divisor) (1:X.F) := by rw [sub_self]; exact principalUnit
  have hscalar (c : Γ(X.S,⊤)) :
      scalar (ι ≫ (Modification.identity X).f) ⊤ c = scalar ι ⊤ c :=
    scalarCongr (Category.comp_id _) c
  let T := datum (Modification.identity X) L.divisor hx ι hι w 1 hw
    (by simp [Prime.divisor,ho]) hp ι hπ hy G (RingEquiv.refl _) hscalar hup
  apply T.finite hx (Nat.mul_pos hm he)
  intro y
  obtain ⟨f,hf,b,hb,hb0,V,hy',h⟩ := hg y
  have hsec : f^d*t^m ∈ Sections ((m*e) • L.divisor) := by
    intro x
    apply principalTransfer (scaleUp L ht m)
    rw [Nat.mul_comm m d,mul_smul]
    exact localPow (hf x) _
  refine ⟨b^d*v^m, ⟨_,hsec,?_⟩, mul_ne_zero (pow_ne_zero _ hb0) (pow_ne_zero _ hv),
    V, hy', fun Q hQ => ?_⟩
  · change RestrictsFunction ι (w^(m*e)*(f^d*t^m)) (b^d*v^m)
    rw [show w^(m*e)*(f^d*t^m) = f^d*(w^e*t)^m by
      rw [mul_pow,← pow_mul,Nat.mul_comm e m]; ring]
    exact restrictMul (restrictPow hb _) (restrictPow hr _)
  · change (ord Q (b^d*v^m) : ℝ) + ((m*e : ℕ) : ℝ)*G Q = 0
    rw [ord,Scheme.ord_mul (pow_ne_zero _ hb0) (pow_ne_zero _ hv),Scheme.ord_pow,Scheme.ord_pow]
    push_cast
    have h' := hG Q
    have h'' := h Q hQ
    unfold ord at h' h''
    linear_combination (m:ℝ)*h' + (d:ℝ)*h''

end BCHM.Comparison.Leading
end
end
