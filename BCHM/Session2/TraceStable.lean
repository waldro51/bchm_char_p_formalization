module

public import BCHM.Session2.TraceSheaf
import BCHM.Session2.CartierImage
import BCHM.Divisors
import Mathlib.Tactic.Ring

/-! The noetherian stabilization bound on a finite affine trivializing
cover works on every stalk. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X} {q : ℕ}

def weight (q j : ℕ) := ∑ i ∈ Finset.range j, q^i

theorem weight_succ (q j : ℕ) : weight q (j+1) = weight q j + q^j := Finset.sum_range_succ _ _

theorem weight_mul (q j : ℕ) (hq : 0 < q) : weight q j * (q-1) = q^j-1 := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight_succ,add_mul,ih,Nat.mul_sub,Nat.mul_one,pow_succ]
    have h := pow_pos hq j
    have h' := Nat.le_mul_of_pos_right (q^j) hq
    omega

namespace ImageMap
variable (F : ImageMap D q) (H : ∀ j : ℕ, ImageMap (weight q j • D) (q^j))
    (hH : ∀ j s, (H j).T s = (⇑F.T)^[j] s)

def localMap (t : X.F) (s : X.F) := F.T (t*s)

include hH in
theorem localMap_iterate (t s : X.F) (j : ℕ) :
    (F.localMap t)^[j] s = (H j).T (t ^ weight q j * s) := by
  induction j with
  | zero => simp [hH,weight]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,localMap,hH (j+1),weight_succ,pow_add,mul_comm (t ^ weight q j) (t ^ (q^j)),
      mul_assoc,Function.iterate_succ_apply',← hH j,(H j).linear]

theorem affineMap (hx : IsNormal X.S) (U : X.S.affineOpens) [Nonempty U.val]
    {t : X.F} (he : EquationOn D U.val t) :
    ∃ C : Γ(X.S,U.val) →+ Γ(X.S,U.val),
      (∀ r z, C (r^q*z) = r*C z) ∧ ∀ z,
        X.S.germToFunctionField U.val (C z) = F.localMap t⁻¹ (X.S.germToFunctionField U.val z) := by
  let φ := X.S.germToFunctionField U.val
  have hi := X.S.germToFunctionField_injective U.val
  have ht : On D U.val t⁻¹ := onOfOrd fun P hP => by simp [he.2 P hP,ord]
  have hex (z : Γ(X.S,U.val)) : ∃ v, φ v = F.localMap t⁻¹ (φ z) := by
    apply onRegular hx
    intro x h
    exact F.regular x _ (by simpa using localMul (ht x h) (onSection z x h))
  choose c hc using hex
  have ha (x y) : c (x+y) = c x+c y := by
    apply hi
    change φ _ = φ _
    simp only [hc,map_add]
    simp [localMap,mul_add]
  have hz : c 0 = 0 := hi (show φ _ = φ _ by rw [hc,map_zero]; simp [localMap])
  refine ⟨{toFun := c, map_zero' := hz, map_add' := ha},fun r z => ?_,hc⟩
  change c (r^q*z) = r*c z
  apply hi
  change φ _ = φ _
  simp only [hc,map_mul,map_pow,localMap]
  rw [mul_left_comm,F.linear]

include hH in
theorem affineStable (hq : 2 ≤ q) (hx : IsNormal X.S) (U : X.S.affineOpens)
    [Nonempty U.val] {t : X.F} (he : EquationOn D U.val t) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → ∀ b : X.F, On (weight q i • D) U.val b →
      ∃ z, On (weight q j • D) U.val z ∧ (H j).T z = (H i).T b := by
  let φ := X.S.germToFunctionField U.val
  have : IsNoetherianRing Γ(X.S,U.val) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨C,hC,hφ⟩ := F.affineMap hx U he
  obtain ⟨N,hN⟩ := CartierImage.stable (R := Γ(X.S,U.val)) C hC hq
  have hmap (i) (s) : φ ((⇑C)^[i] s) =
      (H i).T ((t⁻¹)^weight q i * φ s) := by
    rw [← F.localMap_iterate H hH]
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (hφ _).trans (congrArg _ ih)
  refine ⟨N,fun i j hi hj b hb => ?_⟩
  have hD : On (-D) U.val t := onOfOrd fun P hP => by simp [he.2 P hP]
  obtain ⟨s,hs⟩ := onRegular hx (U := U.val) (b := t^weight q i*b)
    (fun x h => by simpa using localMul (localPow (hD x h) (weight q i)) (hb x h))
  have hm : (⇑C)^[i] s ∈ Set.range ((⇑C)^[j]) :=
    by rw [hN j hj,← hN i hi]; exact ⟨s,rfl⟩
  obtain ⟨v,hv⟩ := hm
  have ht : On D U.val t⁻¹ := onOfOrd fun P hP => by simp [he.2 P hP,ord]
  refine ⟨(t⁻¹)^weight q j * φ v,fun x h => by
    simpa using localMul (localPow (ht x h) (weight q j)) (onSection v x h),?_⟩
  rw [← hmap,hv,hmap,show φ s = _ from hs,← mul_assoc,← mul_pow,inv_mul_cancel₀ he.1,
    one_pow,one_mul]

include hH in
theorem stalkStable (hq : 2 ≤ q) (hx : IsNormal X.S) (U : X.S.affineOpens)
    [Nonempty U.val] {t : X.F} (he : EquationOn D U.val t) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → ∀ x ∈ U.val, ∀ b : X.F,
      Local (weight q i • D) x b →
      ∃ z, Local (weight q j • D) x z ∧ (H j).T z = (H i).T b := by
  obtain ⟨N,hN⟩ := F.affineStable H hH hq hx U he
  refine ⟨N,fun i j hi hj x hu b hb => ?_⟩
  obtain ⟨V,hv,hb'⟩ := onNear hb
  obtain ⟨f,hle,hf⟩ := U.property.exists_basicOpen_le (V := V) ⟨x,hv⟩ hu
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  obtain ⟨m,hm⟩ := clearInput hx (H i).positive f hf0
    (D := weight q i • D) (b := b) (fun y hy => hb' y (hle hy))
  obtain ⟨z,hz,heq⟩ := hN i j hi hj _ hm
  let s := X.S.germToFunctionField U.val f ^ m
  have hs : s ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _
    (X.S.germToFunctionField_injective U.val)).mpr hf0)
  have hv' : Local 0 x s⁻¹ := by
    refine .inr fun P hp => ?_
    have ho : Scheme.ord (X.S.germToFunctionField U.val f) P.val = 0 :=
      Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,hp.mem_open U.val.isOpen hu⟩
        (hp.mem_open (X.S.basicOpen f).isOpen hf)
    simp [s,ord,ho]
  refine ⟨(s⁻¹)^(q^j)*z,by simpa using localMul (localPow hv' (q^j)) (hz x hu),?_⟩
  rw [(H j).linear,heq,(H i).linear]
  exact inv_mul_cancel_left₀ hs _

include hH in
theorem stable (hq : 2 ≤ q) (hx : IsNormal X.S) (hc : Cartier D) :
    ∃ (I : X.S.IdealSheafData) (N : ℕ),
      (∀ x, (∃ b, Local D x b ∧ F.T b = 1) → x ∉ I.support) ∧
      ∀ j ≥ N, ∀ x : X.S, ∀ f : X.F, InIdeal I x f ↔
        ∃ b, Local (weight q j • D) x b ∧ (H j).T b = f := by
  have he (x : X.S) : ∃ (U : X.S.affineOpens) (t : X.F), x ∈ U.val ∧ EquationOn D U.val t := by
    obtain ⟨V,t,hV,ht,he⟩ := hc x
    obtain ⟨U,ha,hU,hUV⟩ := exists_isAffineOpen_mem_and_subset hV
    exact ⟨⟨U,ha⟩,t,hU,ht,fun P hp => he _ (hUV hp)⟩
  choose U t hu ht using he
  have hn (x) : Nonempty (U x).val := ⟨⟨x,hu x⟩⟩
  choose n hstab using fun x => F.stalkStable H hH hq hx (U x) (ht x)
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((U y).val : Set X.S)) (fun y => (U y).val.isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩)
  let N := S.sup n
  refine ⟨(H N).sheaf hx,N,?_,fun j hj x f => ?_⟩
  · rintro x ⟨b,hb,hb'⟩
    apply outsideSupport
    apply ((H N).mem_sheaf hx _ _).mpr
    refine ⟨_,localPow hb (weight q N),?_⟩
    have hfix : F.localMap b 1 = 1 := by simpa [localMap] using hb'
    simpa only [mul_one] using ((F.localMap_iterate H hH b 1 N).symm.trans
      (Function.iterate_fixed hfix N))
  · obtain ⟨y,hy,hx'⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hy' : n y ≤ N := Finset.le_sup hy
    rw [(H N).mem_sheaf hx]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hstab y N j hy' (hy'.trans hj) x hx' b hb
    · rintro ⟨b,hb,rfl⟩
      exact hstab y j N (hy'.trans hj) hy' x hx' b hb

end ImageMap
end BCHM.Comparison.Frobenius
end
