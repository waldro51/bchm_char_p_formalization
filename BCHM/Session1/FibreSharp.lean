module

public import BCHM.Session1.FibreLocal
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The order of an arbitrary nonzero Cartier operator measured against a
differential frame. The sharp trace preimage rules out a pole by
testing on the quotient by a p-th power of a uniformizer. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

variable {p : ℕ}

def Respects (K : Divisor X) (φ : Operator p X.F) : Prop :=
  ∀ (P : Prime X) (t : X.F), t ≠ 0 → (ord P t : ℝ) = (p-1 : ℕ) * K P →
    ∀ z ∈ regularRing X P.val, φ.fn (t*z) ∈ regularRing X P.val

def Sharp (D : Divisor X) (φ : Operator p X.F) : Prop :=
  ∀ Q : Prime X, ∃ f : X.F, φ.fn f = 1 ∧ f ≠ 0 ∧
    ((p : ℝ)-1) * (1 + D Q) ≤ (ord Q f : ℝ)

private theorem fieldProportional {F E : Type u} [Field F] [Field E] (i : F →+* E)
    (hf : i.Finite) (f g : E →+ F) (h : ∀ s t, f (i s*t) = s*f t)
    (h' : ∀ s t, g (i s*t) = s*g t) (hn : ∃ x, f x = 1) (hn' : ∃ x, g x = 1) :
    ∃ b : E, b ≠ 0 ∧ ∀ x, f (b*x) = g x := by
  letI := i.toAlgebra
  have : Module.Finite F E := hf
  let A : E →ₗ[F] F := { f with map_smul' := h }
  let B : E →ₗ[F] F := { g with map_smul' := h' }
  obtain ⟨x,hx⟩ := hn
  have ha : A ≠ 0 := by
    intro he
    exact zero_ne_one ((DFunLike.congr_fun he x).symm.trans hx)
  obtain ⟨b,hb⟩ := represents A ha B
  have he (z) : f (b*z) = g z := by rw [mul_comm]; exact hb z
  refine ⟨b,?_,he⟩
  rintro rfl
  obtain ⟨z,hz⟩ := hn'
  have hh := he z
  rw [zero_mul,map_zero,hz] at hh
  exact zero_ne_one hh

theorem proportional [Fact p.Prime] [CharP k p] (hp : (frobenius k p).Finite)
    (φ θ : Operator p k) :
    ∃ b : k, b ≠ 0 ∧ ∀ x, φ.fn (b*x) = θ.fn x :=
  fieldProportional _ hp φ.fn θ.fn φ.rule θ.rule φ.onto θ.onto

lemma prescribe (hx : IsNormal X.S) (P : Prime X) (m : ℤ) :
    ∃ t : X.F, t ≠ 0 ∧ ord P t = m := by
  have := primeStalkDVR hx P
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  exact ⟨_,zpow_ne_zero m (Scheme.algebraMap_functionField_ne_zero hu.ne_zero),
    Scheme.ord_zpow_algebraMap_irreducible hu m⟩

lemma sharp_bound (hp : 0 < p) (hy : IsNormal Y.S) (D : Divisor Y) (hd : IntegralDiv D)
    (ψ : Operator p Y.F) (hψ : Sharp D ψ) (Q : Prime Y) (z : Y.F) (hz : z ≠ 0)
    (h : ∀ x ∈ regularRing Y Q.val, ψ.fn (z*x) ∈ regularRing Y Q.val) :
    (p-1 : ℕ) * D Q ≤ (ord Q z : ℝ) := by
  obtain ⟨m,hm⟩ := hd Q
  obtain ⟨f,hf,hf0,hoe⟩ := hψ Q
  obtain ⟨u,hu,huo⟩ := prescribe hy Q 1
  rw [hm, Nat.cast_sub hp,Nat.cast_one]
  rw [hm] at hoe
  by_contra! hlt
  have hi : ord Q z < ((p : ℤ)-1)*m := by exact_mod_cast hlt
  have hf' : ((p : ℤ)-1)*(1+m) ≤ ord Q f := by exact_mod_cast hoe
  let x := (u⁻¹^p*f)*z⁻¹
  have hx : x ∈ regularRing Y Q.val := by
    apply (regularOrder hy Q x).mpr
    change 0 ≤ ord Q ((u⁻¹^p*f)*z⁻¹)
    have h1 := pow_ne_zero p (inv_ne_zero hu)
    change Scheme.ord u Q.val = 1 at huo
    unfold ord at *
    rw [Scheme.ord_mul (mul_ne_zero h1 hf0) (inv_ne_zero hz),Scheme.ord_mul h1 hf0,
      Scheme.ord_inv, Scheme.ord_pow, Scheme.ord_inv,huo]
    linarith
  have hb := (regularOrder hy Q _).mp (h x hx)
  have he : z*x = u⁻¹^p*f := by unfold x; rw [mul_comm z, mul_assoc,inv_mul_cancel₀ hz,mul_one]
  change 0 ≤ ord Q (ψ.fn (z*x)) at hb
  rw [he,ψ.rule,hf,mul_one,ord,Scheme.ord_inv] at hb
  change Scheme.ord u Q.val = 1 at huo
  omega


theorem regular_of_bound (hp : 0 < p) (hx : IsNormal X.S) (K : Divisor X)
    (φ : Operator p X.F)
    (h : ∀ (P : Prime X) (x : X.F), x ≠ 0 → φ.fn x ≠ 0 →
      (ord P x : ℝ) ≤ (p-1 : ℕ) * (1 + K P) + (p : ℝ) * ord P (φ.fn x)) :
    Respects K φ := by
  intro P t ht hte z hz
  by_cases htz : t*z = 0
  · rw [htz,map_zero]; exact zero_mem _
  by_cases he : φ.fn (t*z) = 0
  · rw [he]; exact zero_mem _
  have hv : (0 : ℝ) ≤ ord P z := by
    exact_mod_cast (show 0 ≤ ord P z from (regularOrder hx P _).mp hz)
  have hh := h P _ htz he
  have heq : ord P (t*z) = ord P t + ord P z :=
    Scheme.ord_mul ht (right_ne_zero_of_mul htz)
  rw [heq,Int.cast_add,hte] at hh
  apply (regularOrder hx P _).mpr
  change 0 ≤ ord P (φ.fn (t*z))
  by_contra! hn
  have hneg : (ord P (φ.fn (t*z)) : ℝ) ≤ -1 := by
    exact_mod_cast (show ord P (φ.fn (t*z)) ≤ -1 from by omega)
  rw [Nat.cast_sub hp,Nat.cast_one] at hh
  linarith [mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α := ℝ) p)]

theorem order_comparison [CharP Y.F p] [Fact p.Prime] (hp : (frobenius Y.F p).Finite)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (a : FieldMap Y X)
    (K B : Divisor X) (D J : Divisor Y)
    (hk : IntegralDiv K) (hb : 0 ≤ B) (hj : IntegralDiv J)
    (hw : a.Weil (K+B) D) (h : Transfers p a)
    (φ : Operator p X.F) (ψ : Operator p Y.F)
    (hφ : Respects K φ) (hψ : Sharp J ψ) :
    ∃ b : Y.F, b ≠ 0 ∧ ∀ Q : Prime Y, (p-1 : ℕ) * J Q ≤
      (ord Q b : ℝ) + (p-1 : ℕ) * D Q := by
  obtain ⟨θ,hθ⟩ := h φ
  obtain ⟨b,hb0,hb'⟩ := proportional hp ψ θ
  refine ⟨b,hb0,fun Q => ?_⟩
  obtain ⟨P,e,hi,he⟩ := hw Q
  obtain ⟨m,hm⟩ := hk P
  obtain ⟨t,ht,hto⟩ := prescribe hx P (((p-1 : ℕ) : ℤ)*m)
  have hte : (ord P t : ℝ) = (p-1 : ℕ)*K P := by rw [hto,hm]; push_cast; rfl
  have hh := hθ Q t (by rw [hi.2.1]; exact hφ P t ht hte)
  have ht' := (map_ne_zero_iff _ a.i.injective).mpr ht
  have hv := sharp_bound (Fact.out : p.Prime).pos hy J hj ψ hψ Q (b*a.i t)
    (mul_ne_zero hb0 ht') (by intro x hx; rw [mul_assoc,hb']; exact hh x hx)
  have heq : ord Q (b*a.i t) = ord Q b + ord Q (a.i t) := Scheme.ord_mul hb0 ht'
  rw [heq,hi.2.2 t ht,Int.cast_add,Int.cast_mul,Int.cast_natCast,hte] at hv
  rw [he,Finsupp.add_apply]
  refine hv.trans (add_le_add_right ?_ _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (hb P)) (by positivity)) (by positivity)

end BCHM.Session1.Transport
end
