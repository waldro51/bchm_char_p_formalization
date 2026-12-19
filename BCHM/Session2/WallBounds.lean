module

public import BCHM.Session2.WallCompare
import BCHM.Session2.LocalOrders
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Matching restricted section orders with a second linear system.
A generator on the comparison space only needs to lift after its
powers are multiplied by a fixed nonzero section. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallCompare
variable {k : Type u} [Field k] {Y Z U V F : Variety k} {L : Prime Y}
  {A : Divisor Y} {H : Divisor U} {ν : Normalization L U}
  {K : Type u} [Field K] {σ : K ≃+* U.F} {τ : K ≃+* V.F} {B : Divisor V}

def Upper (ν : Normalization L U) (σ : K ≃+* U.F) (τ : K ≃+* V.F)
    (A : Divisor Y) (B : Divisor V) : Prop :=
  ∀ (m : ℕ) (s : Y.F) (t : K), 0 < m → s ∈ Sections (m • A) →
    RestrictsFunction ν.ι s (σ t) → t ≠ 0 → τ t ∈ Sections (m • B)

def Lower (ν : Normalization L U) (σ : K ≃+* U.F) (τ : K ≃+* V.F)
    (A : Divisor Y) (B : Divisor V) : Prop :=
  ∀ x : V.S, ∃ (m e : ℕ) (s t : V.F), 0 < m ∧ s ≠ 0 ∧ t ≠ 0 ∧ Local (-(m • B)) x s⁻¹ ∧
    ∀ n : ℕ, ∃ (f : Y.F) (u : K), f ∈ Sections ((n*m+e) • A) ∧
      RestrictsFunction ν.ι f (σ u) ∧ τ u = s^n*t

theorem coeff (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S)
    (hq : QCartier A) (ha : Ample π A) (h0 : A L = 0)
    (hr : Restriction ν.ι A H) (hv : IsNormal V.S) (hb : QCartier B)
    (c : Modification F V) (d : Modification F U) (hf : IsNormal F.S)
    (hcd : ∀ t, c.pull (τ t) = d.pull (σ t))
    (up : Upper ν σ τ A B) (lo : Lower ν σ τ A B)
    (P : Prime F) {x y : ℝ} (hp : PullbackCoeff d H P x) (hp' : PullbackCoeff c B P y) :
    x = y := by
  apply le_antisymm
  · apply le hy π hz hq ha h0 hr d hf P hp
    intro m s t hm hs ht ht0
    obtain ⟨t,rfl⟩ := σ.surjective t
    have ht' := (map_ne_zero _).mp ht0
    rw [← hcd]
    exact pulledSectionOrder hv hf c P _ hb hp' m (up m s t hm hs ht ht' _)
      ((map_ne_zero _).mpr ht')
  apply ge hy hr d hf P hp
  obtain ⟨m,e,s,t,hm,hs,ht,hl,ho⟩ := lo (c.f P.val)
  have hq' : QCartier (-B) := by
    obtain ⟨n,hn,hn'⟩ := hb
    exact ⟨n,hn,by simpa using cartierInt hn' (-1)⟩
  have hp'' : PullbackCoeff c (-B) P (-y) := by simpa using coeffSmul hp' (-1)
  have hle := pulledSectionOrder hv hf c P _ hq' hp'' m (by simpa using hl) (inv_ne_zero hs)
  rw [map_inv₀,ord,Scheme.ord_inv,Int.cast_neg] at hle
  refine ⟨(ord P (c.pull t) : ℝ)+e*y,fun N => ?_⟩
  let n := N+1
  obtain ⟨f,u,hf',hu,he⟩ := ho n
  have hu0 : u ≠ 0 := (map_ne_zero τ).mp (by rw [he]; exact mul_ne_zero (pow_ne_zero n hs) ht)
  have hbig : N < n*m+e := lt_of_lt_of_le (show N < n from Nat.lt_succ_self _)
    ((Nat.le_mul_of_pos_right n hm).trans (Nat.le_add_right _ _))
  refine ⟨_,f,σ u,hbig,hf',hu,(map_ne_zero _).mpr hu0,?_⟩
  rw [← hcd,he,map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero n ((map_ne_zero _).mpr hs))
    ((map_ne_zero _).mpr ht),Scheme.ord_pow,ord]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end BCHM.Comparison.WallCompare
end
