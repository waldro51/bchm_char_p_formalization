module
import BCHM.Session2.Lattice
public import BCHM.Session2.PencilExpansion
public import BCHM.Session2.PencilFrame
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.LocalOrders
import BCHM.Session2.Residues
import BCHM.Session1.Restriction
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two signs of a primitive pencil monomial. Raising a term to
the common divisor of the weights replaces the twist by a principal
divisor. No extraction of roots, or separability, is used. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilExpansion
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

theorem index (J : PencilWeights C) {i j l r : ℕ} (h : J.a*i+J.b*j = J.a*l+J.b*r) :
    ∃ z : ℤ, (l:ℤ)-i = J.b*z ∧ (j:ℤ)-r = J.a*z := by
  have hcop : J.a.Coprime J.b :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left J.l J.pos.1)).symm
  obtain ⟨x,y,hxy⟩ := hcop.isCoprime
  have he : (J.a:ℤ)*i+J.b*j = (J.a:ℤ)*l+J.b*r := by exact_mod_cast h
  refine ⟨x*(j-r:ℤ)+y*(l-i:ℤ),?_,?_⟩
  · linear_combination (i-l:ℤ)*hxy - x*he
  linear_combination (r-j:ℤ)*hxy + y*he

theorem quotient {K : Type*} [Field K] {t u : K} (ht : t ≠ 0) (hu : u ≠ 0)
    {a b i j l r : ℕ} {z : ℤ} (h₁ : (l:ℤ)-i = b*z) (h₂ : (j:ℤ)-r = a*z) :
    t^i * u^j / (t^l * u^r) = (u^a/t^b)^z := by
  rw [div_zpow,← zpow_natCast u a,← zpow_natCast t b,← zpow_mul,← zpow_mul,← h₂,← h₁,
    zpow_sub₀ hu,zpow_sub₀ ht]
  simp only [zpow_natCast]
  field_simp

theorem active {x : X.S} {t : X.F} {l r a b i j : ℕ} {z : ℤ}
    (ha : 0 < a) (hb : 0 < b) (h₁ : (l:ℤ)-i = b*z) (h₂ : (j:ℤ)-r = a*z)
    (hl : l = 0 ∨ Reg x t) (hr : r = 0 ∨ Reg x t⁻¹) : Reg x (t^z) := by
  cases z with
  | ofNat n =>
    by_cases h : n = 0
    · simp only [h,zpow_zero]
      exact ⟨1,map_one _⟩
    have hpos := mul_pos (Nat.cast_pos.mpr hb : 0 < (b:ℤ))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : 0 < (n:ℤ))
    change 0 < (b:ℤ)*Int.ofNat n at hpos
    obtain ⟨u,hu⟩ := hl.resolve_left (by omega)
    exact ⟨u^n,by rw [map_pow,hu]; exact (zpow_natCast t n).symm⟩
  | negSucc n =>
    have hneg := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr ha : 0 < (a:ℤ)) (Int.negSucc_lt_zero n)
    obtain ⟨u,hu⟩ := hr.resolve_left (by omega)
    exact ⟨u^(n+1),by rw [map_pow,hu,zpow_negSucc,inv_pow]⟩

theorem localRoot {x : X.S} {v : X.F} {A : Divisor X} {e : ℕ} (he : 0 < e)
    (h : Local (e • A) x (v^e)) : Local A x v := by
  by_cases hv : v = 0
  · exact .inl hv
  refine .inr fun P hP => ?_
  have h' := h.resolve_left (pow_ne_zero _ hv) P hP
  rw [ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,
    ← mul_add] at h'
  exact nonneg_of_mul_nonneg_right h' (Nat.cast_pos.mpr he)

theorem restrictAt {π : Y.S ⟶ X.S} {f : X.F} {s : Y.F} (h : RestrictsFunction π f s)
    {x : Y.S} (hf : Reg (π x) f) : Reg x s := by
  obtain ⟨v,rfl⟩ := hf
  exact ⟨_,restrictUnique (Session1.restrict_germ π x v) h⟩

theorem shifted {m l r i j : ℕ} {z : ℤ} (G : Cut C) (J : PencilWeights C)
    (h₁ : (l:ℤ)-i = J.b*z) (h₂ : (j:ℤ)-r = J.a*z) :
    ((m:ℤ)+l-i) • G.H + ((r:ℤ)-j) • G.Q = m • G.H + z • Pencil.twist G J := by
  rw [add_sub_assoc,h₁,show (r:ℤ)-j = -(J.a*z) by omega,add_smul,
    Pencil.twist,smul_sub,neg_smul,sub_eq_add_neg,← add_assoc,
    mul_comm (J.b:ℤ),mul_comm (J.a:ℤ),mul_smul,mul_smul]
  simp

theorem localTerm (T : Frame B G) {m : ℕ} {s : G.G.F} {z : ℤ} {x : T.R.T.S}
    (hs : s ∈ Sections (m • G.H + z • Pencil.twist G J))
    (ht : Reg x (((T.R.ι T.z)⁻¹ * T.R.ζ ^ J.g)^z)) :
    Local (m • T.H) x (T.R.ι s * T.R.ζ^z) := by
  have hj : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  apply localRoot hj
  have ht' : Principal (z • J.g • Pencil.twist G J) (T.z^z) := by
    refine ⟨zpow_ne_zero _ T.relation.1,fun E => ?_⟩
    rw [Finsupp.smul_apply,T.relation.2]
    simp [ord,zsmul_eq_mul]
  have hsec : Local (J.g • m • G.H) (T.R.π x) (s^J.g * T.z^z) := by
    have h := localMul (localPow (hs (T.R.π x)) J.g) (negativeLocal ht' (T.R.π x))
    rwa [smul_add,smul_comm J.g z,add_neg_cancel_right] at h
  have hres : Local (J.g • m • T.H) x (T.R.ι (s^J.g * T.z^z)) := by
    by_cases hz : T.R.ι (s^J.g * T.z^z) = 0
    · exact .inl hz
    refine .inr fun E hE => restrictionOrder G.normal _ E _ hz ?_ (T.R.pull _)
      (restrictionNat (restrictionNat T.pol m) J.g)
    exact hsec.imp_right fun h P hp => h P (hp.trans (hE.map T.R.π.continuous))
  have h := localMul hres (Lattice.localOfReg ht)
  have hz := zpow_ne_zero z ((map_ne_zero T.R.ι).mpr T.relation.1)
  have he : (T.R.ζ ^ J.g)^z = (T.R.ζ^z)^J.g := by
    rw [← zpow_natCast T.R.ζ J.g,← zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  rw [add_zero,map_mul,map_pow,map_zpow₀,mul_zpow,inv_zpow,he,← mul_assoc,
    mul_assoc (T.R.ι s ^ J.g),mul_inv_cancel₀ hz,mul_one,← mul_pow] at h
  exact h

end BCHM.Comparison.PencilExpansion
end
