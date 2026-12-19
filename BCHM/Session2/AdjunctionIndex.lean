module
public import BCHM.Session2.AdjunctionFraction
public import BCHM.Session2.AdjunctionPerturb
public import BCHM.Session2.RestrictedOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lattice of order values on a plt branch. Taking negative multiples
of the bare adjoint detects the index. Testing its translates by one marked
prime forces that mark to lie in the same lattice. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p n : ℕ}

theorem reciprocal (θ : ℝ) (h : θ < 1) (z : ℤ)
    (hf : ∀ a : ℤ, (a:ℝ)*(z+θ) - (⌊(a:ℝ)*(z+θ)⌋ : ℝ) ≤ θ) :
    ∃ m : ℕ, 0 < m ∧ θ = 1 - 1 / (m : ℝ) := by
  have hb : 0 < 1 - θ := sub_pos.mpr h
  let e := ⌈1 / (1 - θ)⌉
  have he : 0 < e := Int.ceil_pos.mpr (by positivity)
  have hu : 1 ≤ (e : ℝ)*(1-θ) := (div_le_iff₀ hb).mp (Int.le_ceil _)
  have hl : ((e : ℝ)-1)*(1-θ) < 1 := (lt_div_iff₀ hb).mp
    (by unfold e; linarith [Int.ceil_lt_add_one (1 / (1 - θ))])
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  have hf' := hf (1-e)
  simp only [Int.cast_sub,Int.cast_one] at hf'
  have heq : ⌊(1 - (e : ℝ))*((z : ℝ) + θ)⌋ = (1-e)*(z+1) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr he') hb.le],by linarith only [hl]⟩
  rw [heq] at hf'
  push_cast at hf'
  refine ⟨e.toNat, by omega, ?_⟩
  rw [show (e.toNat : ℝ) = e by exact_mod_cast Int.toNat_of_nonneg he.le]
  have eq : (e : ℝ)*(1-θ) = 1 := by linarith
  suffices 1 / (e : ℝ) = 1-θ by linarith
  rw [div_eq_iff (by positivity)]
  linarith

theorem multiple (θ v : ℝ) (m : ℕ) (hm : 0 < m) (h : θ = 1 - 1 / (m : ℝ))
    (z : ℤ) (hv : 0 ≤ v)
    (hf : ∀ a : ℤ, v + a*(z+θ) - (⌊v + a*(z+θ)⌋ : ℝ) ≤ θ) :
    ∃ l : ℕ, v = (l : ℝ) / m := by
  have hpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let l := ⌊(m:ℝ)*v⌋
  let a := l+1
  have h₁ : (l : ℝ) ≤ m*v := Int.floor_le _
  have h₂ : (m:ℝ)*v < a := by simpa [a,l] using Int.lt_floor_add_one ((m:ℝ)*v)
  have he : v + (a:ℝ)*(z+θ) = (a:ℝ)*(z+1) + (v - a / (m:ℝ)) := by
    rw [h]; ring
  have hlo : -1 ≤ v - a / (m:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ hpos]
    unfold a
    push_cast
    nlinarith only [hm',h₁]
  have hhi : v - a / (m:ℝ) < 0 := sub_neg.mpr ((lt_div_iff₀ hpos).mpr (by linarith))
  have heq : ⌊v + a*(z+θ)⌋ = a*(z+1)-1 := by
    rw [he,Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have h₃ := hf a
  rw [heq,he,h] at h₃
  push_cast at h₃
  have h₄ : (m:ℝ)*v ≤ l := by
    have hv' : v ≤ ((a:ℝ)-1)/m := by rw [sub_div];linarith only [h₃]
    rw [le_div_iff₀ hpos] at hv'
    unfold a at hv'
    push_cast at hv'
    linarith only [hv']
  refine ⟨l.toNat,?_⟩
  have hl : 0 ≤ l := Int.floor_nonneg.mpr (mul_nonneg hpos.le hv)
  rw [show (l.toNat : ℝ) = l by exact_mod_cast Int.toNat_of_nonneg hl,eq_div_iff hpos.ne']
  linarith only [h₁,h₄]

theorem divisorIntegral {D : Divisor X} (K : Frame X (n+1)) (P : Prime X)
    (hD : IntegralDiv D) (a : ℤ) : IntegralDiv (D + (a : ℝ) • (K.K+P.divisor)) := by
  intro Q
  obtain ⟨b,hb⟩ := hD Q
  obtain ⟨m,hm,_⟩ := K.coeff Q
  obtain ⟨l,hl⟩ := primeIntegral P Q
  exact ⟨b+a*(m+l),by simp [hb,hm,hl,mul_add]⟩

theorem passedZero [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (ν : Normalization P Y) (hn : IsNormal X.S)
    (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (B : Divisor X) (Θ : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ)) (he : 0 ≤ B) :
    0 ≤ Θ Q := by
  have hg : Restriction ν.ι (0 : Divisor X) 0 := by
    refine ⟨1,one_pos,by simpa using (cartierZero (X := X)),by simpa using (cartierZero (X := Y)),
      fun T => ⟨1,1,⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩,
        ⟨1,map_one _,map_one (ν.ι.stalkMap _).hom⟩,one_ne_zero,by simp [ord]⟩⟩
  have h' := fractionBound p ν hn K R hr Q (codimensionOfPrime ν K R Q).1 B _ Θ _
    h (fun T => by simpa using he T) rfl hg
  simpa using h'

end BCHM.Adjunction
end
