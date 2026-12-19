module

public import BCHM.Session2.LatticePush
public import BCHM.Session2.LatticeCut
public import BCHM.Session2.TraceIdeal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Lifting sections through the stable image of a twisted Cartier
operator. The source for a single lift has divisor N + q D, so a fixed
kernel lattice works at every step. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
open Lattice
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {p n r e : ℕ}
  [CharP k p] [Fact p.Prime] {K : Frame X n}
  {I : X.S.IdealSheafData} {N D : Divisor X} {x : X.S} {f : X.F}

def Stable (K : Frame X n) (p : ℕ) [CharP k p] [Fact p.Prime] (e : ℕ)
    (I : X.S.IdealSheafData) (N : Divisor X) : Prop :=
  ∃ l, ∀ j ≥ l, ∀ x : X.S, ∀ f : X.F, InIdeal I x f ↔
    ∃ b, Local (weight (p^e) j • N) x b ∧ operator K p (e*j) b = f

theorem Stable.preimage (h : Stable K p e I N) (hx : IsNormal X.S) (hn : Cartier N)
    (hf : InIdeal I x f) : ∃ b, ProductAt I N x b ∧ operator K p e b = f := by
  obtain ⟨j,h⟩ := h
  obtain ⟨t,ht⟩ := eqnAt hn x
  obtain ⟨b,hb,he⟩ := (h (j+1) (by omega) x f).mp hf
  rw [Nat.mul_succ,Nat.add_comm,operator_comp] at he
  refine ⟨_,(product_iff hx ht).mpr ((h j le_rfl _ _).mpr ?_),he⟩
  refine ⟨t^(p^(e*j))*b,?_,operator_mul K p (e*j) _ _⟩
  rw [weight_succ,add_smul,localEqn hx (eqnAdd (eqnPow ht _) (eqnPow ht _))] at hb
  rw [localEqn hx (eqnPow ht _),← mul_assoc,pow_mul]
  exact hb

theorem Stable.twisted (h : Stable K p e I N) (hx : IsNormal X.S)
    (hn : Cartier N) (hd : Cartier D) (hf : ProductAt I D x f) :
    ∃ b, ProductAt I (N+(p^e) • D) x b ∧ operator K p e b = f := by
  obtain ⟨s,hs⟩ := eqnAt hd x
  obtain ⟨t,ht⟩ := eqnAt hn x
  obtain ⟨b,hb,he⟩ := h.preimage hx hn ((product_iff hx hs).mp hf)
  refine ⟨s⁻¹^(p^e)*b,?_,?_⟩
  · rw [product_iff hx (eqnAdd ht (eqnPow hs _)),mul_assoc,inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero _ (eqn_ne hs))]
    exact (product_iff hx ht).mp hb
  · rw [operator_mul,he,inv_mul_cancel_left₀ (eqn_ne hs)]

namespace Coordinates
variable (B : Coordinates X.F (p^e) r)

def kernel (K : Frame X n) (I : X.S.IdealSheafData) (hx : IsNormal X.S)
    (N : Divisor X) (hn : Cartier N) :=
  (B.push ((ideal I).twist hx N hn)).cut (LinearMap.ker (B.traceMap K))

theorem liftTrace (h : Stable K p e I N) (hx : IsNormal X.S) (hn : Cartier N)
    (hd : Cartier D) (hz : H1Zero (B.kernel K I hx N hn) D) (hf : f ∈ IdealSections I D) :
    ∃ b ∈ IdealSections I (N+(p^e) • D), operator K p e b = f := by
  let M := B.push ((ideal I).twist hx N hn)
  have hl (x : X.S) : ∃ z, Twist M D x z ∧ B.traceMap K z = (fun _ => f) := by
    obtain ⟨b,hb,he⟩ := h.twisted hx hn hd (hf x)
    obtain ⟨z,rfl⟩ := B.bij.2 b
    exact ⟨z,(B.push_twist hx hn hd x z).mpr hb,funext (fun _ => he)⟩
  obtain ⟨z,hz',he⟩ := M.lift hx hd (B.traceMap K) hz (fun _ => f) hl
  exact ⟨B.val z,fun x => (B.push_twist hx hn hd x z).mp (hz' x),congrFun he 0⟩

theorem liftAll (h : Stable K p e I N) (hx : IsNormal X.S) (hn : Cartier N)
    (hd : Cartier D)
    (hz : ∀ j : ℕ, H1Zero (B.kernel K I hx N hn) ((p^e)^j • D + weight (p^e) j • N))
    (hf : f ∈ IdealSections I D) (j : ℕ) :
    ∃ b ∈ IdealSections I ((p^e)^j • D + weight (p^e) j • N), operator K p (e*j) b = f := by
  induction j with
  | zero =>
    refine ⟨f,by simpa [weight] using hf,?_⟩
    simp only [Nat.mul_zero,operator_iterate,Function.iterate_zero_apply]
  | succ j ih =>
    obtain ⟨b,hb,he⟩ := ih
    obtain ⟨c,hc,he'⟩ := B.liftTrace h hx hn
      (cartierAdd (cartierNat hd _) (cartierNat hn _)) (hz j) hb
    have hw : weight (p^e) (j+1) = 1+(p^e)*weight (p^e) j := by
      unfold weight
      rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,add_comm]
      simp only [pow_succ',mul_comm]
    refine ⟨c,?_,by rw [Nat.mul_succ,operator_comp,he',he]⟩
    rw [pow_succ' (p^e),hw,add_smul,one_smul,mul_smul,mul_smul]
    rw [smul_add] at hc
    rwa [add_left_comm] at hc

end Coordinates

theorem idealSections_subset (hx : IsNormal X.S) (hd : Cartier D) :
    IdealSections I D ⊆ Sections D := by
  intro b hb x
  obtain ⟨t,ht⟩ := eqnAt hd x
  exact (localEqn hx ht).mpr ((product_iff hx ht).mp (hb x)).reg

end BCHM.Comparison.Frobenius
end
