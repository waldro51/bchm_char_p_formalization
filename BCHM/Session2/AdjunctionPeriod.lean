module
public import BCHM.Session2.AdjunctionFormula
public import BCHM.Session2.AdjunctionArithmetic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The index and the coefficient formula. The dual order sequence
has a period m. All integral divisors avoiding the branch acquire a
local equation after multiplication by m, and the restriction of the
bare adjoint has fractional part (m−1)/m. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {x : X.S} {D E : Divisor X} {G H : Divisor Y}

theorem LocalRestriction.nsmul (h : LocalRestriction ν x D G) (n : ℕ) :
    LocalRestriction ν x (n • D) (n • G) := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.smul (n:ℝ)

theorem LocalRestriction.marked (m : ℕ) (B : Divisor X) (V : Prime X → Divisor Y)
    (h : ∀ R ∈ B.support, LocalRestriction ν x (m • R.divisor) (V R)) :
    LocalRestriction ν x (m • B) (∑ R ∈ B.support, B R • V R) := by
  have hs (S : Finset (Prime X)) (hh : S ⊆ B.support) :
      LocalRestriction ν x (m • (∑ R ∈ S, B R • R.divisor)) (∑ R ∈ S, B R • V R) := by
    induction S using Finset.induction_on with
    | empty => simpa using (LocalRestriction.zero (ν := ν) (x := x))
    | @insert R S he ih =>
      rw [Finset.sum_insert he,Finset.sum_insert he,smul_add,smul_comm m (B R)]
      exact ((h R (hh (Finset.mem_insert_self _ _))).smul _).add
        (ih ((Finset.subset_insert _ _).trans hh))
  have he : (∑ R ∈ B.support, B R • R.divisor) = B := by
    ext Q
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
      Finsupp.single_apply,mul_ite,mul_one,mul_zero]
    by_cases hq : Q ∈ B.support
    · simp [hq]
    simp [hq,Finsupp.notMem_support_iff.mp hq]
  have h' := hs B.support (Finset.Subset.refl _)
  rwa [he] at h'

namespace Duality
variable {n m : ℕ} {Q : Prime Y}

def away (P : Prime X) : AddSubgroup (Divisor X) where
  carrier := {D | IntegralDiv D ∧ D P = 0}
  zero_mem' := ⟨fun _ => ⟨0,by simp⟩,rfl⟩
  add_mem' := by
    rintro D E ⟨hD,hd⟩ ⟨hE,he⟩
    refine ⟨fun R => ?_,by simp [hd,he]⟩
    obtain ⟨i,hi⟩ := hD R
    obtain ⟨j,hj⟩ := hE R
    exact ⟨i+j,by simp [hi,hj]⟩
  neg_mem' := by
    rintro D ⟨hD,hd⟩
    refine ⟨fun R => ?_,by simp [hd]⟩
    obtain ⟨i,hi⟩ := hD R
    exact ⟨-i,by simp [hi]⟩

theorem gap (m : ℕ) (hm : 0 < m) (a z : ℤ) (θ : ℝ) (ht : θ < 1)
    (hl : (m : ℝ) * (z+1) - 1 ≤ a) (hu : (a:ℝ) ≤ (m:ℝ)*(z+θ)) :
    (a:ℝ) = m*(z+1)-1 := by
  have hml : (m : ℤ) * (z+1) - 1 ≤ a := by exact_mod_cast hl
  have hmu : a < (m : ℤ) * (z+1) := by
    exact_mod_cast hu.trans_lt (mul_lt_mul_of_pos_left (show (z:ℝ)+θ < z+1 from by linarith only [ht])
      (Nat.cast_pos.mpr hm))
  exact_mod_cast (show a = (m:ℤ)*(z+1)-1 by omega)

theorem period [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (hx : IsNormal X.S) (ν : Normalization P Y) (K : Frame X (n+1))
    (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (hc : Order.coheight (ν.ι Q.val) = 2)
    (B : Divisor X) (hb : 0 ≤ B) (Θ : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ))
    (hΘ : Θ Q < 1) :
    ∃ m : ℕ, 0 < m ∧
      (∃ G : Divisor Y, LocalRestriction ν (ν.ι Q.val) (m • (K.K+P.divisor)) G ∧
        G Q = m*(R.K Q+1)-1) ∧
      ∀ D : Divisor X, IntegralDiv D → D P = 0 →
      ∃ (t : X.F) (s : Y.F), LocalEquation (m • D) (ν.ι Q.val) t ∧
        RestrictsFunction ν.ι t s ∧ s ≠ 0 := by
  obtain ⟨hQ,hreg⟩ := strictFibre p hx ν K R hr Q hc B hb Θ h hΘ
  obtain ⟨C,J,hC,hCP,hJ,hpair⟩ := dualFormula p hx ν K hr.1 Q hc hreg
  let c : away P := ⟨C,hC,hCP⟩
  choose f hf using fun d : away P => valueExists hx ν Q d.val d.property.2
  have hv := complementaryBound p hx ν K R hr Q hc hQ C hC hCP J hJ _ (hf c)
  have hr' : LocalRestriction ν (ν.ι Q.val) (C+B) (J+(R.K+Θ)) := by
    convert hJ.add h using 1
    abel
  let r := (J+(R.K+Θ)) Q
  have hs : r < f c + (1:ℝ) := by
    simp only [r,Finsupp.add_apply]
    linarith only [hΘ,hv]
  have bound (d : ℕ) : (f (d • c) : ℝ) ≤ d*r := by
    obtain ⟨z,hz,hz',ho⟩ := (hf (d • c)).1
    have h₀ : z ∈ LocalImage ν (d • (C+B)-d • B) (ν.ι Q.val) := by
      rw [smul_add,add_sub_cancel_right]
      exact hz
    have h₁ := (hr'.nsmul d).bound hx Q (nsmul_nonneg hb d) hz' h₀
    simpa only [ho,Int.cast_neg,neg_neg,Finsupp.smul_apply,nsmul_eq_mul] using h₁
  obtain ⟨m,hm,hf₁,hf₂⟩ := cyclic f c (Value.zero hx (hf 0))
    (fun a b => Value.super (hf a) (hf b) (hf (a+b)))
    (fun d => hpair d.val d.property.1 d.property.2 _ _ _ (hf d) (hf (c-d)) (hf c)) r bound hs
  have eq (D : away P) :
      ∃ (t : X.F) (s : Y.F), LocalEquation (m • D.val) (ν.ι Q.val) t ∧
        RestrictsFunction ν.ι t s ∧ s ≠ 0 ∧ ord Q s = f (m • D) :=
    Value.equation hx (hf (m • D)) (hf (-(m • D))) (hf₂ D)
  refine ⟨m,hm,?_,fun D hD hd => ?_⟩
  · have hA : IntegralDiv (K.K+P.divisor) := by
      intro T
      obtain ⟨i,hi,_⟩ := K.coeff T
      obtain ⟨j,hj⟩ := primeIntegral P T
      exact ⟨i+j,by simp [hi,hj]⟩
    let a : away P := ⟨K.K+P.divisor,hA,by simp [Prime.divisor,hr.1]⟩
    obtain ⟨t,s,ht,ht',hs',ho⟩ := eq a
    obtain ⟨G,hG,_⟩ := principalExists s hs'
    have h₁ : LocalRestriction ν (ν.ι Q.val) (m • (K.K+P.divisor)) G :=
      .localEquation ht ht' hG
    obtain ⟨u,w,hu,hu',hw,hw'⟩ := eq c
    obtain ⟨F,hF,_⟩ := principalExists w hw
    have h₂ : LocalRestriction ν (ν.ι Q.val) (m • C) F := .localEquation hu hu' hF
    have h₃ : LocalRestriction ν (ν.ι Q.val) (m • C) (m • J+G) := by
      have h' := (hJ.nsmul m).add h₁
      rwa [smul_sub,sub_add_cancel] at h'
    have hl := h₂.unique hx Q h₃
    rw [hF.2,hw',Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at hl
    have hup := ((h.nsmul m).sub h₁).nonnegative hx Q (by
      rw [smul_add,add_sub_cancel_left]
      exact fun T _ => nsmul_nonneg hb m T)
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,sub_nonneg] at hup
    obtain ⟨z,hz,_⟩ := R.coeff Q
    refine ⟨G,h₁,?_⟩
    have h₄ : (m:ℝ) * (f c + (1:ℝ)) - 1 ≤ f (m • c) := by exact_mod_cast hf₁
    rw [hG.2,hz]
    refine gap m hm _ z _ hΘ ?_ ?_
    · rw [← hz,← hG.2]
      linarith only [h₄,hl,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)]
    rw [← hz,← hG.2]
    exact hup
  obtain ⟨t,s,ht,ht',hs',_⟩ := eq ⟨D,hD,hd⟩
  exact ⟨t,s,ht,ht',hs'⟩

end Duality
end BCHM.Adjunction
end
