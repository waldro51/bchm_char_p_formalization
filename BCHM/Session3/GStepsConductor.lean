module

public import BCHM.Session3.GStepsCompletion
public import BCHM.Session2.Valuation
import BCHM.Session2.Shifts
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.Residues
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single section of the conductor twist suffices for balancing.
Multiply the fixed section by high powers of a movable rational
representative of the desired weight. Its moving coefficient remains
below one, while the contribution of the fixed section tends to zero. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Session1 Session5 Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X U : Variety k} {K B H : Divisor X} {θ : ℚ}

private theorem move_ample (hp : p.Prime) (h : KltPair K B)
    (hf : Dilution.FreeRational H) (hθ : 0 < θ) :
    ∃ (r d : ℕ) (f : X.F) (G : Divisor X),
      0 < r ∧ 0 < d ∧ (d:ℝ) = θ * (r:ℝ) ∧
      Principal (r • G - d • H) f ∧ 0 ≤ G ∧ Klt K (B+G) := by
  obtain ⟨G,hG,-,hk,hq⟩ := Dilution.subKltPerturbation hp K B h.1 h.2.2
    (fun _ : Fin 1 => (θ:ℝ)) (fun _ => by exact_mod_cast hθ) (fun _ => H) (fun _ => hf)
  obtain ⟨-,m,hm,f,he⟩ := hq (fun _ => ⟨θ,rfl⟩)
  simp only [Fin.sum_univ_one] at he
  have hnum : (θ.num.natAbs : ℝ) = (θ:ℝ) * θ.den := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr hθ)]
    rw [← div_eq_iff (by positivity : (θ.den : ℝ) ≠ 0)]
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z : ℝ)) (Rat.num_div_den θ)
  have hpos : 0 < θ.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hθ).ne'
  refine ⟨θ.den*m,θ.num.natAbs*m,f^θ.den,G,Nat.mul_pos θ.den_pos hm,
    Nat.mul_pos hpos hm,by rw [Nat.cast_mul,Nat.cast_mul,hnum,mul_assoc],?_,hG,hk⟩
  have hEq : (θ.den*m) • G - (θ.num.natAbs*m) • H =
      θ.den • (m • G - m • ((θ:ℝ) • H)) := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,hnum]
    module
  rw [hEq]
  exact principalPow he θ.den


variable {n : ℕ} {A : Setup k n} {T : Target A}

private theorem effective_multiplier (a : Modification X U) (hu : IsAffine U.S)
    (hf : Dilution.FreeRational H) {b : X.F} (hb : b ≠ 0) {N : ℕ}
    (h : ∀ m : ℕ, N ≤ m → ∀ t ∈ Sections (m • H), b*t ∈ Sections (m • H)) :
    ∀ P : Prime X, 0 ≤ (ord P b : ℝ) := by
  obtain ⟨m,M,hm,he⟩ := hf
  intro P
  obtain ⟨s,hs,hs0,V,hV,heq⟩ := M.free P.val
  let j := N+1
  have hle : N ≤ j*m := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hs' : s ∈ Sections (m • H) := by
    intro y
    simpa only [one_smul,he] using sectionOn.mp (M.sections s hs) y trivial
  have hpow : s^j ∈ Sections ((j*m) • H) := by
    rw [mul_smul]
    exact fun y => localPow (hs' y) _
  have hpos := sectionAtPrime (h _ hle _ hpow) (mul_ne_zero hb (pow_ne_zero _ hs0)) P
  have he' := heq P hV
  rw [Nat.cast_one,one_mul,he,Finsupp.smul_apply,nsmul_eq_mul] at he'
  simp only [ord,Scheme.ord_mul hb (pow_ne_zero j hs0),Scheme.ord_pow,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Finsupp.smul_apply,nsmul_eq_mul,
    Nat.cast_mul] at hpos
  unfold ord at he' ⊢
  linarith only [hpos,congrArg ((j:ℝ) * ·) he']

theorem conductor_section (hp : p.Prime) (hc : FullComparison p T)
    {C : Divisor T.T} (h : KltPair T.K.K C) (hθ : 0 < θ) :
    ∃ (m : ℕ) (f : T.T.F) (D : Divisor T.T),
      0 < m ∧ f ∈ Restricted T 0 (m:ℤ) ∧ Principal (D-m • T.H) f ∧
      0 ≤ D ∧ KltPair T.K.K (C+((θ:ℝ)/m) • D) := by
  have := A.affine
  have := A.finite
  have hu := isAffine_of_isAffineHom A.base
  have hf := Completion.free_ample T.τ hu T.normal (ratOfQC T.index) T.ample
  obtain ⟨b,N,hb,hub,hlo⟩ := basicConductor T hc
  obtain ⟨F,hF,-⟩ := principalExists _ hb
  have he : 0 ≤ F := fun P => (effective_multiplier T.τ hu hf hb
    (N := N) (fun i hi s hs => hub _ (hlo _ hi _ hs)) P).trans_eq (hF.2 P).symm
  have hcF : Cartier F := fun _ => ⟨⊤,b,trivial,hb,fun P _ => hF.2 P⟩
  obtain ⟨r,d,s,G,hr,hd,heq,hs,hG,hk⟩ := move_ample hp h hf hθ
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hcG : RCartier G := by
    have hP : Cartier (r • G-d • T.H) := fun _ => ⟨⊤,_,trivial,hs.1,fun P _ => hs.2 P⟩
    have hR := realAdd (realCartier hP) (realSmul (ampleReal T.ample) (d:ℝ))
    rw [Nat.cast_smul_eq_nsmul,sub_add_cancel,← Nat.cast_smul_eq_nsmul ℝ] at hR
    simpa only [inv_smul_smul₀ hr'] using realSmul hR (r:ℝ)⁻¹
  have hk' : KltPair T.K.K (C+G) := ⟨⟨T.normal,h.1.2.1,by
    rw [← add_assoc];exact realAdd h.1.2.2 hcG⟩,add_nonneg h.2.1 hG,hk⟩
  obtain ⟨ε,hε,hopen⟩ := kltSmallAddition hp _ _ F hk' (realCartier hcF) he
  obtain ⟨j,hj⟩ := exists_nat_gt ((θ:ℝ)/ε)
  let i := j+N+1
  let m := i*d
  have hle : i ≤ m := Nat.le_mul_of_pos_right _ hd
  have hpos : 0 < m := Nat.mul_pos (Nat.succ_pos _) hd
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hpos
  have ha' : (θ:ℝ)/m ≤ ε := by
    apply (div_le_iff₀ hm').mpr
    rw [mul_comm,← div_le_iff₀ hε]
    exact hj.le.trans (Nat.cast_le.mpr (show j ≤ m by omega))
  have hcoeff : (θ:ℝ)/m * (i*r:ℕ) = 1 := by
    rw [div_mul_eq_mul_div,div_eq_iff hm'.ne',one_mul,Nat.cast_mul,mul_left_comm,
      ← heq,← Nat.cast_mul]
  have hs' : s ∈ Sections (d • T.H) := by
    intro y
    have h1 : Local (r • G) y 1 := .inr fun Q _ => by
      simpa [ord] using (nsmul_nonneg hG r : 0 ≤ r • G) Q
    simpa using principalTransfer hs h1
  have hpow : s^i ∈ Sections (m • T.H) := by
    unfold m; rw [mul_smul]; exact fun y => localPow (hs' y) _
  refine ⟨m,b*s^i,F+(i*r) • G,hpos,hlo m (by omega) _ hpow,?_,
    add_nonneg he (nsmul_nonneg hG _),?_⟩
  · simpa only [m,mul_smul,smul_sub,add_sub_assoc] using principalMul hF (principalPow hs i)
  · rw [smul_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hcoeff,one_smul,add_comm (_ • F),
      ← add_assoc]
    exact hopen _ (div_nonneg (Rat.cast_nonneg.mpr hθ.le) hm'.le) ha'

end BCHM.Graphs.SystemGap
end
