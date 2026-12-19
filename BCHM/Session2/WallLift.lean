module
import BCHM.Session3.GStepsSupport

public import BCHM.Session2.SourceWeight
import BCHM.Session2.LocalOrders
import BCHM.Session1.SystemsTwists
import BCHM.Session5.AmpleSums
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower comparison ideal costs a fixed degree. Taking arbitrarily
high powers eliminates this loss in every valuation on the normalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {S : Side C D.S} {m : ℕ}

theorem boundedCost (hs : S.Valid) (hm : 0 < m) :
    ∃ (e : ℕ) (b : S.U.F), b ≠ 0 ∧ ∀ s : S.U.F,
      S.field s ∈ Sections (m • S.H) → ∀ n : ℕ, s^n * b ∈ Image S.ν ((n+e) • m • C.P) := by
  have := D.affine
  obtain ⟨a,ha,hamp⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hs.1) hs.2.1
  obtain ⟨N,hN⟩ := hs.2.2.2.2.2.2.2
  have hg : genericPoint S.T.S ∉ S.I.support := by
    intro h
    have h' := hs.2.2.2.2.2.2.1 _ h
    rw [show Order.coheight (genericPoint S.T.S) = 0 from Order.coheight_top _] at h'
    norm_num at h'
  obtain ⟨d,b,hd,hdN,hdm,hb,hb'⟩ := idealAtPoint S.normal hamp _ hg m N hm
  obtain ⟨e,he⟩ := dvd_trans hdm (dvd_mul_right d a)
  rw [← mul_smul,he,Nat.mul_comm,mul_smul] at hb
  refine ⟨e,S.field.symm b,(map_ne_zero _).mpr hb'.1,?_⟩
  intro s hs n
  have hne : N ≤ (n+e)*m := by
    rw [add_mul,Nat.mul_comm e,← he]
    exact (hdN.trans (Nat.le_mul_of_pos_right _ ha)).trans (Nat.le_add_left _ _)
  have hsub : IdealSections S.I (((n+e)*m) • S.H) ⊆ S.image ((n+e)*m : ℕ) 0 := by
    simpa only [Side.weight,zero_smul,add_zero,natCast_zsmul] using
      (hN ((n+e)*m : ℕ) 0).2 (by simp; exact_mod_cast hne)
  have h : S.field (s^n*S.field.symm b) ∈ S.image ((n+e)*m : ℕ) 0 := by
    apply hsub
    rw [map_mul,map_pow,RingEquiv.apply_symm_apply,mul_smul,add_smul]
    exact idealMul hb (show S.field s ^ n ∈ Sections (n • m • S.H) from
      fun y => localPow (hs y) n)
  obtain ⟨u,hu,hu'⟩ := h
  rw [← S.field.injective hu']
  simpa only [Weight,zero_smul,add_zero,natCast_zsmul,mul_smul] using hu

theorem nonnegativePower {Z : Variety k} (Q : Prime Z) (v b : Z.F)
    (hb : b ≠ 0) (h : ∀ n : ℕ, 0 ≤ ord Q (v^n * b)) : 0 ≤ ord Q v := by
  by_cases hv : v = 0
  · simp [hv,ord]
  have h' := h ((ord Q b).natAbs + 1)
  rw [ord,Scheme.ord_mul (pow_ne_zero _ hv) hb,Scheme.ord_pow] at h'
  unfold ord at *
  push_cast at h'
  by_contra! hneg
  have hz := le_abs_self (Z.S.ord b Q.val)
  have hh : Z.S.ord v Q.val ≤ -1 := by omega
  nlinarith [abs_nonneg (Z.S.ord b Q.val)]

theorem oldLift (hs : S.Valid) (hm : 0 < m) (hc : Cartier (m • C.P))
    (hl : ∀ (x : X.S), D.S.val ⤳ x → Order.coheight x = 2 → ∀ b : S.U.F,
      (∀ Q : Prime S.U, S.ν.ι Q.val = x → 0 ≤ ord Q b) → b ∈ LocalImage S.ν 0 x)
    (x : X.S) (hx : Order.coheight x ≤ 2) (hsp : D.S.val ⤳ x)
    (s : S.U.F) (hs' : S.field s ∈ Sections (m • S.H)) : s ∈ LocalImage S.ν (m • C.P) x := by
  have hn := D.dlt.1.2.1.1
  have hP : C.P D.S = 0 := by
    have hcross : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
    exact by_contra fun h => C.avoids.1 ((specializes_iff_mem_closure.mpr hcross.1).mem_closed
      (Graphs.support_closed C.P) (Graphs.support_of_coeff h))
  obtain ⟨V,t,hxV,ht,he⟩ := hc x
  have ht' : ord D.S t = 0 := by
    have ho := he D.S (hsp.mem_open V.isOpen hxV)
    simp [hP] at ho
    exact_mod_cast ho.symm
  have := primeDVR hn D.S
  obtain ⟨u,hu⟩ := restrictOfReg S.ν (show Reg D.S.val t from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ht'.ge)
  obtain ⟨hu0,hu'⟩ := restrictInvOfOrdZero hn ht ht' hu
  have hi : s*u ∈ LocalImage S.ν 0 x := by
    by_cases hx' : D.S.val = x
    · obtain ⟨a,r,hr,hs⟩ := S.ν.birational (s*u)
      refine ⟨a,?_,r,hr,hs⟩
      rw [← hx',← S.ν.generic,← hr]
      refine .inr fun Q hQ => ?_
      rw [Finsupp.zero_apply,add_zero]
      exact (Modification.identity X).pull_germ_nonneg Q hQ r
    have hlt := Order.coheight_add_one_le (show x < D.S.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp,fun h' =>
        hx' (hsp.antisymm (Scheme.le_iff_specializes.mp h')).eq⟩)
    rw [D.S.property] at hlt
    apply hl _ hsp (le_antisymm hx (by norm_num at hlt; exact hlt))
    intro Q hQ
    obtain ⟨e,b,hb,h⟩ := boundedCost hs hm
    apply nonnegativePower Q _ (b*u^e) (mul_ne_zero hb (pow_ne_zero _ hu0))
    intro n
    obtain ⟨f,hf,hr⟩ := h s hs' n
    have heq : LocalEquation ((n+e) • m • C.P) (S.ν.ι Q.val) (t^(n+e)) := by
      refine ⟨V,hQ.symm ▸ hxV,pow_ne_zero _ ht,fun P hp => ?_⟩
      rw [Finsupp.smul_apply,nsmul_eq_mul,he P hp,ord,ord,Scheme.ord_pow]
      push_cast
      rfl
    obtain ⟨a,ha⟩ := regFromEquation hn (hf _) _ heq
    have hr' := Session1.restrict_germ S.ν.ι Q.val a
    rw [ha] at hr'
    have hres := restrictUnique (restrictMul hr (restrictPow hu (n+e))) hr'
    have hrw : (s*u)^n*(b*u^e) = s^n*b*u^(n+e) := by rw [mul_pow,pow_add]; ring
    rw [hrw,hres]
    have := primeDVR S.ν.normal Q
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp ⟨_,rfl⟩
  obtain ⟨f,hf,hr⟩ := hi
  have htloc : Local (m • C.P) x t⁻¹ := .inr fun P hp => by
    rw [he P (hp.mem_open V.isOpen hxV),ord,Scheme.ord_inv]
    simp [ord]
  refine ⟨f*t⁻¹,by simpa using localMul hf htloc,?_⟩
  simpa only [mul_assoc,mul_inv_cancel₀ hu0,mul_one] using restrictMul hr hu'

end BCHM.Comparison.WallChart
end
