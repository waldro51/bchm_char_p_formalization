module

import BCHM.Session2.Joint
import BCHM.Session1.SystemsTwists
public import BCHM.Session2.CutWeights
import BCHM.Session2.Coefficients
import BCHM.Session2.SourceWeight
import BCHM.Session2.LocalOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Residues
import BCHM.Session2.Sections
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The ambient and restricted orders along a divisorial valuation of
a normalized cut. A single fixed ideal section suffices for all powers
of a generator at the centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Cuts.Witness
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {G J : Cut C} {R : Side C L} {U : Side C M}
  {H : Divisor G.G} {K : Divisor J.G} (A : Witness R G H)

theorem leading {m : ℕ} {u : R.T.F} {x : G.G.S}
    (hs : u ∈ Sections (m • R.H)) (hg : GeneratesAt R.H m u (A.ν.ι x)) :
    ∃ b : G.G.F, RestrictsFunction A.ν.ι u b ∧ GeneratesAt H m b x := by
  obtain ⟨hu,V,hv,he⟩ := hg
  have hm : A.E.val ∈ V := by
    rw [← A.ν.generic]
    exact ((genericPoint_specializes x).map A.ν.ι.continuous).mem_open V.isOpen hv
  have ho : ord A.E u = 0 := by simpa [A.avoids] using he A.E hm
  have := primeDVR R.normal A.E
  obtain ⟨b,hb⟩ := restrictOfReg A.ν (show Reg A.E.val u from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho.ge)
  obtain ⟨hb₀,hb'⟩ := restrictInvOfOrdZero R.normal hu ho hb
  refine ⟨b,hb,hb₀,A.ν.ι ⁻¹ᵁ V,hv,fun Q hQ => ?_⟩
  have h₁ := restrictionOrder R.normal A.ν.ι Q b hb₀ (hs _) hb (restrictionNat A.restriction m)
  have h₂ := restrictionOrder R.normal A.ν.ι Q _ (inv_ne_zero hb₀)
    (show Local (-(m • R.H)) (A.ν.ι Q.val) u⁻¹ from
      .inr fun F hF => by
        simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
        unfold ord at he
        linarith only [he F (hF.mem_open V.isOpen hQ)]) hb'
    (show Restriction A.ν.ι (-(m • R.H)) (-(m • H)) by
      simpa using restrictionSub (restrictionNat A.restriction 0) (restrictionNat A.restriction m))
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

include A in
theorem sectionBound (a : Modification Y G.G) (hy : IsNormal Y.S)
    (Q : Prime Y) (hH : QCartier H) {d : ℝ} (hd : PullbackCoeff a H Q d)
    (m : ℕ) (z : X.S.presheaf.stalk C.x) (hz : value X C.x z ∈ Sections (m • C.P))
    (hn : G.res z ≠ 0) : 0 ≤ (ord Q (a.pull (G.res z)) : ℝ) + m*d := by
  obtain ⟨c,hc,hb⟩ := A.compatible _ _ ⟨z,rfl,rfl⟩
  obtain ⟨_,hu⟩ := A.valid.2.2.2.2.2.2.2
  have h : R.field c ∈ R.image (m:ℤ) 0 := by
    exact ⟨c,⟨_,by simpa [Weight] using hz,hc⟩,rfl⟩
  have hs : R.field c ∈ Sections (m • R.H) := by
    simpa [Side.weight] using (hu _ _).1 h
  exact pulledSectionOrder G.normal hy a Q _ hH hd m (.inr fun P _ =>
    restrictionOrder R.normal A.ν.ι P _ hn (hs _) hb (restrictionNat A.restriction m)) hn

theorem realize {m N : ℕ} {s : R.T.F} {b : G.G.F}
    (hN : ∀ l : ℕ, N ≤ l → IdealSections R.I (l • R.H) ⊆ R.image l 0)
    (hm : N ≤ m) (hs : s ∈ IdealSections R.I (m • R.H)) (hb : RestrictsFunction A.ν.ι s b) :
    ∃ z : X.S.presheaf.stalk C.x, value X C.x z ∈ Sections (m • C.P) ∧ G.res z = b := by
  obtain ⟨w,⟨t,ht,hw⟩,rfl⟩ := hN m hm hs
  obtain ⟨z,hz⟩ := InitialForm.wtReg ht
  obtain ⟨w',hw',hb'⟩ := A.compatible t _ ⟨z,hz,rfl⟩
  rw [← restrictUnique hw hw'] at hb'
  exact ⟨z,by rw [show value X C.x z = t from hz]; simpa [Weight] using ht,restrictUnique hb' hb⟩

theorem fixed {N : ℕ}
    (hh : ∀ l : ℕ, R.image l 0 ⊆ Sections (l • R.H))
    (hN : ∀ l : ℕ, N ≤ l → IdealSections R.I (l • R.H) ⊆ R.image l 0) :
    ∃ (e : ℕ) (s : R.T.F) (t : G.G.F), N ≤ e ∧ s ∈ IdealSections R.I (e • R.H) ∧
      RestrictsFunction A.ν.ι s t ∧ t ≠ 0 := by
  have := D.affine
  obtain ⟨m,hm,ha⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier A.valid.1) A.valid.2.1
  obtain ⟨l,s,_,hl,_,hs,hg⟩ := idealAtPoint R.normal ha _ A.unit 1 N one_pos
  rw [← mul_smul] at hs
  have he := hl.trans (Nat.le_mul_of_pos_right l hm)
  have hv : GeneratesAt R.H (l*m) s (A.ν.ι (genericPoint G.G.S)) := by
    rw [A.ν.generic]
    exact genScale hg
  obtain ⟨t,ht,ht'⟩ := A.leading (hh _ (hN _ he hs)) hv
  exact ⟨l*m,s,t,he,hs,ht,ht'.1⟩

theorem moving (a : Modification Y G.G) (Q : Prime Y)
    {d : ℝ} (hd : PullbackCoeff a H Q d) :
    ∃ (m : ℕ) (u : R.T.F) (b : G.G.F), 0 < m ∧ u ∈ Sections (m • R.H) ∧
      RestrictsFunction A.ν.ι u b ∧ b ≠ 0 ∧ (m : ℝ)*d = -(ord Q (a.pull b) : ℝ) := by
  have := D.affine
  obtain ⟨m,hm,ha⟩ := finiteSpans A.valid.2.1 A.valid.1
  obtain ⟨_,r,s,hs,hg⟩ := ha m (dvd_refl m)
  obtain ⟨i,hi⟩ := hg (A.ν.ι (a.f Q.val))
  obtain ⟨b,hb,hb₀,V,hV,h⟩ := A.leading (hs i) hi
  refine ⟨m,s i,b,hm,hs i,hb,hb₀,?_⟩
  have h₁ := coeffSmul hd (m:ℝ)
  rw [Nat.cast_smul_eq_nsmul] at h₁
  apply h₁.unique _ G.normal
  refine ⟨V,1,fun _ => -1,fun _ => b,hV,fun _ => hb₀,fun P hp => ?_,by simp⟩
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Finset.univ_unique,Finset.sum_singleton,neg_mul,one_mul]
  linarith only [h P hp]

theorem orderLimit (e m : ℕ) (hm : 0 < m) (d d' t : ℝ)
    (h : ∀ n : ℕ, 0 ≤ t - n*(m*d) + (n*m+e : ℕ)*d') : d ≤ d' := by
  by_contra! he
  have hpos : 0 < (m:ℝ)*(d-d') := mul_pos (by exact_mod_cast hm) (sub_pos.mpr he)
  obtain ⟨n,hn⟩ := exists_nat_gt ((t+e*d') / ((m:ℝ)*(d-d')))
  have h₁ := (div_lt_iff₀ hpos).mp hn
  have h₂ := h n
  push_cast at h₂
  linarith only [h₁,h₂]

include A in
theorem compare (B : Witness U J K) (a : Modification Y G.G) (b : Modification Y J.G)
    (hy : IsNormal Y.S) (eq : ∀ z, a.pull (G.res z) = b.pull (J.res z))
    (Q : Prime Y) (hK : QCartier K) {d d' : ℝ}
    (hd : PullbackCoeff a H Q d) (hd' : PullbackCoeff b K Q d') : d ≤ d' := by
  obtain ⟨N,hN⟩ := A.valid.2.2.2.2.2.2.2
  have hh (l : ℕ) : R.image l 0 ⊆ Sections (l • R.H) := by
    simpa [Side.weight] using (hN l 0).1
  have hl (l : ℕ) (h : N ≤ l) : IdealSections R.I (l • R.H) ⊆ R.image l 0 := by
    simpa [Side.weight] using (hN l 0).2 (by simp;exact_mod_cast h)
  obtain ⟨e,s,t,he,hs,ht,ht'⟩ := A.fixed hh hl
  obtain ⟨m,u,v,hm,hu,hv,hv',hvm⟩ := A.moving a Q hd
  refine orderLimit e m hm _ _ (ord Q (a.pull t)) fun n => ?_
  have hu' : u^n ∈ Sections ((n*m) • R.H) := by
    rw [mul_smul];exact fun y => localPow (hu y) n
  have hprod := idealMul hs hu'
  rw [← add_smul] at hprod
  obtain ⟨z,hz,hz'⟩ := A.realize hl (he.trans (Nat.le_add_left e _)) hprod
    (restrictMul (restrictPow hv n) ht)
  have hn : b.pull (J.res z) ≠ 0 := by
    rw [← eq,hz']
    exact (map_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ hv') ht')
  have hbound := B.sectionBound b hy Q hK hd' (n*m+e) z hz ((map_ne_zero _).mp hn)
  rw [← eq,hz',map_mul,map_pow,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr hv'))
    ((map_ne_zero _).mpr ht'),Scheme.ord_pow] at hbound
  rw [hvm]
  unfold ord
  push_cast at hbound ⊢
  linarith only [hbound]

end BCHM.Comparison.Cuts.Witness
end
