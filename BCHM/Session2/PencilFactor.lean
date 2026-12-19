module

import BCHM.Session2.Joint
public import BCHM.Session2.CutBounds
import BCHM.Session2.FloorUnit
import BCHM.Session2.TraceModel
import BCHM.Session2.SourceWeight
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.LocalOrders
import BCHM.Session2.Residues
import BCHM.Session2.PrimeHeight
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Use the old comparison in the horizontal direction of the pencil.
The fixed ideal section is chosen on the first floor. The moving factor
generates at the projected centre, so its contribution to the excess
order vanishes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Cuts
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {G : Cut C} {B : Pencil J}

theorem Cut.firstWitness (G : Cut C) (hg : G.Valid) (hc : Retained C) :
    ∃ R : Side C D.S, Nonempty (Cuts.Witness R G G.H) := by
  obtain ⟨hη,_,_,_,_,_,R,U,hr,_,⟨E,ν,hν,_,_,_,hH,_,hs⟩,_⟩ := hg
  obtain ⟨P,hP,_⟩ := R.s.primeOver R.normal E
  have he : R.ν.ι (R.r.f P.val) = C.x := by
    symm
    apply FloorInput.smallInjective D _ _ (le_of_eq hc)
    change _ = (R.r.f ≫ R.ν.ι ≫ D.f.f) P.val
    rw [R.comm,Scheme.Hom.comp_apply,hP,← ν.generic,← Scheme.Hom.comp_apply,hν,hη]
  let Q : Prime R.U := ⟨R.r.f P.val,FloorInput.primeUnder R.ν.ι R.ν.finite
    (by rw [R.ν.generic,D.S.property]) _ (by rw [he,C.codim])⟩
  have hz := (FloorInput.weightsZero hr hc E Q P hP rfl he).1
  have hu : E.val ∉ R.I.support := by
    intro h
    have he := hr.2.2.2.2.2.2.1 _ h
    rw [E.property] at he
    norm_num at he
  exact ⟨R,⟨⟨hr,E,ν,hz,hu,hH,hs⟩⟩⟩

namespace PencilModel
variable (T : PencilModel B G)

theorem movingOrder {m : ℕ} {s : G.G.F} (a : Modification Y T.R.T)
    (E : Prime Y) {d : ℝ} (hd : PullbackCoeff a T.H E d)
    (hs : GeneratesAt G.H m s (T.R.π (a.f E.val))) :
    (m:ℝ)*d = -(ord E (a.pull (T.R.ι s)):ℝ) := by
  obtain ⟨hs,V,hV,hg⟩ := hs
  have h0 := (map_ne_zero T.R.ι).mpr hs
  have hm := coeffSmul hd (m:ℝ)
  rw [Nat.cast_smul_eq_nsmul] at hm
  apply hm.unique _ T.R.normal
  refine ⟨T.R.π ⁻¹ᵁ V,1,fun _ => -1,fun _ => T.R.ι s,hV,fun _ => h0,fun P hP => ?_,by simp⟩
  have h₁ := restrictionOrder G.normal T.R.π P _ h0
    (show Local (m • G.H) (T.R.π P.val) s from .inr fun Q hQ => by
      simpa only [Finsupp.smul_apply,nsmul_eq_mul] using
        (hg Q (hQ.mem_open V.isOpen hP)).ge)
    (T.R.pull s) (restrictionNat T.pol m)
  have h₂ := restrictionOrder G.normal T.R.π P _ (inv_ne_zero h0)
    (show Local (-(m • G.H)) (T.R.π P.val) s⁻¹ from .inr fun Q hQ => by
      simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
      unfold ord at hg
      linarith only [hg Q (hQ.mem_open V.isOpen hP)])
    (by simpa using T.R.pull s⁻¹ : RestrictsFunction T.R.π s⁻¹ (T.R.ι s)⁻¹)
    (show Restriction T.R.π (-(m • G.H)) (-(m • T.H)) by
      simpa using restrictionSub (restrictionNat T.pol 0) (restrictionNat T.pol m))
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finset.univ_unique,
    Finset.sum_singleton,neg_mul,one_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem constantSection {m : ℕ} (z : X.S.presheaf.stalk C.x)
    (hz : Cuts.value X C.x z ∈ Sections (m • C.P)) :
    ∃ (f : B.Y.F) (s : T.U.F), f ∈ Sections (m • B.P) ∧
      RestrictsFunction T.ν.ι f s ∧ T.field s = T.R.ι (G.res z) := by
  obtain ⟨s,hs,hf⟩ := T.coefficients _ _ ⟨z,rfl,rfl⟩
  have hp : PullsTo B.r (m • C.P) (m • B.P) := by
    intro E
    simpa only [Nat.cast_smul_eq_nsmul,Finsupp.smul_apply,nsmul_eq_mul]
      using coeffSmul (B.pull E) (m:ℝ)
  exact ⟨_,s,sectionPull B.r D.dlt.1.2.1.1 hp hz,hs,hf⟩

end PencilModel

set_option maxHeartbeats 900000 in
-- @supports cmp:pencil-model
-- @proof cmp:pencilFixedFactor | 4395 | hard
/-- One fixed conductor factor gives pencil leading terms with uniformly
bounded excess order in arbitrarily large degrees of any progression. -/
theorem pencilFixedFactor [IsAlgClosed k] (hc : Retained C) (hb : B.Properties)
    (hg : G.Valid) (T : PencilModel B G) (hy : IsNormal Y.S)
    (a : Modification Y T.R.T) (E : Prime Y)
    (V : B.V.S.affineOpens) (hv : T.π (a.f E.val) ∈ V.1)
    (d : ℝ) (hd : PullbackCoeff a T.H E d) (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, ∀ N : ℕ, ∃ (m : ℕ) (f : B.Y.F) (s : T.U.F), N < m ∧ q ∣ m ∧
      IsSection B.P (B.f.f ⁻¹ᵁ V.1) m f ∧ RestrictsFunction T.ν.ι f s ∧ s ≠ 0 ∧
      (ord E (a.pull (T.field s)) : ℝ) + m*d ≤ c := by
  have := D.affine
  obtain ⟨R,⟨A⟩⟩ := G.firstWitness hg hc
  obtain ⟨N,hN⟩ := A.valid.2.2.2.2.2.2.2
  have hh (l : ℕ) : R.image l 0 ⊆ Sections (l • R.H) := by
    simpa [Side.weight] using (hN l 0).1
  have hl (l : ℕ) (h : N ≤ l) : IdealSections R.I (l • R.H) ⊆ R.image l 0 := by
    simpa [Side.weight] using (hN l 0).2 (by simp;exact_mod_cast h)
  obtain ⟨e,s,t,he,hs,ht,ht'⟩ := A.fixed hh hl
  obtain ⟨m,hm,ha⟩ := finiteSpans A.valid.2.1 A.valid.1
  obtain ⟨_,r,u,hu,hgen⟩ := ha m (dvd_refl m)
  obtain ⟨j,hj⟩ := hgen (A.ν.ι (T.R.π (a.f E.val)))
  obtain ⟨v,hv',hvg⟩ := A.leading (hu j) hj
  have hv0 := hvg.1
  have ho := T.movingOrder a E hd hvg
  refine ⟨q*((ord E (a.pull (T.R.ι t)):ℝ)+e*d),fun L => ?_⟩
  let n := L+1
  have hu' : u j ^ n ∈ Sections ((n*m) • R.H) := by
    rw [mul_smul];exact fun y => localPow (hu j y) n
  have hprod := idealMul hs hu'
  rw [← add_smul] at hprod
  obtain ⟨z,hz,hz'⟩ := A.realize hl (he.trans (Nat.le_add_left e _)) hprod
    (restrictMul (restrictPow hv' n) ht)
  obtain ⟨f,b,hf,hb,hb'⟩ := T.constantSection z hz
  rw [hz'] at hb'
  have hb0 : b ≠ 0 := (map_ne_zero T.field).mp (by
    rw [hb'];exact (map_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ hv0) ht'))
  have hle : n ≤ q*(n*m+e) := le_trans ((Nat.le_mul_of_pos_right n hm).trans
    (Nat.le_add_right _ e)) (Nat.le_mul_of_pos_left _ hq)
  refine ⟨q*(n*m+e),f^q,b^q,hle,dvd_mul_right _ _,sectionOn.mpr ?_,
    restrictPow hb _,pow_ne_zero _ hb0,?_⟩
  · intro x _
    rw [mul_smul]
    exact localPow (hf x) _
  have hvn : a.pull (T.R.ι v) ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hv0)
  have htn : a.pull (T.R.ι t) ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr ht')
  rw [map_pow,hb',map_mul,map_pow,map_pow,map_mul,map_pow,ord,Scheme.ord_pow,
    Scheme.ord_mul (pow_ne_zero _ hvn) htn,Scheme.ord_pow]
  unfold ord at ho ⊢
  push_cast
  apply le_of_eq
  linear_combination (q:ℝ)*n*ho

end BCHM.Comparison
end
