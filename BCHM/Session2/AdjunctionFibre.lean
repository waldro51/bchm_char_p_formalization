module
public import BCHM.Session2.AdjunctionValue
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A branch with different less than one is the only branch in the
fibre. The sharp lifting bound gives every regular function there and
also bounds the order of a complementary canonical section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {P : Prime X}
  {n p : ℕ} [CharP k p] [Fact p.Prime]

theorem strictFibre (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (ν : Normalization P Y) (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (hc : Order.coheight (ν.ι Q.val) = 2)
    (B : Divisor X) (hb : 0 ≤ B) (Θ : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ))
    (hΘ : Θ Q < 1) :
    (∀ T : Prime Y, ν.ι T.val = ν.ι Q.val → T = Q) ∧
    ∀ z : Y.F, 0 ≤ ord Q z → z ∈ LocalImage ν 0 (ν.ι Q.val) := by
  have hp : P.val ⤳ ν.ι Q.val := ν.generic ▸ (genericPoint_specializes Q.val).map ν.ι.continuous
  have lift (z : Y.F) (hz : ∀ T : Prime Y, ν.ι T.val = ν.ι Q.val →
      Θ T < 1 + (ord T z : ℝ)) : z ∈ LocalImage ν 0 (ν.ι Q.val) := by
    have h0 : LocalRestriction ν (ν.ι Q.val) 0 0 := .zero
    refine surfaceLift p ν hx K R hr _ hc hp B 0 _ (h0.sub h)
      (fun T => by simpa using hb T) z (fun T hT => ?_) rfl
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
    linarith only [hz T hT]
  have := ν.finite
  obtain ⟨U,hu,hq,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (ν.ι Q.val))
  have hfin : {T : Prime Y | ν.ι T.val = ν.ι Q.val}.Finite :=
    (ν.ι.finite_preimage_singleton _).preimage (Set.injOn_of_injective Subtype.val_injective)
  let s := hfin.toFinset
  have hs (T) : T ∈ s ↔ ν.ι T.val = ν.ι Q.val := hfin.mem_toFinset
  have hU (T) (hT : T ∈ s) : T.val ∈ ν.ι ⁻¹ᵁ U := by
    change ν.ι T.val ∈ U
    rwa [(hs T).mp hT]
  obtain ⟨t,ht,htQ,ht'⟩ := separate ν.normal _ (hu.preimage ν.ι) s hU Q ((hs Q).mpr rfl)
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ T ∈ s, |Θ T|)
  have hm0 := lt_of_le_of_lt (Finset.sum_nonneg (s := s) (f := fun T => |Θ T|)
    (fun T _ => abs_nonneg _)) hm
  have hpow (T : Prime Y) : ord T (t^m) = (m:ℤ)*ord T t := by unfold ord; rw [Scheme.ord_pow]
  have hm' (T) (hT : T ∈ s) (he : T ≠ Q) : (m:ℝ) ≤ ord T (t^m) := by
    rw [hpow,Int.cast_mul,Int.cast_natCast]
    exact le_mul_of_one_le_right hm0.le (by exact_mod_cast (show 1 ≤ ord T t from ht' T hT he))
  have hQ : ord Q (t^m) = 0 := by rw [hpow,htQ,mul_zero]
  obtain ⟨u,hu,hu'⟩ := lift (t^m) (by
    intro T hT
    by_cases he : T = Q
    · subst T;simpa [hQ] using hΘ
    have hsT := (hs T).mpr hT
    have hlt := (le_abs_self (Θ T)).trans_lt ((Finset.single_le_sum
      (fun T _ => abs_nonneg (Θ T)) hsT).trans_lt hm)
    linarith only [hlt,hm' T hsT he])
  obtain ⟨a,ha,ha'⟩ := unitOfImage hx hu hu' (pow_ne_zero _ ht) hQ
  have unique (T : Prime Y) (hT : ν.ι T.val = ν.ι Q.val) : T = Q := by
    by_contra he
    have ha'' : ∃ b : X.S.presheaf.stalk (ν.ι T.val), IsUnit b ∧
        algebraMap _ X.S.functionField b = u := hT.symm ▸ ⟨a,ha,ha'⟩
    obtain ⟨b,hb,hb'⟩ := ha''
    have hres := Session1.restrict_germ ν.ι T.val b
    rw [hb'] at hres
    have h₀ := hm' T ((hs T).mpr hT) he
    rw [restrictUnique hu' hres,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit
      (hb.map (ν.ι.stalkMap T.val).hom),Int.cast_zero] at h₀
    exact hm0.not_ge h₀
  refine ⟨unique,fun z hz => lift z ?_⟩
  intro T hT
  rw [unique T hT]
  exact hΘ.trans_le (le_add_of_nonneg_right (by exact_mod_cast hz))

theorem complementaryBound (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (ν : Normalization P Y) (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (hc : Order.coheight (ν.ι Q.val) = 2)
    (hQ : ∀ T : Prime Y, ν.ι T.val = ν.ι Q.val → T = Q)
    (C : Divisor X) (hc' : IntegralDiv C) (hP : C P = 0) (H : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (C-(K.K+P.divisor)) H)
    (z : ℤ) (hz : Value ν Q C z) : R.K Q + H Q ≤ z := by
  have hp : P.val ⤳ ν.ι Q.val := ν.generic ▸ (genericPoint_specializes Q.val).map ν.ι.continuous
  obtain ⟨t,ht,ho,ht'⟩ := prescribedOrder ν Q (R.K+H)
  have h' : LocalRestriction ν (ν.ι Q.val) (C-(K.K+P.divisor+0)) H := by simpa using h
  have hf : FractionBound C 0 := by
    intro T
    obtain ⟨m,hm⟩ := hc' T
    simp [hm]
  have hres := surfaceLift p ν hx K R hr _ hc hp 0 C _ h' hf t (by
    intro T hT
    have hm := ht' T hT
    rw [Finsupp.add_apply] at hm
    linarith only [hm]) hP
  have hle := hz.2 _ hres ht
  rw [ho,Finsupp.add_apply,neg_le_neg_iff] at hle
  exact Int.ceil_le.mp hle

end BCHM.Adjunction.Duality
end
