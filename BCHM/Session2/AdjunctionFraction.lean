module
public import BCHM.Session2.AdjunctionLift
public import BCHM.Session2.AdjunctionRelation
public import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The left-hand inclusion on a normalized branch gives the sharp
fractional bound by testing a single local order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p n r : ℕ}

theorem LocalRestriction.ofReal (ν : Normalization P Y) (hn : IsNormal X.S)
    (Q : Prime Y) {D : Divisor X} {G : Divisor Y} (A : Fin r → Divisor X) (c : Fin r → ℝ)
    (hD : D = ∑ i, c i • A i)
    (h : ∀ R : Prime Y, ∃ (a : Fin r → X.F) (b : Fin r → Y.F),
      (∀ i, LocalEquation (A i) (ν.ι R.val) (a i) ∧ RestrictsFunction ν.ι (a i) (b i) ∧ b i ≠ 0) ∧
        G R = ∑ i, c i * (ord R (b i) : ℝ)) :
    LocalRestriction ν (ν.ι Q.val) D G := by
  obtain ⟨a,b,ha,_⟩ := h Q
  choose V hv he using fun i => (ha i).1
  refine ⟨r,c,a,b,fun i => ⟨(he i).1,(ha i).2⟩,?_,?_⟩
  · intro R hR
    rw [hD,Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.smul_apply,smul_eq_mul,(he i).2 R (hR.mem_open (V i).isOpen (hv i))]
  · intro R hR
    obtain ⟨t,s,ht,hs⟩ := h R
    rw [hs]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℤ => c i * z)
      (Session1.order_agreement (t := 1) hn R (ht i).1 (hR.symm ▸ (ha i).1) (he i).1
        (by simpa using (ht i).2.1) (by simpa using (ha i).2.1) (ha i).2.2)

theorem LocalRestriction.ofRational (ν : Normalization P Y) (hn : IsNormal X.S)
    (Q : Prime Y) {D : Divisor X} {G : Divisor Y} (h : Restriction ν.ι D G) :
    LocalRestriction ν (ν.ι Q.val) D G := by
  obtain ⟨m,hm,_,_,h⟩ := h
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  apply LocalRestriction.ofReal ν hn Q (fun _ : Fin 1 => m • D) (fun _ => (m:ℝ)⁻¹)
  · simp only [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']
  · intro R
    obtain ⟨a,b,ha,hb,hb',he⟩ := h R
    exact ⟨fun _ => a,fun _ => b,fun _ => ⟨ha,hb,hb'⟩,by
      rw [Fin.sum_univ_one,← he,inv_mul_cancel_left₀ hm']⟩

theorem prescribedOrder (ν : Normalization P Y) (Q : Prime Y) (D : Divisor Y) :
    ∃ z : Y.F, z ≠ 0 ∧ ord Q z = -⌈D Q⌉ ∧
      ∀ R : Prime Y, ν.ι R.val = ν.ι Q.val → 0 < 1 + (ord R z : ℝ) + D R := by
  have := ν.finite
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (ν.ι Q.val))
  have hfin : {R : Prime Y | ν.ι R.val = ν.ι Q.val}.Finite :=
    (ν.ι.finite_preimage_singleton _).preimage (Set.injOn_of_injective Subtype.val_injective)
  let s := hfin.toFinset
  have hs (R) : R ∈ s ↔ ν.ι R.val = ν.ι Q.val := hfin.mem_toFinset
  have hu (R : Prime Y) (hR : R ∈ s) : R.val ∈ ν.ι ⁻¹ᵁ U := by
    change ν.ι R.val ∈ U
    rwa [(hs R).mp hR]
  obtain ⟨t,ht,htQ,ht'⟩ := separate ν.normal _ (ha.preimage ν.ι) s hu Q ((hs Q).mpr rfl)
  have := primeStalkDVR ν.normal Q
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (Y.S.presheaf.stalk Q.val)
  let π := Graphs.germ Y Q.val u
  have hπ : π ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  let z := π ^ (-⌈D Q⌉)
  have hz : z ≠ 0 := zpow_ne_zero _ hπ
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ R ∈ s, |(ord R z : ℝ) + D R|)
  have he (R : Prime Y) : ord R (z*t^m) = ord R z + m * ord R t := by
    unfold ord
    rw [Scheme.ord_mul hz (pow_ne_zero _ ht),Scheme.ord_pow]
  have hQ : ord Q (z*t^m) = -⌈D Q⌉ := by
    rw [he Q,htQ,mul_zero,add_zero]
    exact Scheme.ord_zpow_algebraMap_irreducible hu _
  refine ⟨z*t^m,mul_ne_zero hz (pow_ne_zero _ ht),hQ,fun R hR => ?_⟩
  by_cases heq : R = Q
  · subst R
    rw [hQ,Int.cast_neg]
    linarith only [Int.ceil_lt_add_one (D Q)]
  have hr := (hs R).mpr hR
  have h₁ := (neg_le_abs _).trans_lt ((Finset.single_le_sum
    (fun R _ => abs_nonneg ((ord R z : ℝ) + D R)) hr).trans_lt hm)
  have h₂ : (1 : ℝ) ≤ ord R t := by exact_mod_cast (show 1 ≤ ord R t from ht' R hr heq)
  rw [he R,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [h₁,le_mul_of_one_le_right (Nat.cast_nonneg m) h₂]

variable [IsAlgClosed k] [CharP k p] [Fact p.Prime]

theorem fractionBound (p : ℕ) [CharP k p] [Fact p.Prime] (ν : Normalization P Y)
    (hn : IsNormal X.S) (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (Q : Prime Y) (hc : Order.coheight (ν.ι Q.val) = 2)
    (B D : Divisor X) (Θ G : Divisor Y)
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ))
    (hf : FractionBound D B) (hd : D P = 0) (hg : Restriction ν.ι D G) :
    G Q - (⌊G Q⌋ : ℝ) ≤ Θ Q := by
  obtain ⟨z,hz,ho,hpos⟩ := prescribedOrder ν Q (G-Θ)
  have hP : P.val ⤳ ν.ι Q.val := ν.generic ▸ (genericPoint_specializes Q.val).map ν.ι.continuous
  obtain ⟨w,hw,hr'⟩ := surfaceLift p ν hn K R hr _ hc hP B D _
    ((LocalRestriction.ofRational ν hn Q hg).sub h) hf z (fun T hT => by
      have := hpos T hT
      simp only [Finsupp.add_apply,Finsupp.sub_apply] at this ⊢
      linarith only [this]) hd
  have hle := restrictionOrder hn ν.ι Q z hz hw hr' hg
  rw [ho,Int.cast_neg] at hle
  have hfloor : ⌈(G-Θ) Q⌉ ≤ ⌊G Q⌋ := Int.le_floor.mpr (by linarith only [hle])
  have hceil := Int.le_ceil ((G-Θ) Q)
  rw [Finsupp.sub_apply] at hceil
  exact sub_le_comm.mp (hceil.trans (Int.cast_le.mpr hfloor))

end BCHM.Adjunction
end
