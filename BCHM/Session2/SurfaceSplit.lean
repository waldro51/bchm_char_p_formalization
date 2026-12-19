module
public import BCHM.Session2.AdjunctionFraction
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.AdjunctionBranches
import BCHM.Session3.Crossings
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Trace at the generic point of a codimension two stratum. The conductor
on the normalization absorbs both the rounding errors of the equations
and the part of the test divisor away from the floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Surface
open Adjunction Frobenius
variable {k : Type u} [Field k] {X S : Variety k} {L : Prime X} {p n : ℕ}

theorem branch (hn : IsNormal X.S) (hX : QFactorial X) (ν : Normalization L S)
    (x : X.S) (hc : Order.coheight x = 2) (hx : x ∈ L.locus) :
    ∃ Q : Prime S, ν.ι Q.val = x := by
  have := ν.finite
  have him : L.locus ⊆ Set.range ν.ι := closure_minimal
    (Set.singleton_subset_iff.mpr ⟨_,ν.generic⟩) ν.ι.isClosedMap.isClosed_range
  obtain ⟨y,rfl⟩ := him hx
  obtain ⟨R,hr,hR⟩ := throughPoint hn L _ (specializes_iff_mem_closure.mpr hx)
    (by intro he; rw [he,L.property] at hc; norm_num at hc)
  obtain ⟨Q,_,hQ⟩ := branchThrough hn ν.normal L R hr.symm
    (hX _ (primeIntegral R)) ν.ι him y hx hR
  exact ⟨Q,onlyBranchPrimes ν _ hc Q
    ((specializes_iff_mem_closure.mpr hQ).map ν.ι.continuous)⟩

theorem unitOrder (hn : IsNormal X.S) (ν : Normalization L S)
    (y : S.S) {g : X.F} (hg : Local 0 (ν.ι y) g) (hr : RestrictsFunction ν.ι g 1) :
    g ≠ 0 ∧ ∀ Q : Prime X, Q.val ⤳ ν.ι y → ord Q g = 0 := by
  obtain ⟨t,ht⟩ := regOfLocal hn hg
  have h := Session1.restrict_germ ν.ι y t
  rw [ht] at h
  have he := restrictUnique h hr
  have h1 : ν.ι.stalkMap y t = 1 := IsFractionRing.injective
    (S.S.presheaf.stalk y) S.S.functionField (he.trans (map_one _).symm)
  have hu : IsUnit t := (isUnit_map_iff (ν.ι.stalkMap y).hom _).mp
    (show IsUnit (ν.ι.stalkMap y t) from h1.symm ▸ isUnit_one)
  refine ⟨ht ▸ Scheme.algebraMap_functionField_ne_zero hu.ne_zero,fun Q hQ => ?_⟩
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := Q.val)
    (hu.map (X.S.presheaf.stalkSpecializes hQ).hom)
  rw [Session3.compatibleGerm Q hQ,ht] at h0
  exact h0

variable [IsAlgClosed k] [CharP k p] [Fact p.Prime]

theorem testInput (p : ℕ) [CharP k p] [Fact p.Prime]
    (ν : Normalization L S) (hn : IsNormal X.S) (K : Frame X (n+1))
    (R : Frame S n) (B : Divisor X) (Θ : Divisor S) (hB : Adjoins ν K R B Θ)
    (P : Prime S) (hc : Order.coheight (ν.ι P.val) = 2)
    (hp : L.val ⤳ ν.ι P.val)
    (ht : ∀ Q : Prime S, ν.ι Q.val = ν.ι P.val → Θ Q < 1)
    (T : Divisor X) (hT : T L = 0) (v : ℕ) :
    ∃ (e : ℕ) (w : X.F), 0 < e ∧ v < p^e ∧
      RestrictsFunction ν.ι (operator K p e w) 1 ∧
      ∀ Q : Prime X, Q.val ⤳ ν.ι P.val →
        ((p^e : ℕ) : ℝ) * (K.K+L.divisor+B) Q - (K.K+L.divisor) Q + T Q ≤ (ord Q w : ℝ) := by
  have := ν.finite
  let x := ν.ι P.val
  have hzero : LocalRestriction ν x 0 0 :=
    ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      fun _ _ => by simp,fun _ _ => by simp⟩
  have h := hzero.sub (LocalRestriction.ofRational ν hn P hB.2.2.2)
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨A,b,hA,he⟩ := roundedEquations ν hn x _ _ h
  obtain ⟨c,hc',hcond⟩ := localConductor ν hn x hc hp (K.K+L.divisor-A-T)
    (by simp [Prime.divisor,hA,hB.1.1,hT])
  have hfin : {Q : Prime S | ν.ι Q.val = x}.Finite :=
    (ν.ι.finite_preimage_singleton x).preimage (Set.injOn_of_injective Subtype.val_injective)
  let s := hfin.toFinset
  have hs (Q) : Q ∈ s ↔ ν.ι Q.val = x := hfin.mem_toFinset
  obtain ⟨d,hbound⟩ := marginPower p (Fact.out : p.Prime) s
    (fun Q => (ord Q c : ℝ) + 1 + R.K Q + b Q)
    (fun Q => 1 - Θ Q) (fun Q hQ => sub_pos.mpr (ht Q ((hs Q).mp hQ)))
  let e := d + v + 1
  have hq : e < p^e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hu (Q : Prime S) (hQ : Q ∈ s) : Q.val ∈ ν.ι ⁻¹ᵁ U := by
    change ν.ι Q.val ∈ U
    rwa [(hs Q).mp hQ]
  obtain ⟨w,hw,hw0,hw'⟩ := simultaneousTrace (p := p) ν.normal R e _
    (ha.preimage ν.ι) s hu ⟨P,(hs P).mpr rfl⟩
  obtain ⟨t,r,ht0,ht',hr',htQ,hrQ⟩ := he (p^e)
  have hval (Q : Prime S) (hQ : ν.ι Q.val = x) : ord Q c ≤ ord Q (w*r) := by
    have hQ' := (hs Q).mpr hQ
    have h₁ := (hbound Q hQ').trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (show d ≤ e by unfold e; omega))) (sub_nonneg.mpr (ht Q hQ).le))
    have h₂ := hw' Q hQ'
    have h₃ := hrQ Q hQ
    simp only [Finsupp.sub_apply,Finsupp.zero_apply,Finsupp.add_apply] at h₃
    apply (Int.cast_le (R := ℝ)).mp
    unfold ord at *
    rw [Scheme.ord_mul hw0 hr',Int.cast_add]
    linarith only [h₁,h₂,h₃]
  obtain ⟨f,hf,hres⟩ := hcond _ (mul_ne_zero hw0 hr') hval
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hw0 hr' (restrictUnique hres ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  have hr : RestrictsFunction ν.ι (f/t) w := by
    simpa only [div_eq_mul_inv,mul_inv_cancel_right₀ hr'] using
      restrictMul hres (Session1.restrict_inv ht' hr')
  obtain ⟨u,hu,hu'⟩ := residue hn K R hB.1 e (f/t) _ w hr (operator_trace K p e _)
  rw [← (trace_iff R p e w u).mp hu',hw] at hu
  refine ⟨e,f/t,Nat.succ_pos _,lt_trans (by unfold e; omega) hq,hu,fun Q hQ => ?_⟩
  have h₁ := hf.resolve_left hf0 Q hQ
  have h₂ := htQ Q hQ
  simp only [Finsupp.sub_apply,Finsupp.zero_apply] at h₁ h₂
  unfold ord at *
  rw [Scheme.ord_div _ hf0 ht0,Int.cast_sub]
  linarith only [h₁,h₂]

theorem splitWithPrime (p : ℕ) [CharP k p] [Fact p.Prime]
    (hn : IsNormal X.S) (ν : Normalization L S)
    (K : Frame X (n+1)) (R : Frame S n)
    (B : Divisor X) (Θ : Divisor S) (hB : Adjoins ν K R B Θ)
    (x : X.S) (hx : Order.coheight x = 2) (hL : x ∈ L.locus)
    (ht : ∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) :
    (∃ Q : Prime S, ν.ι Q.val = x) → Splits p K B x := by
  rintro ⟨P,rfl⟩
  intro b hb hb'
  obtain ⟨Z,hZ,_⟩ := principalExists b hb
  let T := Z - (ord L b : ℝ) • L.divisor
  have hT : T L = 0 := by simp [T,hZ.2,Prime.divisor]
  have hp := specializes_iff_mem_closure.mpr hL
  have hpos (Q : Prime X) (hQ : Q.val ⤳ ν.ι P.val) : 0 ≤ T Q := by
    by_cases he : L = Q
    · rw [← he,hT]
    obtain ⟨t,ht⟩ := hb'
    have ho : 0 ≤ (ord Q b : ℝ) := by
      rw [← ht]
      exact (Modification.identity X).pull_germ_nonneg Q hQ t
    simpa [T,Prime.divisor,he,hZ.2] using ho
  obtain ⟨e,w,he,hq,hr,hw⟩ := testInput p ν hn K R B Θ hB P hx hp
    (fun Q hQ => (ht Q hQ).2) T hT (ord L b).toNat
  have hfrac : FractionBound 0 B := fun Q => by simpa using hB.2.2.1 Q
  have hreg := descentOrder (p := p) hn K L e 0 B hfrac (ν.ι P.val) w (by
    intro Q hQ
    rw [Finsupp.sub_apply,Finsupp.zero_apply,zero_sub,neg_mul_neg]
    exact (le_add_of_nonneg_right (hpos Q hQ)).trans (hw Q hQ))
  let g := operator K p e w
  obtain ⟨hg,hunit⟩ := unitOrder hn ν P.val hreg hr
  have hw0 : w ≠ 0 := by intro h; exact hg (by rw [h,map_zero])
  refine ⟨e,g⁻¹^(p^e)*w,he,mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg)) hw0,
    (trace_iff K p e _ _).mpr ?_,fun Q hQ => ?_⟩
  · rw [operator_mul,inv_mul_cancel₀ hg]
  have ho : ord Q (g⁻¹^(p^e)*w) = ord Q w := by
    have hu : ord Q g = 0 := hunit Q hQ
    unfold ord at *
    rw [Scheme.ord_mul (pow_ne_zero _ (inv_ne_zero hg)) hw0,Scheme.ord_pow,
      Scheme.ord_inv,hu,neg_zero,mul_zero,zero_add]
  rw [ho]
  have h₁ := hw Q hQ
  simp only [T,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hZ.2] at h₁
  obtain ⟨z,hz,_⟩ := K.coeff Q
  have hv : (ord L b : ℝ) + 1 ≤ (p^e : ℕ) := by
    exact_mod_cast (show ord L b + 1 ≤ ((p^e : ℕ) : ℤ) by omega)
  have h₂ : 0 ≤ B Q := hB.2.2.1 Q
  have h₃ := mul_le_mul_of_nonneg_right hv (primeEffective L Q)
  have hh : (((p^e : ℕ) : ℝ)-1)*B Q ≤
      ((ord Q w - (((p^e : ℕ) : ℤ)-1)*z - ord Q b : ℤ) : ℝ) := by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one]
    rw [← hz]
    linarith only [h₁,h₂,h₃]
  have hh' := (Int.cast_le (R := ℝ)).mpr (Int.ceil_le.mpr hh)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one] at hh'
  rw [← hz] at hh'
  linarith only [hh']

theorem split (p : ℕ) [CharP k p] [Fact p.Prime]
    (hX : QFactorial X) (hn : IsNormal X.S) (ν : Normalization L S)
    (K : Frame X (n+1)) (R : Frame S n)
    (B : Divisor X) (Θ : Divisor S) (hB : Adjoins ν K R B Θ)
    (x : X.S) (hx : Order.coheight x = 2) (hL : x ∈ L.locus)
    (ht : ∀ P : Prime S, ν.ι P.val = x → 0 ≤ Θ P ∧ Θ P < 1) :
    Splits p K B x := by
  exact splitWithPrime p hn ν K R B Θ hB x hx hL ht (branch hn hX ν x hx hL)

end BCHM.Comparison.Surface
end
