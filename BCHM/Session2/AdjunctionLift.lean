module
public import BCHM.Session2.AdjunctionTrace
public import BCHM.Session2.DilutionTrace
public import BCHM.Session2.TraceResidue
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Positive-characteristic extension by residue. In the local surface,
round the coefficients of a real Cartier expansion after taking a high
Frobenius power. A fixed conductor absorbs the rounding error. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {p n r : ℕ}

private theorem roundDiff (Q : Prime X) (t : Fin r → X.F) (h : ∀ i, t i ≠ 0)
    (c : Fin r → ℝ) (q : ℕ) :
    |(ord Q (∏ i, t i ^ ⌊(q:ℝ) * c i⌋) : ℝ) - q * ∑ i, c i * (ord Q (t i) : ℝ)| ≤
      ∑ i, |(ord Q (t i) : ℝ)| := by
  unfold ord
  rw [Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (h i)),Int.cast_sum,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Scheme.ord_zpow,Int.cast_mul,← mul_assoc,← sub_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith only [Int.lt_floor_add_one ((q:ℝ)*c i)],
      by linarith only [Int.floor_le ((q:ℝ)*c i)]⟩)

/-- One common list of local real equations for both divisors.
Only the values at codimension-one generizations and on the normalized
fibre are needed. -/
def LocalRestriction (ν : Normalization P Y) (x : X.S) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (t : Fin r → X.F) (s : Fin r → Y.F),
    (∀ i, t i ≠ 0 ∧ RestrictsFunction ν.ι (t i) (s i) ∧ s i ≠ 0) ∧
    (∀ Q : Prime X, Q.val ⤳ x → D Q = ∑ i, c i * (ord Q (t i) : ℝ)) ∧
    ∀ Q : Prime Y, ν.ι Q.val = x → G Q = ∑ i, c i * (ord Q (s i) : ℝ)

theorem LocalRestriction.sub {ν : Normalization P Y} {x : X.S}
    {D E : Divisor X} {G H : Divisor Y} (h : LocalRestriction ν x D G)
    (h' : LocalRestriction ν x E H) : LocalRestriction ν x (D-E) (G-H) := by
  obtain ⟨m,c,t,s,ht,ha,hb⟩ := h
  obtain ⟨n,d,u,v,hu,hc,hd⟩ := h'
  refine ⟨m+n,Fin.append c (fun i => -d i),Fin.append t u,Fin.append s v,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using ht _
    · simpa using hu _
  · intro Q hQ
    simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.sub_apply,ha Q hQ,hc Q hQ,Fin.sum_univ_add,Fin.append_left,
      Fin.append_right,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  · intro Q hQ
    simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.sub_apply,hb Q hQ,hd Q hQ,Fin.sum_univ_add,Fin.append_left,
      Fin.append_right,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem restrictPowers {f : Y.S ⟶ X.S} (a : Fin r → X.F) (b : Fin r → Y.F)
    (h : ∀ i, RestrictsFunction f (a i) (b i)) (hb : ∀ i, b i ≠ 0)
    (m : Fin r → ℤ) (S : Finset (Fin r)) :
    RestrictsFunction f (∏ i ∈ S, a i ^ m i) (∏ i ∈ S, b i ^ m i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact ⟨1,map_one _,map_one (f.stalkMap _).hom⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    refine restrictMul ?_ ih
    cases m i with
    | ofNat n => simpa using restrictPow (h i) n
    | negSucc n => simpa [zpow_negSucc] using
        Session1.restrict_inv (restrictPow (h i) (n+1)) (pow_ne_zero _ (hb i))

theorem roundedEquations (ν : Normalization P Y) (hn : IsNormal X.S) (x : X.S)
    (D : Divisor X) (G : Divisor Y) (h : LocalRestriction ν x D G) :
    ∃ (A : Divisor X) (b : Prime Y → ℝ), A P = 0 ∧
      ∀ q : ℕ, ∃ (t : X.F) (s : Y.F), t ≠ 0 ∧ RestrictsFunction ν.ι t s ∧ s ≠ 0 ∧
        (∀ Q : Prime X, Q.val ⤳ x → (ord Q t : ℝ) ≤ q * D Q + A Q) ∧
        ∀ Q : Prime Y, ν.ι Q.val = x → q * G Q - b Q ≤ (ord Q s : ℝ) := by
  obtain ⟨r,c,t,s,ht,hD,hG⟩ := h
  choose E hE _ using fun i => principalExists (t i) (ht i).1
  let A := ∑ i, (E i).mapRange (fun x => |x|) abs_zero
  have ha (Q : Prime X) : A Q = ∑ i, |(ord Q (t i) : ℝ)| := by
    unfold A
    rw [Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => congrArg abs ((hE i).2 Q)
  have ho (i) : ord P (t i) = 0 :=
    orderOfRestriction hn ν.generic (ht i).2.1 (ht i).2.2
  refine ⟨A,fun Q => ∑ i, |(ord Q (s i) : ℝ)|,by simp [ha,ho],fun q => ?_⟩
  let m := fun i => ⌊(q:ℝ)*c i⌋
  refine ⟨∏ i, t i ^ m i,∏ i, s i ^ m i,
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ht i).1,
    restrictPowers t s (fun i => (ht i).2.1) (fun i => (ht i).2.2) m Finset.univ,
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ht i).2.2,?_,?_⟩
  · intro Q hQ
    rw [hD Q hQ,ha]
    exact (sub_le_iff_le_add'.mp (abs_le.mp (roundDiff Q t (fun i => (ht i).1) c q)).2)
  · intro Q hQ
    rw [hG Q hQ]
    unfold m
    linarith only [(abs_le.mp (roundDiff Q s (fun i => (ht i).2.2) c q)).1]

variable [IsAlgClosed k] [CharP k p] [Fact p.Prime]

theorem descentOrder (hn : IsNormal X.S) (K : Frame X (n+1)) (P : Prime X)
    (e : ℕ) (D B : Divisor X) (hf : FractionBound D B) (x : X.S) (f : X.F)
    (h : ∀ Q : Prime X, Q.val ⤳ x →
      -((p^e : ℕ) : ℝ) * (D-(K.K+P.divisor+B)) Q - (K.K+P.divisor) Q ≤ (ord Q f : ℝ)) :
    Local D x (operator K p e f) := by
  by_cases hz : f = 0
  · simp [hz,Local]
  by_cases hg : operator K p e f = 0
  · exact .inl hg
  refine .inr fun Q hQ => ?_
  have hb := Dilution.traceOrder hn K Q e hz hg
    (operator_trace K p e f)
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have hq' : (1:ℝ) ≤ (p^e : ℕ) := by exact_mod_cast hq
  have hn' := h Q hQ
  have h0 : 0 ≤ P.divisor Q := primeEffective P Q
  simp only [Finsupp.sub_apply,Finsupp.add_apply] at hn'
  rw [Nat.cast_sub hq,Nat.cast_one] at hb
  have hgt : -⌊D Q⌋ - 1 < ord Q (operator K p e f) := by
    by_contra! hh
    have hh' : (ord Q (operator K p e f) : ℝ) ≤ -(⌊D Q⌋ : ℝ) - 1 := by exact_mod_cast hh
    linarith only [hb,hn',mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (p^e)),
      mul_le_mul_of_nonneg_left (hf Q) (Nat.cast_nonneg (p^e)),
      mul_nonneg (sub_nonneg.mpr hq') h0]
  have hh : -(⌊D Q⌋ : ℝ) ≤ (ord Q (operator K p e f) : ℝ) := by
    exact_mod_cast (show -⌊D Q⌋ ≤ ord Q (operator K p e f) by omega)
  linarith only [hh,Int.floor_le (D Q)]

theorem marginPower (p : ℕ) (hp : p.Prime) (s : Finset (Prime Y))
    (a b : Prime Y → ℝ) (h : ∀ Q ∈ s, 0 < b Q) :
    ∃ e : ℕ, ∀ Q ∈ s, a Q < (p^e : ℕ) * b Q := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (∑ Q ∈ s, |a Q / b Q|)
    (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  refine ⟨e,fun Q hQ => ?_⟩
  rw [Nat.cast_pow,← div_lt_iff₀ (h Q hQ)]
  exact lt_of_le_of_lt ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun T => |a T / b T|) (fun _ _ => abs_nonneg _) hQ)) he

private theorem liftInput (ν : Normalization P Y) (hn : IsNormal X.S) (K : Frame X (n+1))
    (R : Frame Y n) (hr : Residue ν K R) (x : X.S) (hc : Order.coheight x = 2)
    (hp : P.val ⤳ x) (B D : Divisor X) (F : Divisor Y)
    (h : LocalRestriction ν x (D-(K.K+P.divisor+B)) F)
    (s : Finset (Prime Y)) (hs : ∀ Q, Q ∈ s ↔ ν.ι Q.val = x) (hs' : s.Nonempty)
    (z : Y.F) (hz : z ≠ 0) (hpos : ∀ Q ∈ s, 0 < 1 + R.K Q + (ord Q z : ℝ) + F Q) :
    ∃ (e : ℕ) (w : X.F) (u : Y.F), RestrictsFunction ν.ι w u ∧ operator R p e u = z ∧
      ∀ Q : Prime X, Q.val ⤳ x →
        -((p^e : ℕ) : ℝ) * (D-(K.K+P.divisor+B)) Q - (K.K+P.divisor) Q ≤ (ord Q w : ℝ) := by
  have := ν.finite
  obtain ⟨U,ha,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨A,b,hA,he⟩ := roundedEquations ν hn x _ _ h
  obtain ⟨c,hc',hcond⟩ := localConductor ν hn x hc hp (K.K+P.divisor-A)
    (by simp [Prime.divisor,hA,hr.1])
  obtain ⟨e,hbound⟩ := marginPower p (Fact.out : p.Prime) s
    (fun Q => (ord Q c : ℝ) + 1 + R.K Q + b Q)
    (fun Q => 1 + R.K Q + (ord Q z : ℝ) + F Q) hpos
  have hu (Q : Prime Y) (hQ : Q ∈ s) : Q.val ∈ ν.ι ⁻¹ᵁ U := by
    change ν.ι Q.val ∈ U
    rwa [(hs Q).mp hQ]
  obtain ⟨w,hw,hw0,hw'⟩ := simultaneousTrace (p := p) ν.normal R e _
    (ha.preimage ν.ι) s hu hs'
  obtain ⟨t,r,ht,ht',hr',htQ,hrQ⟩ := he (p^e)
  let v := z^(p^e)*w
  have hv : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) hw0
  have hval (Q : Prime Y) (hQ : ν.ι Q.val = x) : ord Q c ≤ ord Q (v*r) := by
    have hQ' := (hs Q).mpr hQ
    have h₁ := hbound Q hQ'
    have h₂ := hw' Q hQ'
    have h₃ := hrQ Q hQ
    apply (Int.cast_le (R := ℝ)).mp
    unfold ord at *
    rw [Scheme.ord_mul hv hr',show v = z^(p^e)*w from rfl,Scheme.ord_mul (pow_ne_zero _ hz) hw0,
      Scheme.ord_pow,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linarith only [h₁,h₂,h₃]
  obtain ⟨f,hf,hres⟩ := hcond _ (mul_ne_zero hv hr') hval
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hv hr' (restrictUnique hres ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  refine ⟨e,f/t,v,?_,?_,fun Q hQ => ?_⟩
  · simpa only [div_eq_mul_inv,mul_inv_cancel_right₀ hr'] using
      restrictMul hres (Session1.restrict_inv ht' hr')
  · unfold v
    rw [operator_mul,hw,mul_one]
  · have h₁ := hf.resolve_left hf0 Q hQ
    have h₂ := htQ Q hQ
    rw [Finsupp.sub_apply] at h₁
    unfold ord at *
    rw [Scheme.ord_div _ hf0 ht,Int.cast_sub]
    linarith only [h₁,h₂]

theorem surfaceLift (p : ℕ) [CharP k p] [Fact p.Prime]
    (ν : Normalization P Y) (hn : IsNormal X.S) (K : Frame X (n+1))
    (R : Frame Y n) (hr : Residue ν K R) (x : X.S) (hc : Order.coheight x = 2)
    (hp : P.val ⤳ x) (B D : Divisor X) (F : Divisor Y)
    (h : LocalRestriction ν x (D-(K.K+P.divisor+B)) F)
    (hf : FractionBound D B) (z : Y.F)
    (hpos : ∀ Q : Prime Y, ν.ι Q.val = x → 0 < 1 + R.K Q + (ord Q z : ℝ) + F Q)
    (hd : D P = 0) : z ∈ LocalImage ν D x := by
  have := ν.finite
  by_cases hz : z = 0
  · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (ν.ι.stalkMap _).hom).trans hz.symm⟩
  have hfin : {Q : Prime Y | ν.ι Q.val = x}.Finite :=
    (ν.ι.finite_preimage_singleton x).preimage (Set.injOn_of_injective Subtype.val_injective)
  let s := hfin.toFinset
  have hs (Q) : Q ∈ s ↔ ν.ι Q.val = x := hfin.mem_toFinset
  by_cases hs' : s.Nonempty
  · obtain ⟨e,w,u,hwu,hu,hw⟩ := liftInput (p := p) ν hn K R hr x hc hp B D F h s hs hs'
      z hz (fun Q hQ => hpos Q ((hs Q).mp hQ))
    obtain ⟨t,ht,ht'⟩ := residue hn K R hr e w _ u hwu (operator_trace K p e _)
    rw [← (trace_iff R p e u t).mp ht',hu] at ht
    refine ⟨operator K p e w,?_,ht⟩
    exact descentOrder hn K P e D B hf x w hw
  obtain ⟨b,hb,hb'⟩ := localConductor ν hn x hc hp D hd
  exact hb' z hz (fun Q hQ => (hs' ⟨Q,(hs Q).mpr hQ⟩).elim)

end BCHM.Adjunction
end
