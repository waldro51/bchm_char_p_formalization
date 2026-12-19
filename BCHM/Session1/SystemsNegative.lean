module

public import BCHM.Types.Systems
import BCHM.Session1.SystemsCurve
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsOrders
import BCHM.Session1.BoundedAmple
import BCHM.Session1.BoundedJets
import BCHM.Session3.Rational
import BCHM.Session1.BBValuation
import BCHM.Session1.BBLocal
import BCHM.Session1.BBAffine
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BBVeryAmple
import BCHM.Session1.Volume
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.Ordinary
import BCHM.Session1.Normalize
import BCHM.Session1.Linear
import BCHM.Foundations
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import BCHM.Numerical
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-! An effective nonzero horizontal representative obstructs
pseudo-effectivity of the opposite class. The order estimate is made
on the ordinary generic fibre, including over imperfect fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Marked
open Session1 Stacks.Chow
variable {k : Type u} [Field k] {X U : Variety k} {f : X.S ⟶ U.S}
    {A D : Divisor X} {P : Prime X}


private def basePoint (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private theorem embedded (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) :
    ∃ (n : ℕ) (H : Divisor X) (s : Fin n → X.F), Embedding H s := by
  have hπ : ProjectiveOver (X := X) (U := basePoint k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hu : IsIso (basePoint k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨D,ha,_⟩ := effectiveAmple hx hπ
  obtain ⟨m,_,hc,n,s,hs⟩ := BB.veryAmplePower hx hp (BB.affinePower hu ha)
  exact ⟨n,_,s,hc,hs⟩

attribute [local instance] Variety.scalars

private theorem embeddedVolume (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {d r : ℕ} (hd : topologicalKrullDim X.S = d)
    {H : Divisor X} {s : Fin r → X.F} (h : Embedding H s) :
    ∃ c, Volume H d c := by
  obtain ⟨Z,π,hz,hπ,ha⟩ := GrowthBound.ample hp h
  have hv := (volume_spec hx hz hπ hd ⟨h.1,ha⟩).2
  refine ⟨d.factorial * volume d H,?_⟩
  unfold Volume Growth
  simp_rw [mul_div_assoc]
  exact hv.const_mul _

set_option maxHeartbeats 600000 in
private theorem embeddedOrder (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {r : ℕ} {H : Divisor X} {s : Fin r → X.F} (h : Embedding H s)
    (P : Prime X) :
    ∃ c : ℝ, ∀ (m : ℕ) (z : X.F), z ≠ 0 →
      (∀ Q, 0 ≤ (ord Q z : ℝ) + m*H Q) → (ord P z : ℝ) + m*H P ≤ m*c := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, topologicalKrullDim X.S = d := ⟨_,X.genericDimension.2⟩
  have hd' : 0 < d := by
    have h₁ := Order.coheight_le_krullDim P.val
    rw [P.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S)),show Order.krullDim _ = _ from hd] at h₁
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : WithBot ℕ∞) < ↑(1 : ℕ∞)) h₁)
  obtain ⟨c,hvol⟩ := embeddedVolume hx hp hd h
  obtain ⟨i,hi⟩ := h.2.2.1 P.val
  have hi' : (ord P (s i) : ℝ) + H P = 0 := by
    obtain ⟨_,V,hV,he⟩ := hi
    simpa using he P hV
  refine ⟨c,fun m z hz hsec => ?_⟩
  have hsec' : z ∈ complete (m • H) 1 := by
    apply (unroundedSectionTest _ _ _ _ hz).mpr
    intro Q _
    simpa [Finsupp.smul_apply,nsmul_eq_mul] using hsec Q
  obtain ⟨t,ht,hbound⟩ := Jets.order_volume hx hp c hvol hd hd' h P.val i hi m z hsec' hz
  have := primeStalkDVR hx P
  have ht0 : t ≠ 0 := fun e => div_ne_zero hz (pow_ne_zero _ hi.1)
    (ht.symm.trans (by rw [e,map_zero]))
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht0 ha
  have hm : t ∈ IsLocalRing.maximalIdeal _ ^ n := by
    rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (show a ∈ IsLocalRing.maximalIdeal _ by
      rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]; exact ha.not_isUnit) n)
  have hv := Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow t u ha n he
  rw [ht,Scheme.ord_div _ hz (pow_ne_zero _ hi.1),Scheme.ord_pow] at hv
  have hv' := congrArg (Int.cast : ℤ → ℝ) hv
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hv'
  unfold ord at *
  rw [eq_neg_of_add_eq_zero_right hi',mul_neg,← sub_eq_add_neg,hv']
  exact hbound n hm

private theorem orderBound (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (P : Prime X) (A : Divisor X) :
    ∃ c : ℝ, ∀ (m : ℕ) (z : X.F), z ≠ 0 →
      (∀ Q, 0 ≤ (ord Q z : ℝ) + m*A Q) → (ord P z : ℝ) + m*A P ≤ m*c := by
  obtain ⟨r,H,s,he⟩ := embedded hx hp
  obtain ⟨c,hc⟩ := embeddedOrder hx hp he P
  obtain ⟨a,t,ht,h⟩ := (ampleDominates hx (GrowthBound.ample hp he) A).exists
  refine ⟨a*c,fun m z hz hsec => ?_⟩
  have heq (Q : Prime X) :
      (ord Q z : ℝ)+m*A Q ≤ (ord Q (z*t^m) : ℝ)+(m*a : ℕ)*H Q := by
    rw [ord,ord,Scheme.ord_mul hz (pow_ne_zero _ ht),Scheme.ord_pow,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,Nat.cast_mul,add_assoc,mul_assoc,← mul_add]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h Q) (Nat.cast_nonneg _)) _
  refine (heq P).trans ?_
  rw [← mul_assoc,← Nat.cast_mul]
  exact hc _ _ (mul_ne_zero hz (pow_ne_zero _ ht)) (fun Q => (hsec Q).trans (heq Q))


/-- At a horizontal prime the order of a section grows at most linearly
in the tensor power. The rate may depend on the prime. -/
theorem horizontalOrder (hx : IsNormal X.S) (hf : Contraction f)
    (P : Prime X) (hP : Horizontal f P) (A : Divisor X) :
    ∃ c : ℝ, ∀ (m : ℕ) (z : X.F), z ≠ 0 →
      (∀ Q, Horizontal f Q → 0 ≤ (ord Q z : ℝ) + m*A Q) →
      (ord P z : ℝ) + m*A P ≤ m*c := by
  obtain ⟨V,p,hn,hv,hs,_,hgen⟩ := ordinary_fibre hx hf
  have : IsDominant p := ((tfae_isDominant_of_isIntegral p).out 1 2).mpr hgen
  have : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  obtain ⟨j,hj,he,hor⟩ := horizontalPrimes f p hs
  obtain ⟨R,rfl⟩ := (hor P).mpr hP
  let M : Divisor V := Finsupp.comapDomain j A hj.injOn
  obtain ⟨c,hc⟩ := orderBound hn hv R M
  refine ⟨c,fun m z hz h => ?_⟩
  have hα (Q : Prime V) : ord Q (dominantFunctionFieldMap p z) = ord (j Q) z := by
    rw [ord,ord,he]
    exact ord_dominantFunctionFieldMap_of_isPreimmersion p z Q.val
  rw [← hα]
  refine hc m _ ((map_ne_zero_iff _ (dominantFunctionFieldMap p).injective).mpr hz) ?_
  intro Q
  rw [hα]
  exact h _ ((hor _).mp ⟨Q,rfl⟩)


set_option maxHeartbeats 900000 in
private theorem rationalize (hr : RationalDiv D) {r : ℕ}
    (c : Fin r → ℝ) (s : Fin r → X.F) (hs : ∀ i, s i ≠ 0)
    (h : ∀ Q, Horizontal f Q → 0 ≤ D Q + ∑ i, c i * ord Q (s i)) :
    ∃ (m : ℕ) (t : X.F), 0 < m ∧ t ≠ 0 ∧
      ∀ Q, Horizontal f Q → 0 ≤ (ord Q t : ℝ) + m*D Q := by
  let v (Q : Prime X) := D Q + ∑ i, c i * ord Q (s i)
  have hfin : {Q | 0 < v Q}.Finite := by
    apply ((Finset.finite_toSet D.support).union
      (Set.finite_iUnion (fun i => finiteOrderSupport (s i)))).subset
    intro Q hQ
    by_contra hn
    have hd : D Q = 0 := Finsupp.notMem_support_iff.mp fun h => hn (Or.inl h)
    have hz : ∀ i, ord Q (s i) = 0 := fun i => not_ne_iff.mp fun e =>
      hn (Or.inr (Set.mem_iUnion.mpr ⟨i,e⟩))
    exact lt_irrefl _ (show (0:ℝ) < 0 by simpa [v,hd,hz] using (show 0 < v Q from hQ))
  let S := (hfin.image v).toFinset
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional (Fin.cons 1 c) (insert 1 S) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact one_pos
    obtain ⟨Q,hQ,rfl⟩ := (hfin.image v).mem_toFinset.mp h
    exact hQ)
  have hn₀ : φ 1 = n 0 := hn 0
  have hpos : 0 < n 0 := by
    have hp := hφ _ (Finset.mem_insert_self ..)
    rw [hn₀] at hp
    exact_mod_cast hp
  let t := ∏ i, (s i) ^ n i.succ
  have ht (i) : (s i) ^ n i.succ ≠ 0 := zpow_ne_zero _ (hs i)
  refine ⟨(n 0).toNat,t,by omega,Finset.prod_ne_zero_iff.mpr fun i _ => ht i,fun Q hQ => ?_⟩
  have hv : 0 ≤ φ (v Q) := by
    rcases (show 0 ≤ v Q from h Q hQ).eq_or_lt with e|e
    · rw [← e,map_zero]
    exact (hφ _ (Finset.mem_insert_of_mem ((hfin.image v).mem_toFinset.mpr ⟨Q,e,rfl⟩))).le
  have he : φ (∑ i, c i * (ord Q (s i) : ℝ)) = (ord Q t : ℚ) := by
    unfold t ord
    rw [map_sum,Scheme.ord_prod _ _ _ (fun i _ => ht i),Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : φ (c i) = n i.succ := hn i.succ
    rw [mul_comm,← zsmul_eq_mul,map_zsmul,he,Scheme.ord_zpow,zsmul_eq_mul,
      Int.cast_mul,mul_comm]
  obtain ⟨q,hq⟩ := hr Q
  have hq' : φ (q : ℝ) = q * n 0 := by
    simpa only [Rat.smul_def,mul_one,smul_eq_mul,hn₀,Rat.cast_id] using map_smul φ q (1 : ℝ)
  unfold v at hv
  rw [map_add,he,hq,hq',add_comm,mul_comm] at hv
  rw [hq,show ((n 0).toNat : ℝ) = n 0 by exact_mod_cast Int.toNat_of_nonneg hpos.le]
  exact_mod_cast hv

private theorem ampleSection (_hf : Contraction f) (hP : Horizontal f P)
    (ha : AmpleCartier f A) :
    ∃ (m : ℕ) (s : X.F), 0 < m ∧ s ≠ 0 ∧
      ∀ Q, Horizontal f Q → 0 ≤ (ord Q s : ℝ) + m*A Q := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f P.val ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m,s,_,hm,hs,hw,_,hg⟩ := ha.2 ⟨V,hV⟩ P.val hx
  have ht := ((hg _).mp hw).2.1
  exact ⟨m,s,hm,ht,fun Q hQ => (unroundedSectionTest _ _ _ _ ht).mp hs Q
    (show f Q.val ∈ V by rwa [show f Q.val = f P.val from hQ.trans hP.symm])⟩

set_option maxHeartbeats 900000 in
private theorem ratioSection (hf : Contraction f) {T : Divisor X}
    (hP : Horizontal f P) (hr : RationalDiv D) (h : QRel f (-T) D)
    (ha : Cartier A) (N : ℕ) (hN : 0 < N) (hb : Big f (T + (N : ℝ)⁻¹ • A)) :
    ∃ (m : ℕ) (t : X.F), 0 < m ∧ t ≠ 0 ∧
      ∀ Q, Horizontal f Q → 0 ≤ (ord Q t : ℝ) + m*(A Q - N*D Q) := by
  obtain ⟨b,hb',_,ι,V,z,hcov,hz,_⟩ := h
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show genericPoint U.S ∈ iSup V by rw [hcov]; trivial)
  obtain ⟨G,⟨r,w,M,hM,rfl⟩,hg⟩ := hb
  choose a s hpos ht hs using fun i => ampleSection hf hP (hM i).2
  let u : Fin (r+2) → X.F := Fin.cons (z j) s
  let c : Fin (r+2) → ℝ := Fin.cons (-(N:ℝ) / b) (fun i => N*w i/a i)
  have hrat : RationalDiv (A - N • D) := by
    intro Q
    obtain ⟨q,hq⟩ := hr Q
    obtain ⟨t,ht⟩ := rationalOfQCartier (show QCartier A by
      exact ⟨1,one_pos,by rwa [one_smul]⟩) Q
    exact ⟨t-N*q,by simp [nsmul_eq_mul,hq,ht]⟩
  have hu (i) : u i ≠ 0 := by
    cases i using Fin.cases
    · exact (hz j).1
    · exact ht _
  suffices hh : ∀ Q, Horizontal f Q →
      0 ≤ (A - N • D) Q + ∑ i, c i * ord Q (u i) by
    simpa only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] using rationalize hrat c u hu hh
  intro Q hQ
  have hq := (hz j).2 Q (show f Q.val ∈ V j by rw [show f Q.val = _ from hQ]; exact hj)
  rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply,Finsupp.neg_apply] at hq
  have he (i) : 0 ≤ (N*w i/a i)*(ord Q (s i) : ℝ) + N*(w i*M i Q) := by
    have hi := hpos i
    have ha := mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg N) (hM i).1.le) (Nat.cast_nonneg (a i))) (hs i Q hQ)
    rwa [mul_add,← mul_assoc,div_mul_cancel₀ _ (by positivity : (a i : ℝ) ≠ 0),mul_assoc] at ha
  have he' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he'
  have hq' := mul_le_mul_of_nonneg_left (hg Q) (Nat.cast_nonneg N)
  simp only [Finsupp.add_apply,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul] at hq'
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),one_mul] at hq'
  rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Fin.sum_univ_succ]
  simp only [u,c,Fin.cons_succ,Fin.cons_zero]
  rw [← hq,← mul_assoc,div_mul_cancel₀ _ (by positivity : (b : ℝ) ≠ 0)]
  linarith

theorem antiHorizontal {T : Divisor X} (hx : IsNormal X.S) (hf : Contraction f)
    (hr : RationalDiv D) (he : 0 ≤ D) (h : QRel f (-T) D)
    (hP : Horizontal f P) (hpos : 0 < D P) : ¬ PseudoEffective f T := by
  intro ht
  obtain ⟨A,ha,_⟩ := effectiveAmple hx hf.1
  obtain ⟨c,hc⟩ := horizontalOrder hx hf P hP A
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (c / D P))
  have hn : 0 < N := by exact_mod_cast (max_lt_iff.mp hN).1
  have hlt := (div_lt_iff₀ hpos).mp (max_lt_iff.mp hN).2
  obtain ⟨m,t,hm,ht',hsec⟩ := ratioSection hf hP hr h ha.1 N hn
    (ht.2 A (ampleOfCartier ha) _ (by positivity))
  have hu := hc m t ht' (fun Q hQ => (hsec Q hQ).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg N) (he Q)))
      (Nat.cast_nonneg m)) _))
  have hl := hsec P hP
  rw [mul_sub] at hl
  linarith [mul_lt_mul_of_pos_left hlt (show 0 < (m:ℝ) by positivity)]

end BCHM.Bounded.Marked
end
