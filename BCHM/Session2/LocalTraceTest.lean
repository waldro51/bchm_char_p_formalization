module

public import BCHM.Session2.TraceSplit
import BCHM.Session2.TraceOperator
import BCHM.Session2.LatticeIdeal
import BCHM.Session2.TraceMargin
import BCHM.Session2.Prescribe
import BCHM.Session3.GStepsSupport
import BCHM.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Extending local equations to trace tests without losing the given
generator at a specified point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.LocalTest
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
    {D G H : Divisor X} {n : ℕ} {x : X.S} {s : X.F}

theorem cover [IsAffine U.S] (hx : IsNormal X.S) (h : Ample π H)
    (B : Closeds X.S) (hB : x ∉ B) :
    ∃ D : Divisor X, Cartier D ∧ 0 ≤ D ∧ x ∉ support D ∧ (B : Set X.S) ⊆ support D := by
  let I := Scheme.IdealSheafData.vanishingIdeal B
  have hI : x ∉ (I.support : Set X.S) := by
    unfold I; rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hB
  obtain ⟨r,c,L,hL,_⟩ := h
  obtain ⟨m,f,_,⟨hf,V,hV,he⟩,hsec,haway⟩ := awaySection hx (hL 0).2 x hI
  obtain ⟨F,hF,_⟩ := principalExists f hf
  let A := F + m • L 0
  have hd : Cartier A := cartierAdd
    (show Cartier F from fun _ => ⟨⊤,f,trivial,hf,fun P _ => hF.2 P⟩)
    (cartierNat (hL 0).2.1 _)
  have heq (P : Prime X) : A P = (ord P f : ℝ) + m * L 0 P := by
    simp only [A,Finsupp.add_apply,hF.2,Finsupp.smul_apply,nsmul_eq_mul]
  refine ⟨A,hd,fun P => (hsec P).trans_eq (heq P).symm,?_,fun y hy => ?_⟩
  · intro hm
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hm
    exact Finsupp.mem_support_iff.mp hP ((heq P).trans
      (he P ((specializes_iff_mem_closure.mpr hxP).mem_open V.isOpen hV)))
  · by_contra hn
    let W : X.S.Opens := ⟨(support A)ᶜ,(Graphs.support_closed A).isOpen_compl⟩
    have hy' : y ∈ (I.support : Set X.S) := by
      unfold I; rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact hy
    refine haway y ⟨hf,W,hn,fun P hp => ?_⟩ hy'
    rw [← heq]
    exact Classical.byContradiction fun hu => hp (Graphs.support_of_coeff hu)

/-- Bound a divisor which is nonpositive near x by a Cartier divisor
supported away from x. -/
theorem extend [IsAffine U.S] (hx : IsNormal X.S) (h : Ample π H) (D : Divisor X)
    (hd : ∀ P : Prime X, P.val ⤳ x → D P ≤ 0) :
    ∃ A : Divisor X, Cartier A ∧ 0 ≤ A ∧ x ∉ support A ∧ D ≤ A := by
  let J := D.support.filter (fun P => 0 < D P)
  let B : Closeds X.S := ⟨⋃ P ∈ J, P.locus,
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩
  have hb : x ∉ B := by
    intro hm
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hm
    exact (Finset.mem_filter.mp hP).2.not_ge (hd P (specializes_iff_mem_closure.mpr hxP))
  obtain ⟨F,hF,hf,hfx,hb'⟩ := cover hx h B hb
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ P ∈ J, D P / F P)
  refine ⟨m • F,cartierNat hF _,nsmul_nonneg hf _,?_,fun P => ?_⟩
  · intro hp
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hp
    apply hfx
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr fun hz =>
      Finsupp.mem_support_iff.mp hP (by simp [hz]),hxP⟩
  · rcases le_or_gt (D P) 0 with hp | hp
    · exact hp.trans ((show 0 ≤ m • F from nsmul_nonneg hf _) P)
    have hj : P ∈ J := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hp.ne',hp⟩
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp (hb' (show P.val ∈ B from
      Set.mem_iUnion₂.mpr ⟨P,hj,subset_closure rfl⟩))
    obtain rfl := samePrime (P := Q) (E := P) (specializes_iff_mem_closure.mpr hPQ)
    have hpos : 0 < F Q := lt_of_le_of_ne (hf Q) (Finsupp.mem_support_iff.mp hQ).symm
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact ((div_lt_iff₀ hpos).mp ((Finset.single_le_sum (f := fun R => D R / F R)
      (fun R hR => div_nonneg (Finset.mem_filter.mp hR).2.le (hf R)) hj).trans_lt hm)).le

theorem centers [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (h : Ample π H) (J : Finset (Prime Y)) :
    ∃ (B : Divisor X) (B' : Divisor Y), Cartier B ∧ 0 ≤ B ∧ PullsTo a B B' ∧
      0 ≤ B' ∧ ∀ P ∈ J, 0 < B' P := by
  let Z : Closeds X.S := ⟨⋃ P ∈ J, closure {a.f P.val},
    isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩
  have hz : genericPoint X.S ∉ Z := by
    intro hm
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp hm
    have he := ((specializes_iff_mem_closure.mpr hp).antisymm (genericPoint_specializes _)).eq
    have hpos := centrePositive a P
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hpos
    exact not_le_of_gt zero_lt_one hpos
  obtain ⟨B,hB,hb,_,hZ⟩ := cover hx h Z hz
  obtain ⟨B',hB',_⟩ := hB.pull hx a
  have hb' : 0 ≤ B' := fun P => (hB' P).nonneg hx hb
  refine ⟨B,B',hB,hb,hB',hb',fun P hp => ?_⟩
  have hs : P.val ∈ support B' := by
    rw [Graphs.pull_support_eq hx hy (show QCartier B from ⟨1,one_pos,by simpa using hB⟩) hb hB']
    exact hZ (Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure rfl⟩)
  obtain ⟨Q,hQ,hQP⟩ := Set.mem_iUnion₂.mp hs
  obtain rfl := samePrime (P := Q) (E := P) (specializes_iff_mem_closure.mpr hQP)
  exact lt_of_le_of_ne (hb' _) (Finsupp.mem_support_iff.mp hQ).symm

theorem product {I : X.S.IdealSheafData} (hx : x ∉ I.support) (hs : Local D x s) :
    ProductAt I D x s := by
  rw [Scheme.IdealSheafData.mem_support_iff] at hx
  push Not at hx
  obtain ⟨U, hu⟩ := hx
  rw [Scheme.mem_zeroLocus_iff] at hu
  push Not at hu
  obtain ⟨f,hf,hf'⟩ := hu
  obtain ⟨hE,hunit⟩ := (X.S.mem_basicOpen'' f x).mp hf'
  let b := algebraMap (X.S.presheaf.stalk x) X.S.functionField
    (X.S.presheaf.germ U.val x hE f)
  have hb : InIdeal I x b := ⟨U,hE,f,hf,rfl⟩
  have hi : Reg x b⁻¹ := ⟨↑hunit.unit⁻¹,by simp [b]⟩
  have h1 := hb.mul hi
  rw [inv_mul_cancel₀ (Scheme.algebraMap_functionField_ne_zero hunit.ne_zero)] at h1
  exact ⟨1,fun _ => 1,fun _ => s,fun _ => ⟨h1,hs⟩,by simp⟩

theorem capture [IsAffine U.S] (hx : IsNormal X.S) (h : Ample π H) (hs : Local D x s) :
    ∃ C : Divisor X, Cartier C ∧ Local C x s ∧ C ≤ D := by
  by_cases h0 : s = 0
  · obtain ⟨F,hF,_,_,hle⟩ := extend hx h (-D) (x := genericPoint X.S) (fun P hp => by
      have he := (hp.antisymm (genericPoint_specializes _)).eq
      have he' := P.property
      rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at he'
      exact (zero_ne_one he').elim)
    exact ⟨-F,by simpa using cartierInt hF (-1),.inl h0,neg_le.mp hle⟩
  obtain ⟨F,hF,_⟩ := principalExists s h0
  have hc : Cartier F := fun _ => ⟨⊤,_,trivial,h0,fun P _ => hF.2 P⟩
  obtain ⟨A,hA,_,ha,hle⟩ := extend hx h (-F-D) (x := x) (fun P hp => by
    rw [Finsupp.sub_apply,Finsupp.neg_apply,hF.2]
    linarith only [hs.resolve_left h0 P hp])
  refine ⟨-(F+A),by simpa only [neg_smul,one_smul] using cartierInt (cartierAdd hc hA) (-1),.inr fun P hp => ?_,?_⟩
  · have hz : A P = 0 := by
      by_contra hne
      exact ha (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,
        specializes_iff_mem_closure.mp hp⟩)
    simp [hz,hF.2]
  · rw [neg_add,← sub_eq_add_neg,sub_le_iff_le_add,add_comm]
    exact sub_le_iff_le_add.mp hle

theorem splitCodimOne [PerfectField k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (K : Frame X n) (B : Divisor X) (hb : ∀ P, B P < 1)
    (h : Order.coheight x ≤ 1) : Splits p K B x := by
  intro b _ _
  have : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ P : Prime X, P.val ⤳ x
  · obtain ⟨P,hP⟩ := hex
    have heq : P.val = x := by
      by_contra hn
      have hlt : x < P.val := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hP,
        fun h => hn (hP.antisymm (Scheme.le_iff_specializes.mp h)).eq⟩
      have h' := (Order.coheight_add_one_le hlt).trans h
      rw [P.property] at h'
      norm_num at h'
    subst x
    obtain ⟨N,hN⟩ := exists_nat_gt (((ord P b : ℝ) + 2) / (1 - B P))
    let e := N+1
    let q := p^e
    have hq : e < q := Nat.lt_pow_self hp.one_lt
    have he : (N : ℝ) < (q : ℝ)-1 := by
      have he' : (N : ℝ)+1 < q := by exact_mod_cast hq
      linarith
    have hd : (0 : ℝ) < (q : ℝ)-1 := lt_of_le_of_lt (Nat.cast_nonneg _) he
    let Ξ := (1 - ((q : ℝ)-1)⁻¹) • P.divisor
    have hΞ : Ξ P = 1 - ((q : ℝ)-1)⁻¹ := by simp [Ξ,Prime.divisor]
    obtain ⟨w,hw,ht⟩ := primeSplitting hx K P Ξ (by rw [hΞ]; exact sub_lt_self _ (by positivity))
      q (pow_pos hp.pos e)
    have hw0 : w ≠ 0 := by
      intro hz
      have h0 := (Frobenius.trace_iff K p e _ _).mp ht
      rw [hz,map_zero] at h0
      exact zero_ne_one h0
    refine ⟨e,w,Nat.succ_pos _,hw0,ht,fun Q hQ => ?_⟩
    obtain rfl := samePrime (P := Q) (E := P) hQ
    have hw' := hw.resolve_left hw0 Q (specializes_refl _)
    rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,hΞ] at hw'
    have hb' := (div_lt_iff₀ (sub_pos.mpr (hb Q))).mp (hN.trans he)
    have he' : ((q : ℝ)-1) * ((q : ℝ)-1)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    have hu := Int.ceil_lt_add_one (((q : ℝ)-1) * B Q)
    change ((q : ℝ)-1) * K.K Q + (⌈((q : ℝ)-1) * B Q⌉ : ℝ) + ord Q b ≤ (ord Q w : ℝ)
    linarith only [hw',hb',he',hu]
  · obtain ⟨z,a,ha⟩ := Frobenius.chooseCoordinates K
    have ht := monomialTrace K (p^1) (pow_pos hp.pos _) z a ha
    refine ⟨1,_,one_pos,?_,ht,fun P hP => (hex ⟨P,hP⟩).elim⟩
    intro hz
    have h0 := (Frobenius.trace_iff K p 1 _ _).mp ht
    rw [hz,map_zero] at h0
    exact zero_ne_one h0

theorem traceTest [IsAffine U.S] {p : ℕ} (hp : p.Prime)
    (hx : IsNormal X.S) (h : Ample π H) (K : Frame X n) (Λ : Divisor X)
    (hΛ : 0 ≤ Λ) (hs : Splits p K Λ x) (B : Divisor X) (hc : Cartier B) (hb : 0 ≤ B) :
    ∃ e : ℕ, ∃ Ξ : Divisor X, 0 < e ∧ RationalDiv Ξ ∧ 0 ≤ Ξ ∧
      Cartier ((p^e-1) • (K.K+Ξ)) ∧ B ≤ (p^e-1) • (Ξ-Λ) ∧
      ∃ w, Local ((1-((p^e : ℕ) : ℝ)) • (K.K + Ξ)) x w ∧ Trace K (p^e) w 1 := by
  obtain ⟨V,b,hV,hb0,hb'⟩ := hc x
  have hr : Reg x b := regOfLocal hx (.inr fun P hp => by
    rw [← hb' P (hp.mem_open V.isOpen hV),Finsupp.zero_apply,add_zero]; exact hb P)
  obtain ⟨e,w,he,hw,ht,ho⟩ := hs b hb0 hr
  obtain ⟨W,hW,_⟩ := principalExists w hw
  let d := p^e-1
  have hd : 0 < d := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt he.ne')
  have hd' : (0 : ℝ) < d := by positivity
  have heq : (d : ℝ) = ((p^e : ℕ) : ℝ)-1 := by
    unfold d; rw [Nat.cast_sub (pow_pos hp.pos _),Nat.cast_one]
  obtain ⟨A,hA,_,ha,hle⟩ := extend hx h (d • (K.K+Λ) + B - W) (x := x) (fun P hP => by
    rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
      heq,Finsupp.add_apply,hW.2,hb' P (hP.mem_open V.isOpen hV)]
    linarith only [ho P hP,Int.le_ceil ((((p^e : ℕ) : ℝ)-1) * Λ P)])
  let Ξ := (d : ℝ)⁻¹ • (W+A) - K.K
  have heΞ : d • (K.K + Ξ) = W+A := by
    unfold Ξ
    rw [add_comm K.K,sub_add_cancel,← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul,mul_inv_cancel₀ hd'.ne',one_smul]
  have hcW : Cartier W := fun _ => ⟨⊤,_,trivial,hW.1,fun P _ => hW.2 P⟩
  have hpos : B ≤ d • (Ξ-Λ) := by
    have hle' := sub_le_iff_le_add.mp hle
    rw [add_comm A W,← heΞ,smul_add,smul_add,add_assoc] at hle'
    rw [smul_sub,le_sub_iff_add_le,add_comm]
    exact (add_le_add_iff_left _).mp hle'
  refine ⟨e,Ξ,he,fun P => ?_,fun P => ?_,?_,hpos,w,.inr fun P hP => ?_,ht⟩
  · obtain ⟨m,hm⟩ := integralOfCartier (cartierAdd hcW hA) P
    obtain ⟨l,hl⟩ := frameIntegral K P
    exact ⟨(d : ℚ)⁻¹*m-l,by simp only [Ξ,Finsupp.sub_apply,Finsupp.smul_apply,hm,hl,smul_eq_mul,Rat.cast_sub,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_intCast]⟩
  · have hp' := (hb.trans hpos) P
    rw [Finsupp.zero_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sub_apply] at hp'
    exact (hΛ P).trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hp' hd'))
  · rw [show p^e-1 = d from rfl,heΞ]
    exact cartierAdd hcW hA
  · have hz : A P = 0 := by
      by_contra hn
      exact ha (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,specializes_iff_mem_closure.mp hP⟩)
    rw [← neg_sub,← heq,neg_smul,Nat.cast_smul_eq_nsmul,heΞ,Finsupp.neg_apply,
      Finsupp.add_apply,hz,add_zero,hW.2,add_neg_cancel]

end BCHM.Comparison.LocalTest
end
