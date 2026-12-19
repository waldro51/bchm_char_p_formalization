module
public import BCHM.Session2.FloorPlt
import BCHM.Session2.SurfaceSplit
import BCHM.Session2.LocalTraceTest
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.ChartBase
import BCHM.Session3.Frames
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Splitting on the target along a plt floor. Perturb by an effective
Cartier divisor through the height-two point, avoiding the floor.
This proves strictness of the different without global factoriality.
Changing the rational top form changes the trace input by a power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
variable {k : Type u} [Field k] {X W : Variety k} {p n : ℕ} {L : Prime X}
attribute [local instance] Variety.scalars

theorem traceScale {q : ℕ} {K F : Frame X n} {a b : X.F}
    (h : Trace F q b 1) (ha : K.ω = a • F.ω) : Trace K q (a^(q-1)*b) 1 := by
  obtain ⟨x,t,c,j,hj,ht,he,hc⟩ := h
  refine ⟨x,a*t,fun i => a*c i,j,hj,by rw [ha,ht,smul_smul],?_,?_⟩
  · have heq : a*t*(a^(q-1)*b) = a^q*(t*b) := by
      rw [← hj,Nat.add_sub_cancel,pow_succ];ring
    rw [heq,he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,mul_assoc]
  · rw [mul_assoc,hc]

theorem splitChange [PerfectField k] (K F : Frame X n) {D : Divisor X} {x : X.S}
    (hs : Splits p F D x) : Splits p K D x := by
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n K.dim) F.nz K.ω
  have ha0 : a ≠ 0 := fun he => K.nz (by rw [← ha,he,zero_smul])
  have hk (P : Prime X) : K.K P = F.K P + (ord P a:ℝ) := by
    obtain ⟨i,hi,hi'⟩ := K.coeff P
    obtain ⟨j,hj,hj'⟩ := F.coeff P
    have hi'' : IsLeast (frameOrders P (a • F.ω)) (-i) := by rw [ha];exact hi'
    have h : -i = -j-ord P a := hi''.unique (frameLeast_smul P F.ω a ha0 hj')
    rw [hi,hj,← Int.cast_add]
    exact congrArg (Int.cast : ℤ → ℝ) (by omega)
  intro b hb hr
  obtain ⟨e,w,he,hw,htr,ho⟩ := hs b hb hr
  refine ⟨e,_,he,mul_ne_zero (pow_ne_zero _ ha0) hw,traceScale htr ha.symm,fun P hp => ?_⟩
  have hq : 1 ≤ p^e := by
    obtain ⟨_,_,_,j,hj,_⟩ := htr
    omega
  have heq : (ord P (a^(p^e-1)*w):ℝ) =
      ((p^e:ℕ)-1:ℝ)*(ord P a : ℝ)+(ord P w:ℝ) := by
    rw [ord,Scheme.ord_mul (pow_ne_zero _ ha0) hw,Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_sub hq,Nat.cast_one]
    rfl
  rw [heq,hk]
  linarith only [ho P hp]

variable [IsAlgClosed k] [CharP k p] {K B : Divisor X}

theorem strictDifferent (hp : p.Prime) (hd : InRange p X)
    {π : X.S ⟶ W.S} [IsAffine W.S] {H : Divisor X} (ha : Ample π H)
    (h : Plt K (L.divisor+B)) (hb : ∀ P, B P < 1)
    (N : PrimeNormalization L) (J Δ : Divisor N.T) (hj : IsDifferent N K B J Δ)
    (Q : Prime N.T) : Δ Q < 1 := by
  have hx := h.1.2.1.1
  have hs : L.val ⤳ N.ν Q.val := by
    rw [← N.data.2.1]
    exact (genericPoint_specializes Q.val).map N.ν.continuous
  have hne : N.ν Q.val ≠ L.val := by
    intro he
    obtain ⟨_,D',_,⟨d,e,u,v,t,s,_,_,_,_,hX,hY⟩,_⟩ := hj
    have ht := Adjunction.codimensionOfPrime N.comparison
      (⟨hX.1,(u/e) • wedge X (Fin.cons e t),hX.2.1,D',hX.2.2⟩ : Frame X (d+1))
      (⟨hY.1,v • wedge N.T s,hY.2.1,J,hY.2.2⟩ : Frame N.T d) Q
    have hc : Order.coheight (N.ν Q.val) = 2 := ht.1
    rw [he,L.property] at hc
    norm_num at hc
  let S := Closeds.closure ({N.ν Q.val} : Set X.S)
  have hnot : L.val ∉ S := fun hc => hne ((specializes_iff_mem_closure.mpr hc).antisymm hs).eq
  obtain ⟨A,hA,hpos,hout,hin⟩ := LocalTest.cover hx ha S hnot
  have hz : A L = 0 := Classical.byContradiction fun hn => hout (Graphs.support_of_coeff hn)
  obtain ⟨G,hG,_⟩ := restrictionExists hx N.comparison ⟨1,one_pos,by rwa [one_smul]⟩ hz
  have hg := (Adjunction.meetsRestriction N.comparison hx hG hpos Q).2.mpr
    (hin (subset_closure (Set.mem_singleton _)))
  have halt : ∀ (Z : Variety k), IsNormal Z.S → ∀ (a : Modification Z X) (E : Prime Z),
      LogDiscrepancy a K (L.divisor+B) E 0 → a.f E.val ∉ support A := by
    intro Z hn a E hE
    have hc : Order.coheight (a.f E.val) = 1 := Classical.byContradiction fun he =>
      (h.2 Z hn a E he 0 hE).false
    let P : Prime X := ⟨_,hc⟩
    obtain ⟨M,hM,hm,hd⟩ := hE
    obtain ⟨U,hu,_,hpu⟩ := pullbackExists hx hn a _ h.1.2.1.2.2
    have he := hd.unique (hu E) hx
    rw [hpu P E rfl,hm P E rfl,Finsupp.add_apply,Finsupp.add_apply] at he
    have hp : L = P := by
      by_contra hne
      rw [show L.divisor P = 0 by simp [Prime.divisor,hne]] at he
      linarith only [he,hb P]
    change P.val ∉ support A
    rw [← hp];exact hout
  obtain ⟨ε,hε,hlc⟩ := Adjunction.perturbLc hp h.1 (Session1.realCartier hA) hpos halt
  rw [add_assoc] at hlc
  obtain ⟨hb',K',hl,hr,he⟩ := hj
  have ht : IsDifferent N K (B+ε • A) J (Δ+ε • G) := by
    refine ⟨by simp [hb',hz],K',hl,hr,?_⟩
    rw [← add_assoc,← add_assoc]
    exact Adjunction.properLinear he (rationalProper hG) ε
  have hl' := (subLcDifferent hp hd _ _ hlc N _ _ ht).bound Q
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hl'
  exact (lt_add_of_pos_right _ (mul_pos hε hg)).trans_le hl'

theorem splitAt (hp : p.Prime) (hd : InRange p X) {π : X.S ⟶ W.S} [IsAffine W.S]
    {H : Divisor X} (ha : Ample π H) (F : Frame X n)
    (h : Plt F.K (L.divisor+B)) (hb : KltPair F.K B)
    (hc : QCartier (F.K+(L.divisor+B))) (x : X.S)
    (hx : Order.coheight x ≤ 2) (hl : x ∈ L.locus) : Splits p F B x := by
  have hX := hb.1.1
  have hsmall := kltBelowOne _ _ hb
  by_cases h1 : Order.coheight x ≤ 1
  · exact LocalTest.splitCodimOne hp hX F B hsmall h1
  have h2 : Order.coheight x = 2 := by
    have hlt : (1:ℕ∞) < Order.coheight x := not_le.mp h1
    exact le_antisymm hx (Order.add_one_le_of_lt hlt)
  have hz : B L = 0 := by
    have h' := h.1.2.bound L
    simp [Prime.divisor] at h'
    exact le_antisymm h' (hb.2.1 L)
  obtain ⟨N,him⟩ := reducedPrime L
  obtain ⟨K',J,hlin,hr,hJ⟩ := chooseResidueFrame hp hd F.K hX hb.1.2.1 N
  obtain ⟨Δ,hΔ⟩ := restrictAdjoint hp hd _ _ h.1 hz N K' J hlin hr
  have hj : IsDifferent N F.K B J Δ := ⟨hz,_,hlin,hr,hΔ⟩
  have hq : QCartier (K'+L.divisor+B) := by
    obtain ⟨m,hm,hc⟩ := hc
    obtain ⟨t,ht⟩ := hlin
    rw [show K'+L.divisor+B = K'-F.K+(F.K+(L.divisor+B)) by abel]
    exact ⟨m,hm,by rw [smul_add];exact cartierAdd (cartierNat (Adjunction.principalCartier ht) m) hc⟩
  have hk0 := adjointOrder hX B hz N K' J hr
  obtain ⟨G,hG,_⟩ := restrictionExists hX N.comparison hq hk0
  rw [Adjunction.properUnique hX (rationalProper hG) hΔ] at hG
  have ht (P : Prime N.T) : 0 ≤ Δ P ∧ Δ P < 1 :=
    ⟨differentNonnegative hp hd F.K B h.1 N J Δ hj P,
      strictDifferent hp hd ha h hsmall N J Δ hj P⟩
  obtain ⟨y,hy⟩ := (show x ∈ Set.range N.ν by rwa [him])
  have hY : Order.coheight y = 1 := primeUnder N.ν N.comparison.finite
    (by rw [N.data.2.1,L.property]) y (by rwa [hy])
  obtain ⟨r,e,u,v,t,s,he,hu,hv,hf,⟨hX',hw,hK⟩,⟨hY',hs,hL⟩⟩ := hr
  obtain rfl : n = r+1 := by exact_mod_cast F.dim.symm.trans hX'
  let A : Frame X (r+1) := ⟨hX',(u/e) • wedge X (Fin.cons e t),hw,K',hK⟩
  let R : Frame N.T r := ⟨hY',v • wedge N.T s,hs,J,hL⟩
  have hK' : K' L = -1 := by
    simp [Prime.divisor,hz] at hk0
    linarith
  have had : Adjoins N.comparison A R B Δ :=
    ⟨⟨hK',e,u,t,v,s,by intro h0;simp [h0,ord] at he,he,hu,hf,rfl,rfl⟩,hz,hb.2.1,hG⟩
  have : Fact p.Prime := ⟨hp⟩
  exact splitChange F A (Surface.splitWithPrime p hX N.comparison A R B Δ had x h2 hl
    (fun P _ => ht P) ⟨⟨y,hY⟩,hy⟩)

end BCHM.Comparison.FloorInput
end
