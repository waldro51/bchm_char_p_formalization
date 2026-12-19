module

public import BCHM.Session1.CriticalAdjunction
public import BCHM.Session3.GStepsLeadingPrefix
import all BCHM.Session3.GStepsFractions
import all BCHM.Session3.GStepsNormalized
import all BCHM.Session3.GStepsFrame
import all BCHM.Session3.GStepsPrepared
import all BCHM.Session3.GStepsLeadingTests
import all BCHM.Session3.GStepsLeadingRows
import BCHM.Session3.GStepsResidualSystem
import BCHM.Session5.Vertices
import BCHM.Session4.ExRationalLC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.Session3.GStepsCompare
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import BCHM.Session2.Shifts
import BCHM.Session4.StageEquivalence
import BCHM.Session5.Principal
import Mathlib.Tactic.Abel
import BCHM.Session3.GStepsComparedBackground
import BCHM.Session1.Linear
import BCHM.Session3.GStepsLeadingColumn
import Mathlib.Algebra.BigOperators.Fin

/-! The normalized floor and its marked rows in ambient dimension at most p.
The comparison and threshold statements on the floor keep characteristic p. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Inversion Session4 Session5
variable {k : Type u} [Field k] {X : Variety k} {P : Prime X}
    {N : PrimeNormalization P} {K D : Divisor X} {L Θ H : Divisor N.T}
    {p n : ℕ}
variable [IsAlgClosed k] [CharP k p]

private theorem common_index_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (Q : Prime N.T) {m : ℕ} (hm : 0 < m) (hΘ : Θ Q = 1-1/(m:ℝ))
    (he : 0 ≤ D) (hi : IntegralDiv D) (hz : D P = 0)
    (hpr : ProperRestriction N.ν D H) :
    ∃ z : ℤ, m * H Q = (z:ℝ) := by
  obtain ⟨j,l,hj,hΘ',hc,_⟩ :=
    Bounded.Meeting.markedDifferentCritical hp K D h hf he hz N L Θ (Θ+H) h0 (add_different h0 hz hpr) Q
  have heq : m = j := by
    rw [hΘ,sub_right_inj,one_div,one_div,inv_inj] at hΘ'
    exact_mod_cast hΘ'
  subst j
  choose z hz' using hi
  refine ⟨∑ R ∈ D.support, (l R : ℤ) * z R,?_⟩
  rw [Finsupp.add_apply,add_right_inj] at hc
  rw [hc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  simp [hz']

theorem fractions_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (hL : IsCanonical L) {R : Fin n → Divisor X} {S : Fin n → Divisor N.T}
    (hr : ∀ i, 0 ≤ R i ∧ IntegralDiv (R i) ∧ R i P = 0 ∧ ProperRestriction N.ν (R i) (S i)) :
    Fractions Θ (L+Θ) S := by
  intro b z Q
  obtain ⟨m,hm,hΘ,-⟩ := Bounded.Meeting.branchIndexCritical hp K h hf N L Θ h0 Q
  obtain ⟨_,_,_,_,hcoeff⟩ := hL
  obtain ⟨t,ht,-⟩ := hcoeff Q
  choose a ha using fun i => common_index_through_char hp hd h hf h0 Q hm hΘ (hr i).1
    (hr i).2.1 (hr i).2.2.1 (hr i).2.2.2
  rw [hΘ]
  refine index_fract m hm _ ⟨b * ((m:ℤ) * (t+1)-1) + ∑ i, z i * a i,?_⟩
  simp only [Finsupp.add_apply,Finset.sum_apply',Finsupp.smul_apply,zsmul_eq_mul,ht,hΘ,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_sum]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · have hne : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    ring
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,ha]

theorem bare_rational_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (hk : KltPair L Θ) : RationalPair L Θ := by
  have hrat : RationalDiv Θ := by
    intro Q
    obtain ⟨m,hm,hΘ,-⟩ := Bounded.Meeting.branchIndexCritical hp K h hf N L Θ h0 Q
    exact ⟨1-1/(m:ℚ),by simpa using hΘ⟩
  exact ⟨hk,hrat,rationalCartierOfReal hk.1.2.2 (ratAdd (ratOfCanonical hk.1.2.1) hrat)⟩

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Inversion
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {N : PrimeNormalization Y.S} {D : Fin B.count → Divisor Y.Y}
    {r p : ℕ} {t : ℚ} {I : Finset T.F}
attribute [local instance] Variety.scalars
variable [IsAlgClosed k] [CharP k p]

set_option maxHeartbeats 1200000 in
theorem normalized_test_through_char (hp : p.Prime) (hd : ThroughChar p Y.Y)
    (snc : ∀ (F : Divisor Y.Y) (R : Prime Y.Y),
      ∃ V : Y.Y.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x)
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ)) :
    ∃ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T)
      (M : Fin (B.count+1) → Mark N.T),
      topologicalKrullDim Y.Y.S = topologicalKrullDim N.T.S + 1 ∧
      RationalPair L Θ ∧ Fractions Θ (L+Θ) (fun i => (M i).G) ∧
      TestSystems L Θ M (Fin.cons 0 (fun i => (weights B i:ℝ))) true ∧
      TestSystems L Θ M (Fin.cons (t:ℝ) (fun i => (weights B i:ℝ))) false ∧
      ∀ c : ℝ, 0 < c → TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false →
        AdmitsAverages L Θ M → FloorTest Y B I c := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  obtain ⟨N,_,_,hdim⟩ := normalizeFloor Y.S
  have hbare : Plt Y.K Y.S.divisor := by simpa using Y.data.2.1
  have hb : Plt Y.K (Y.S.divisor+0) := by rwa [add_zero]
  obtain ⟨L,Θ,h0,_⟩ := Bounded.Meeting.adjunctionCritical hp Y.K 0 hb.1 rfl N
  have hk := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ (plt_dlt hb (snc _)) rfl Y.data.1 N L Θ h0).2.1 hb
  have hrat := bare_rational_through_char hp hd hbare Y.data.1 h0 hk
  obtain ⟨A,E,hE,hA,hlift⟩ := residual_mark N hr hg
  obtain ⟨F,R,hF,hR,hres⟩ := background N hD
  let M : Fin (B.count+1) → Mark N.T := Fin.cons A F
  have hconst (i : Fin B.count) : (M i.succ).V = Submodule.span k {1} := by
    simpa only [M,Fin.cons_succ] using hF i
  have hB : ProperRestriction N.ν (∑ i, (B.e i:ℝ) • D i)
      (∑ i : Fin B.count, (weights B i:ℝ) • (M i.succ).G) := by
    simpa only [M,Fin.cons_succ] using hres
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ i, G i
  have hw : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor + W) := by unfold W; rwa [← add_assoc]
  have ha := add_different h0 hw
    (add_proper hB (proper_sum (fun i => (hE i).1) Finset.univ) ((t:ℝ)/r))
  have hfull := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ (plt_dlt hp' (snc _)) hw Y.data.1 N _ _ ha).2.1 hp'
  have hw' (i) : 0 ≤ (weights B i : ℝ) := by exact_mod_cast (weight_pos B i).le
  have htest := test_of_samples (M := M) hrat hr hw' ht.le E
    (fun i => by simpa only [M,Fin.cons_zero] using (hE i).2) (fun i => by
      rw [hconst]; exact Submodule.subset_span (Set.mem_singleton _)) hfull
  refine ⟨N,L,Θ,M,hdim,hrat,?_,htest.decrease hrat.1.1.1 ?_,
    test_lower hrat htest le_rfl,fun c hc hs =>
      from_normalization h0 hD hB hconst ?_ hrat hc hs⟩
  · refine fractions_through_char hp hd hbare Y.data.1 h0 hk.1.2.1
      (R := Fin.cons (G ⟨0,hr⟩) R) ?_
    intro i
    cases i using Fin.cases
    · have h0' := (hg ⟨0,hr⟩).2.2
      simpa only [Fin.cons_zero,M,hA] using
        And.intro h0'.1 (And.intro (residual_integral h0').2
          (And.intro (residual_integral h0').1 (hE ⟨0,hr⟩).1))
    · rename_i i
      simpa only [M,Fin.cons_succ] using hR i
  · intro i
    cases i using Fin.cases <;> simp [ht.le]
  · simpa only [M,Fin.cons_zero] using hlift

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison
variable {k : Type u} [Field k] {X T : Variety k} {S : Prime X}
    {Y : Chart T} {p n : ℕ}

theorem chart_frame_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p Y.Y)
    (snc : ∀ R : Prime Y.Y, ∃ V : Y.Y.S.Opens, R.val ∈ V ∧
      ∀ x ∈ V, SNCAt (Y.S.divisor+0) x) : Nonempty (ChartFrame Y) := by
  have hx := Y.data.2.1.1.2.1.1
  obtain ⟨N,_⟩ := normalizeFloor Y.S
  obtain ⟨U,_⟩ := normalizeFloor Y.D
  obtain ⟨g,hg⟩ := normalized_square (a := Y.a) Y.data.2.2.2.2.2.2.1.2.1 Y.image N U
  obtain ⟨L,Δ,hdif,_⟩ := Bounded.Meeting.adjunctionCritical hp Y.K 0 Y.data.2.1.1 rfl N
  have hk := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ (plt_dlt Y.data.2.1 snc) rfl Y.data.1 N L Δ hdif).2.1
    Y.data.2.1
  have hcopy := hdif
  obtain ⟨_,J,hJ,hres,hpr⟩ := hdif
  have hz := adjoint_zero hx N hres (show (0 : Divisor Y.Y) Y.S = 0 from rfl)
  obtain ⟨n,t,u,v,a,b,ho,hu,hv,ha,⟨hX,hw,hK⟩,⟨hS,hs,hL⟩⟩ := hres
  let K : Frame Y.Y (n+1) := ⟨hX,(u/t) • wedge Y.Y (Fin.cons t a),hw,J,hK⟩
  let R : Frame N.T n := ⟨hS,v • wedge N.T b,hs,L,hL⟩
  have ht : t ≠ 0 := fun h => hw (by simp [h])
  obtain ⟨F,hF,-⟩ := principalExists _ ht
  let P := Y.S.divisor-F
  have hP : Principal (Y.S.divisor-P) t := by simpa [P] using hF
  have hi : IntegralDiv P := by
    intro Q
    obtain ⟨z,hz⟩ := primeIntegral Y.S Q
    exact ⟨z-ord Q t,by rw [show P = _ - F from rfl,Finsupp.sub_apply,hz,hF.2,Int.cast_sub]⟩
  have hi' : IntegralDiv (J+Y.S.divisor+0) := by
    intro Q
    obtain ⟨z,hz,-⟩ := hK Q
    obtain ⟨w,hw⟩ := primeIntegral Y.S Q
    exact ⟨z+w,by rw [add_zero,Finsupp.add_apply,hz,hw,Int.cast_add]⟩
  obtain ⟨A,hA,_⟩ := restrictionExists hx (normalization N) (Y.data.1 _ hi') hz
  have e : L+Δ = A := proper_unique hx hpr (proper_of_restriction hA)
  refine ⟨⟨N,U,g,hg,n,order_two Y hX,K,R,Δ,hcopy,⟨⟨?_,t,u,a,v,b,ht,ho,hu,ha,rfl,rfl⟩,
    rfl,le_rfl,e.symm ▸ hA⟩,hk,t,P,hP,?_,hi,?_,relation Y hJ hP⟩⟩
  · change J Y.S = -1
    simp [Prime.divisor] at hz
    linarith
  · simp [P,Prime.divisor,hF.2,ho]
  · refine BPF.ampleOfRealEquivalent hx Y.a.projective (realCartierOfFactorial Y.data.1 _)
      Y.data.2.2.2.2.2.2.2.2.1 ?_
    exact ⟨1,fun _ => 1,fun _ => Y.S.divisor-P,
      fun _ => Session5.principalTwist hP _,by rw [Fin.sum_univ_one,one_smul]; abel⟩

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison Bounded Session1
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup} {I : Finset T.F}
    {t : ℚ}
attribute [local instance] Variety.scalars

set_option maxHeartbeats 1200000 in
theorem prepare_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : ThroughChar p Y.Y)
    (hc : FullComparison p V)
    (snc : ∀ (F : Divisor Y.Y) (R : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, R.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ))
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q) :
    ∃ R : Prepared C V B I,
      TestSystems V.K.K R.Λ R.M (Fin.cons 0 (fun i => (weights B i:ℝ))) true ∧
      TestSystems V.K.K R.Λ R.M (Fin.cons (t:ℝ) (fun i => (weights B i:ℝ))) false := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  obtain ⟨Λ,hΛ,hgraph,hfrac⟩ := compared_bare hc
  obtain ⟨M,F,hM,hm,hF,hrF⟩ := compared_background hc hD
  obtain ⟨H,J,A,hH,hA,hlift⟩ := comparison_mark hc hr hg
  let M' : Fin (B.count+1) → Mark V.T := Fin.cons H M
  have hf : Fractions Λ (V.K.K+Λ) (fun i => (M' i).G) := by
    apply hfrac
    intro i
    cases i using Fin.cases
    · simpa [M'] using hH
    · rename_i i; simpa [M'] using (hm i).1
  let R : Prepared C V B I := ⟨Λ,hΛ,hgraph,M',hf,D,hD,F,hF,
    fun i => by simpa [M'] using hM i,
    by simpa [M'] using hrF,by simpa [M'] using hlift⟩
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ j, G j
  let L := R.F + ((t:ℝ)/r) • ∑ j, J j
  have hw : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor+W) := by unfold W; rwa [← add_assoc]
  have ha : IsDifferent C.N Y.K W C.R.K (C.Δ+L) := add_different C.different hw
    (add_proper R.proper (proper_sum (fun i => (hA i).1) Finset.univ) ((t:ℝ)/r))
  have hfull := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ (plt_dlt hp' (snc _)) hw Y.data.1 C.N _ _ ha).2.1 hp'
  have hw' (i) : 0 ≤ (weights B i : ℝ) := by exact_mod_cast (weight_pos B i).le
  have ht' : 0 ≤ (t:ℝ)/r := div_nonneg ht.le (Nat.cast_nonneg _)
  have he : 0 ≤ Λ+R.total A t := by
    refine add_nonneg hΛ.1.2.1 (add_nonneg (Finset.sum_nonneg fun i _ =>
      smul_nonneg (hw' i) ?_) (smul_nonneg ht' (Finset.sum_nonneg fun i _ => (hA i).2.2.1)))
    simpa only [R,M',Fin.cons_succ] using (hm i).2
  have hs : SubPair V.K.K (Λ+R.total A t) := by
    refine ⟨V.normal,hΛ.1.1.2.1,?_⟩
    rw [← add_assoc]
    exact realAdd hΛ.1.1.2.2 (realAdd
      (realSum _ _ fun i => realSmul (qCartierReal (R.M _).rational) _)
      (realSmul (realSum _ _ fun i => qCartierReal (hA i).2.2.2.1) _))
  have hrel := hgraph.add_smul (R.row hr (fun i => (hA i).2.1) t) 1
  rw [one_smul,one_smul,one_mul,add_assoc,add_assoc] at hrel
  have hk := hrel.to_target (by linarith) hfull hs he
  have htest := test_of_samples (M := R.M) hΛ hr hw' ht.le A
    (fun i => by simpa only [R,M',Fin.cons_zero] using (hA i).2.2.2.2)
    (fun i => by rw [R.fixed]; exact Submodule.subset_span (Set.mem_singleton _)) hk
  refine ⟨R,htest.decrease V.normal ?_,test_lower hΛ htest le_rfl⟩
  intro i
  cases i using Fin.cases <;> simp [ht.le]

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}
attribute [local instance] Variety.scalars
variable {Z : Chart T} {B : Marks Z} {I : Finset T.F} {Λ : Divisor V.T}
    {l : ℕ} {s t : ℚ} {R : Transform V}

set_option maxHeartbeats 900000 in
private theorem transfer_row_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p Y.Y) (hΛ : RationalPair V.K.K Λ)
    (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (M : Fin (B.count+1) → Mark V.T) (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin B.count, (1 : V.T.F) ∈ (M i.succ).V)
    (hmark : ∀ i : Fin B.count, (M i.succ).G = R.G (B.f i))
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ))
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q) :
    TestSystems V.K.K Λ M (Fin.cons (t:ℝ) (fun i => (B.e i:ℝ))) true := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  have hx := Y.data.2.1.1.2.1.1
  choose J _ _ hJ using fun i => restrict_effective hx C.N
    (Y.data.1 _ (residual_integral (hD i)).2) (hD i).1 (residual_integral (hD i)).1
  choose F _ _ hF using fun i => restrict_effective hx C.N
    (Y.data.1 _ (residual_integral (hg i).2.2).2) (hg i).2.2.1 (residual_integral (hg i).2.2).1
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ j, G j
  let H := (∑ i, (B.e i:ℝ) • J i) + ((t:ℝ)/r) • ∑ j, F j
  let E := (∑ i : Fin B.count, (B.e i:ℝ) • (M i.succ).G) +
    ((t:ℝ)/r) • ∑ j, R.G (g j)
  have h0 : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor+W) := by unfold W; rwa [← add_assoc]
  have ha : IsDifferent C.N Y.K W C.R.K (C.Δ+H) := add_different C.different h0
    (add_proper (proper_sum (fun i => proper_smul (hJ i) (B.e i:ℝ)) _)
      (proper_sum hF _) ((t:ℝ)/r))
  have hk := (Bounded.Meeting.dltAdjunctionCritical hp hd _ _ (plt_dlt hp' (snc _)) h0 Y.data.1 C.N _ _ ha).2.1 hp'
  have hfg (i) : g i ∈ Y.C := residual_in_complement (hg i).2.2
  have hng (i) : g i ≠ 0 := (map_ne_zero Y.ι).mp (hg i).2.2.2.1
  have hb (i) := R.compatible (residual_in_complement (hD i)) (hD i) (hJ i)
  have hj (i) : Related V (F i) (R.G (g i)) (-idealOrder I Y.v) := by
    rw [← (hg i).2.1]
    exact R.compatible (hfg i) (hg i).2.2 (hF i)
  have hrel : Related V H E (-(B.val Y.v + (t:ℝ)*idealOrder I Y.v)) := by
    have h' := (Related.sum Finset.univ fun i => (hb i).smul (B.e i:ℝ)).add_smul
      (Related.sum Finset.univ hj) ((t:ℝ)/r)
    have he : ((t:ℝ)/r) * (∑ _ : Fin r, -idealOrder I Y.v) = -((t:ℝ)*idealOrder I Y.v) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne'),mul_neg]
    rw [he] at h'
    simpa only [H,E,hmark,Marks.val,mul_neg,Finset.sum_neg_distrib,neg_add] using h'
  have hw (i) : 0 ≤ (B.e i:ℝ) := Rat.cast_nonneg.mpr (B.effective i)
  have he : 0 ≤ Λ+E := add_nonneg hΛ.1.2.1 (add_nonneg
    (Finset.sum_nonneg fun i _ => smul_nonneg (hw i) (by
      rw [hmark]; exact R.positive _ (residual_in_complement (hD i)) (B.regular i).2))
    (smul_nonneg (div_nonneg ht.le (Nat.cast_nonneg _)) (Finset.sum_nonneg
      fun i _ => R.positive _ (hfg i) (hng i))))
  have hs : SubPair V.K.K (Λ+E) := by
    refine ⟨V.normal,hΛ.1.1.2.1,?_⟩
    rw [← add_assoc]
    exact Session1.realAdd hΛ.1.1.2.2 (Session1.realAdd
      (Session1.realSum _ _ fun i => Session1.realSmul (qCartierReal (M _).rational) _)
      (Session1.realSmul (Session1.realSum _ _ fun i =>
        qCartierReal (R.shift _ (hfg i) (hng i)).1) _))
  have hu := hgraph.add_smul hrel 1
  rw [one_smul,one_smul,one_mul,add_assoc,add_assoc] at hu
  exact test_of_samples (M := M) hΛ hr hw ht.le (fun i => R.G (g i))
    (fun i => hcol _ (hg i).1 (hng i) (hg i).2.1) hone (hu.to_target (by linarith) hk hs he)

theorem raised_row_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p Y.Y) (hl : topologicalKrullDim V.T.S = l)
    (hΛ : RationalPair V.K.K Λ) (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (M : Fin (B.count+1) → Mark V.T) (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin B.count, (1 : V.T.F) ∈ (M i.succ).V)
    (hmark : ∀ i : Fin B.count, (M i.succ).G = R.G (B.f i))
    (hf : Fractions Λ (V.K.K+Λ) (fun i => (M i).G))
    (h : MarkedPair Y B I t) (ht : 0 < t)
    (hle : B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q)
    (hs : 0 < s) (hgap : ∀ x, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) x →
        (t:ℝ) ≤ x → (s:ℝ) ≤ x) :
    TestSystems V.K.K Λ M (Fin.cons (s:ℝ) (fun i => (B.e i:ℝ))) false := by
  have ht' : 0 < (t:ℝ) := Rat.cast_pos.mpr ht
  have hr := transfer_row_through_char hp hd hΛ hgraph snc M hcol hone hmark h ht' hle
  have h0 : TestSystems V.K.K Λ M (Fin.cons 0 (fun i => (B.e i:ℝ))) true := by
    refine hr.decrease V.normal ?_
    intro i
    cases i using Fin.cases <;> simp [ht'.le]
  by_contra hbad
  obtain ⟨x,hx,hmax⟩ := maximum hΛ h0 ht' (test_lower hΛ hr le_rfl)
    ⟨s,Rat.cast_nonneg.mpr hs.le,hbad⟩
  have hle' := hgap x ⟨k,inferInstance,inferInstance,inferInstance,V.T,V.K.K,Λ,M,hl,
    hΛ,hf,h0,hmax⟩ hx
  apply hbad
  refine hmax.1.2.decrease V.normal ?_
  intro i
  cases i using Fin.cases <;> simp [hle']

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion BCHM.Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}
attribute [local instance] Variety.scalars
variable {m r : ℕ} {j : Fin (m+1)} {X : Variety k}
variable {Z : Chart T} {l : ℕ} {Λ : Divisor V.T} {I : Finset T.F}

set_option maxHeartbeats 900000 in
theorem prefix_test_through_char [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hd : ThroughChar p Y.Y) (hl : topologicalKrullDim V.T.S = l)
    (hΛ : RationalPair V.K.K Λ) (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q)
    (snc : ∀ (F : Divisor Y.Y) (P : Prime Y.Y),
      ∃ U : Y.Y.S.Opens, P.val ∈ U ∧ ∀ x ∈ U, SNCAt F x)
    (R : Transform V) (M : Fin (m+1) → Mark V.T)
    (hcol : CompleteColumn R I (M 0))
    (hone : ∀ i : Fin m, (1 : V.T.F) ∈ (M i.succ).V)
    (hfrac : ∀ n (D : Fin n → Divisor V.T), (∀ i, marked V (D i)) →
      Fractions Λ (V.K.K+Λ) D)
    (hm : ∀ i, marked V (M i).G)
    (c a : ℕ → ℚ) (f : ℕ → T.F) (j : Fin (m+1)) (hc : 0 < c j.val)
    (hmark : ∀ i : Fin m, (M i.succ).G = R.G (f i.val))
    (B : Marks Z) (e : Fin B.count ≃ Fin j.val)
    (he : ∀ i, B.f i = f (e i).val ∧ B.e i = a (e i).val)
    (hrow : ∃ t : ℚ, 0 < t ∧ MarkedPair Y B I t ∧
      B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q ∧
      ∀ s, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) s →
        (t:ℝ) ≤ s → (c j.val:ℝ) ≤ s) :
    TestSystems V.K.K Λ M (rowWeights (fun x y => if y = 0 then c x else a (y-1)) j) false := by
  obtain ⟨t,ht,h,hlt,hgap⟩ := hrow
  let M' : Fin (B.count+1) → Mark V.T := Fin.cons (M 0) (fun i => M (slot j e i).succ)
  refine test_prefix V.normal M c a j e B.e (fun i => (he i).2)
    (raised_row_through_char (R := R) hp hd hl hΛ hgraph snc M' ?_ ?_ ?_ ?_ h ht hlt hc hgap)
  · simpa only [M',Fin.cons_zero] using hcol
  · intro i
    simpa only [M',Fin.cons_succ] using hone (slot j e i)
  · intro i
    rw [show M' i.succ = M (slot j e i).succ by simp [M'],hmark,(he i).1]
    rfl
  · apply hfrac
    intro i
    cases i using Fin.cases
    · simpa only [M',Fin.cons_zero] using hm 0
    · rename_i i; simpa only [M',Fin.cons_succ] using hm (slot j e i).succ

end BCHM.Graphs.SystemGap
end
