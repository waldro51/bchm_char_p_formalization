module

import BCHM.Session3.GStepsSupport
public import BCHM.Session2.ResolutionFanJoint
import BCHM.Divisors
import BCHM.Session3.ParameterForms
import BCHM.Session1.BaseEquations
import BCHM.Session4.ExDltRestoration
import BCHM.Session4.ExRationalLC
import BCHM.Session4.DirSNC
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Extraneous exceptional primes of an effective crepant fan model
do not meet the inverse image of any zero-discrepancy centre.
The determinant estimate is used only where the original pair has
normal crossings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
open Graphs
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ} {a : Modification W X}
attribute [local instance] Variety.scalars

private theorem localEstimates [IsAlgClosed k] (hn : IsNormal X.S)
    (hW : IsNormal W.S) (a : Modification W X)
    (K : Divisor X) (L : Divisor W) (hK : IsCanonical K) (hL : IsCanonical L)
    (hk : PushesTo a L K) (E : Prime W) (d : ℝ) (hd : PullbackCoeff a K E d)
    (x : X.S) (hx : a.f E.val ⤳ x)
    (n : ℕ) (t : Fin n → X.S.presheaf.stalk x)
    (hdim : ringKrullDim (X.S.presheaf.stalk x) = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    d ≤ L E ∧ (∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) ≤ 1 + L E - d := by
  have hu := canonicalLift a hn hW K hK
  obtain ⟨r,hr,ω,hω,hmin⟩ := hK
  obtain ⟨hr',ν,hν,hform,hcomp⟩ := a.liftFrame hn hW hr ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hW hr' ν hν
  have hpush : PushesTo a A K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨z,hz,hz'⟩ := hmin P
    rw [hcomp F P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  have HA : A = L := hu.unique ⟨⟨r,hr',ν,hν,hA⟩,hpush⟩ ⟨hL,hk⟩
  subst A
  obtain ⟨m,hm,hM⟩ := hA E
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨s,j,hj,hs⟩ := X.parameters x hr t hdim ht
  let g (i : Fin r) := Graphs.germ X x (s i)
  let w := exteriorPower.ιMulti X.F r (fun i => KaehlerDifferential.D k X.F (g i))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine r hr) hω w
  have hf0 : f ≠ 0 := by
    intro he
    have hw : w ≠ 0 := generator_nonzero s hs (X.topLine r hr)
    exact hw (by rw [← hf,he,zero_smul])
  obtain ⟨V,hv,heq⟩ := canonicalParameterEquation hn x s hs ω hω hmin hf0 hf.symm
  have he : d = -(ord E (a.pull f) : ℝ) := by
    rw [hd.unique (heq.pullCoeff a E (hx.mem_open V.isOpen hv)) hn,
      map_inv₀,ord,Scheme.ord_inv,Int.cast_neg]
    rfl
  have hf' := hform g f hf.symm
  have hp : a.pull f ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr hf0
  have : IsDiscreteValuationRing (W.S.presheaf.stalk E.val) := primeStalkDVR hW E
  have hreg : -m ≤ ord E (a.pull f) :=
    hM.2 ⟨_,a.pull f,fun i => a.pull_germ E hx (s i),hp,hf',rfl⟩
  let val (i : Fin r) := (ord E (a.pull (g i)) : ℝ)
  have htot : (∑ i, val i) ≤ 1 + (ord E (a.pull f) : ℝ) - (- (m : ℝ)) := by
    unfold val
    exact_mod_cast determinant_order_bound hr' E ν hν (-m) hM
      (fun i => a.pull (g i)) _ hp hf'
  rw [he,hm]
  constructor
  · have hreg' : -(m : ℝ) ≤ (ord E (a.pull f) : ℝ) := by exact_mod_cast hreg
    linarith
  calc
    _ = ∑ i, val (j i) := Finset.sum_congr rfl fun i _ => by simp only [val,g,hj]
    _ = ∑ i ∈ Finset.univ.image j, val i := (Finset.sum_image j.injective.injOn).symm
    _ ≤ ∑ i, val i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        a.pull_germ_nonneg E hx (s i)
    _ ≤ _ := by linarith

private theorem twoParameters {E : Prime W} (hw : IsNormal W.S) (he : Exceptional a E)
    {n : ℕ} (t : Fin n → X.S.presheaf.stalk (a.f E.val))
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    ∃ i j, i ≠ j ∧ t i ≠ 0 ∧ t j ≠ 0 := by
  have hco : ¬ Order.coheight (a.f E.val) ≤ 1 := by
    intro h
    have hz := Order.lt_one_iff.mp (lt_of_le_of_ne h he)
    apply Session1.prime_non_dominant hw a E
    have hle := Scheme.le_iff_specializes.mpr
      ((genericPoint_specializes E.val).map a.f.continuous)
    exact ((Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp hz) hle)).antisymm
      (Scheme.le_iff_specializes.mp hle)).eq
  by_contra! h
  let S := Set.range t \ {0}
  have hS : S.Subsingleton := by
    rintro _ ⟨⟨i,rfl⟩,hi⟩ _ ⟨⟨j,rfl⟩,hj⟩
    exact congrArg t (by_contra fun hne => hj (h i j hne hi))
  have heq : Ideal.span S = IsLocalRing.maximalIdeal _ := by
    rw [← ht]
    refine le_antisymm (Ideal.span_mono Set.sdiff_subset) (Ideal.span_le.mpr ?_)
    intro x hx
    by_cases hz : x = 0
    · rw [hz]; exact Ideal.zero_mem _
    exact Ideal.subset_span ⟨hx,hz⟩
  have h1 : (IsLocalRing.maximalIdeal (X.S.presheaf.stalk (a.f E.val))).spanFinrank ≤ 1 := by
    rw [← heq]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite
      (R := X.S.presheaf.stalk (a.f E.val)) hS.finite).trans ((Set.ncard_le_one_iff hS.finite).mpr (fun hx hy => hS hx hy))
  have hdim : ringKrullDim (X.S.presheaf.stalk (a.f E.val)) ≤ 1 :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast h1)
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  exact hco (by exact_mod_cast hdim)


private theorem parameterValue {E : Prime W} (hw : IsNormal W.S)
    {z : X.S.presheaf.stalk (a.f E.val)} (hz : z ≠ 0)
    (hmax : z ∈ IsLocalRing.maximalIdeal _) :
    1 ≤ (ord E (a.pull (germ X (a.f E.val) z)) : ℝ) := by
  have := primeStalkDVR hw E
  have hne : a.f.stalkMap E.val z ≠ 0 := by
    intro h
    have e := a.pull_stalk E.val z
    rw [h,map_zero] at e
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz) e.symm
  simp only [germ,ord,← a.pull_stalk]
  exact_mod_cast (Scheme.mem_maximalIdeal_iff_one_le_ord hne).mp
    (by rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff
      (a.f.stalkMap E.val).hom,← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal])

/-- If an exceptional prime occurs on an effective crepant model
above a regular point of the base, its centre meets the boundary. -/
theorem meets [IsAlgClosed k] {E : Prime W} (hw : IsNormal W.S) (he : Exceptional a E)
    (hfac : QFactorial X) {K B : Divisor X} {L G : Divisor W}
    (h : SubPair K B) (hL : IsCanonical L) (hp : PushesTo a L K)
    (hG : 0 ≤ G) (hq : PullsTo a (K+B) (L+G))
    (hs : SNCAt B (a.f E.val)) : a.f E.val ∈ support B := by
  by_contra hout
  obtain ⟨_,n,t,hdim,ht,_⟩ := hs
  obtain ⟨D,hD,_,_⟩ := pullbackExists h.1 hw a K (realCartierOfFactorial hfac _)
  have hb : PullbackCoeff a B E 0 := by
    refine ⟨⟨(support B)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,0,Fin.elim0,Fin.elim0,
      hout,fun i => i.elim0,fun P hP => ?_,by simp⟩
    have hz : B P = 0 := by_contra fun h => hP (Graphs.support_of_coeff h)
    simp [hz]
  have hc := (hD E).add_smul hb 1
  rw [one_smul,mul_zero,add_zero] at hc
  have hval := (localEstimates h.1 hw a K L h.2.1 hL hp E (D E) (hD E)
    _ (specializes_refl _) n t hdim ht).2
  rw [hc.unique (hq E) h.1,Finsupp.add_apply] at hval
  obtain ⟨i,j,hn,hi,hj⟩ := twoParameters hw he t ht
  let v (l : Fin n) := (ord E (a.pull (germ X (a.f E.val) (t l))) : ℝ)
  have hmax (l) : t l ∈ IsLocalRing.maximalIdeal _ := by
    rw [← ht]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hle : ∑ l ∈ ({i,j} : Finset _), v l ≤ ∑ l, v l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
      a.pull_germ_nonneg E (specializes_refl _) (t l)
  rw [Finset.sum_pair hn] at hle
  have hi' : 1 ≤ v i := parameterValue hw hi (hmax i)
  have hj' : 1 ≤ v j := parameterValue hw hj (hmax j)
  have he' : (0 : ℝ) ≤ G E := hG E
  linarith [hle.trans hval]

end BCHM.Comparison.FanBase
end
end
