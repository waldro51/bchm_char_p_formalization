module

public import BCHM.Types.Comparison
import BCHM.Divisors
import BCHM.Session3.ParameterForms
import BCHM.Session2.Sections
import BCHM.Session2.Coefficients
import BCHM.Session1.Linear
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A local version of the parameter estimate in BCHM.Divisors.
At a centre of higher codimension the parameter of a single unit prime
cannot account for the whole discrepancy. The coefficient computation
uses the pullback identities in BCHM.Divisors and the second-parameter argument of
Session3.GStepsLate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Floors
open BCHM.Session3
variable {k : Type u} [Field k] {X W : Variety k}
attribute [local instance] Variety.scalars

private theorem parameterEstimate [IsAlgClosed k] (hn : IsNormal X.S)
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

private theorem secondParameter {J : Prime X} {x : X.S} (hj : J.val ⤳ x) (hne : x ≠ J.val)
    {n : ℕ} {t : Fin n → X.S.presheaf.stalk x}
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) (i : Fin n) :
    ∃ j, j ≠ i ∧ t j ≠ 0 := by
  by_contra! hz
  have hm : IsLocalRing.maximalIdeal (X.S.presheaf.stalk x) = Ideal.span {t i} := by
    rw [← ht]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_range_self i)))
    rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j
      exact Ideal.subset_span rfl
    rw [hz j h]
    exact Ideal.zero_mem _
  have h1 : (IsLocalRing.maximalIdeal (X.S.presheaf.stalk x)).spanFinrank ≤ 1 := by
    rw [hm]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite
      (R := X.S.presheaf.stalk x) (Set.finite_singleton (t i))
  have he : Order.coheight x ≤ 1 := by
    have hr := ringKrullDim_le_spanFinrank_maximalIdeal (X.S.presheaf.stalk x)
    have hh : ringKrullDim (X.S.presheaf.stalk x) ≤ 1 := hr.trans (by exact_mod_cast h1)
    rw [ringKrullDim_stalk_eq_coheight] at hh
    exact_mod_cast hh
  have hlt : x < J.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hj) fun h =>
    hne (((Scheme.le_iff_specializes.mp h).antisymm hj).eq)
  have hu := Order.coheight_add_one_le hlt
  rw [J.property] at hu
  have := hu.trans he
  norm_num at this

private theorem strictCoefficient (a : Modification W X) (E : Prime W)
    (S : Divisor X) {x : X.S} (he : a.f E.val = x) (hs : SNCAt S x)
    (hb : ∀ P, S P ≤ 1) (J : Prime X) (hu : ∀ P, P ≠ J → S P < 1)
    (hw : IsNormal W.S) (hne : Order.coheight x ≠ 1) :
    ∃ (n : ℕ) (t : Fin n → X.S.presheaf.stalk x) (b : ℝ),
      ringKrullDim (X.S.presheaf.stalk x) = n ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      PullbackCoeff a S E b ∧ b ≤ (∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) ∧
      (0 < b → b < ∑ i, (ord E (a.pull (Graphs.germ X x (t i))) : ℝ)) := by
  obtain ⟨_,n,t,hd,ht,j,hj,heq⟩ := hs
  letI : Fintype (Through S x) :=
    (S.support.finite_toSet.subset
      (show {P : Prime X | S P ≠ 0 ∧ x ∈ P.locus} ⊆ (S.support : Set (Prime X)) from
        fun P hP => Finsupp.mem_support_iff.mpr hP.1)).fintype
  let f (i : Fin n) := Graphs.germ X x (t i)
  let v (i : Fin n) := (ord E (a.pull (f i)) : ℝ)
  let b := ∑ P : Through S x, S P.val * v (j P)
  have hge (i) : 0 ≤ v i := a.pull_germ_nonneg E (specializes_of_eq he) _
  have hub : ∑ P : Through S x, v (j P) ≤ ∑ i, v i := by
    rw [← Finset.sum_image hj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hge i)
  have hle (P : Through S x) : S P.val * v (j P) ≤ v (j P) :=
    mul_le_of_le_one_left (hge _) (hb _)
  refine ⟨n,t,b,hd,ht,?_,(Finset.sum_le_sum (fun P _ => hle P)).trans hub,?_⟩
  · choose V hx hv' using heq
    let s := S.support.filter (fun P => x ∉ P.locus)
    let U : X.S.Opens := ⟨(⋂ P : Through S x, (V P : Set X.S)) ∩ (⋂ P ∈ s, P.locusᶜ),
      (isOpen_iInter_of_finite (fun P => (V P).isOpen)).inter
        (isOpen_biInter_finset fun P _ => isClosed_closure.isOpen_compl)⟩
    have hU : x ∈ U := ⟨Set.mem_iInter.mpr hx,
      Set.mem_iInter₂.mpr (fun _ hP => (Finset.mem_filter.mp hP).2)⟩
    apply PullbackCoeff.of_finite a E U (he.symm ▸ hU) (fun P : Through S x => S P.val)
      (fun P => f (j P)) (fun P => (hv' P).1)
    intro Q hQ
    have hterm (P : Through S x) : (ord Q (f (j P)) : ℝ) = P.val.divisor Q :=
      ((hv' P).2 Q (Set.mem_iInter.mp hQ.1 P)).symm
    simp only [hterm]
    by_cases h0 : S Q = 0
    · rw [h0]
      exact (Finset.sum_eq_zero fun P _ => by
        have hn : P.val ≠ Q := fun h => P.property.1 (h.symm ▸ h0)
        simp [Prime.divisor,hn]).symm
    have hqx : x ∈ Q.locus := by
      by_contra hq'
      have hm : Q ∈ s := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0,hq'⟩
      exact Set.mem_iInter₂.mp hQ.2 Q hm (subset_closure (Set.mem_singleton _))
    let q : Through S x := ⟨Q,h0,hqx⟩
    rw [Finset.sum_eq_single q]
    · simp [q,Prime.divisor]
    · intro P _ hp
      have hne : P.val ≠ Q := fun h => hp (Subtype.ext h)
      simp [Prime.divisor,hne]
    · simp
  · intro hpos
    have pos (i : Fin n) (hi : t i ≠ 0) : 0 < v i := by
      subst x
      have hm : t i ∈ IsLocalRing.maximalIdeal _ := ht ▸ Ideal.subset_span (Set.mem_range_self i)
      have ht' : a.f.stalkMap E.val (t i) ≠ 0 := by
        intro he
        have h0 := a.pull_stalk E.val (t i)
        rw [he,map_zero] at h0
        exact (map_ne_zero _).mpr (Scheme.algebraMap_functionField_ne_zero hi) h0.symm
      have := primeStalkDVR hw E
      have hmax : a.f.stalkMap E.val (t i) ∈ IsLocalRing.maximalIdeal _ := by
        rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
          isUnit_map_iff (a.f.stalkMap E.val).hom]
        simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using hm
      have h := (Scheme.mem_maximalIdeal_iff_one_le_ord ht').mp hmax
      rw [a.pull_stalk] at h
      exact Int.cast_pos.mpr h
    by_cases hex : ∃ P : Through S x, P.val ≠ J
    · obtain ⟨P,hP⟩ := hex
      have hp : t (j P) ≠ 0 := by
        obtain ⟨_,_,hn,_⟩ := heq P
        exact fun e => hn (by rw [e,map_zero])
      exact lt_of_lt_of_le (Finset.sum_lt_sum (fun Q _ => hle Q)
        ⟨P, Finset.mem_univ P, mul_lt_of_lt_one_left (pos _ hp) (hu _ hP)⟩) hub
    push Not at hex
    obtain ⟨P,_⟩ : ∃ P : Through S x, 0 < v (j P) := by
      by_contra! hnone
      exact hpos.not_ge (Finset.sum_nonpos fun P _ => (hle P).trans (hnone P))
    have hn : x ≠ P.val.val := fun e => hne (by rw [e,P.val.property])
    obtain ⟨l,hl,hl'⟩ := secondParameter (J := P.val)
      (specializes_iff_mem_closure.mpr P.property.2) hn ht (j P)
    have hle' : b ≤ v (j P) := by
      unfold b
      rw [Finset.sum_eq_single P]
      · exact hle P
      · exact fun Q _ h => False.elim (h (Subtype.ext ((hex Q).trans (hex P).symm)))
      · simp
    have hlt : v (j P) < ∑ i, v i := by
      calc
        _ < v l + v (j P) := lt_add_of_pos_left _ (pos l hl')
        _ = ∑ i ∈ ({l,j P} : Finset (Fin n)), v i := by
          rw [Finset.sum_insert (by simpa using hl : l ∉ ({j P} : Finset (Fin n))),
            Finset.sum_singleton]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hge i)
    exact hle'.trans_lt hlt

private theorem sncSubset {B G : Divisor X} (h : 0 ≤ G) (hle : G ≤ B)
    {x : X.S} (hs : SNCAt B x) : SNCAt G x := by
  obtain ⟨hr,n,t,hd,ht,j,hj,he⟩ := hs
  let i : Through G x → Through B x := fun P =>
    ⟨P.val, fun hz => P.property.1 (le_antisymm ((hle P.val).trans_eq hz) (h P.val)),
      P.property.2⟩
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun u : Through B x => u.val) he)
  exact ⟨hr,n,t,hd,ht,j ∘ i,hj.comp hi,fun P => he (i P)⟩

theorem plt [IsAlgClosed k] {K B : Divisor X} (hf : QFactorial X)
    (h : Dlt K B) (G : Divisor X) (hg : 0 ≤ G) (hle : G ≤ B)
    (J : Prime X) (hu : ∀ P, P ≠ J → G P < 1) : Plt K G := by
  have hx := h.1.2.1.1
  have hk := h.1.2.1.2.1
  have H (T : Variety k) (hn : IsNormal T.S) (a : Modification T X) (E : Prime T) :
      ∃ u v : ℝ, LogDiscrepancy a K B E u ∧ LogDiscrepancy a K G E v ∧ 0 ≤ u ∧ u ≤ v := by
    obtain ⟨d,⟨L,hl,hp,hc⟩,hd⟩ := h.1.2.2 T hn a E
    obtain ⟨F,hF,_⟩ := pullbackExists hx hn a (B-G) (realCartierOfFactorial hf _)
    have hpos := (hF E).nonneg hx (sub_nonneg.mpr hle)
    refine ⟨d,d+F E,⟨L,hl,hp,hc⟩,⟨L,hl,hp,?_⟩,hd,le_add_of_nonneg_right hpos⟩
    have hp' := coeffSub hc (hF E)
    rw [show K+B-(B-G) = K+G by abel, sub_sub] at hp'
    exact hp'
  refine ⟨⟨hg,⟨hx,hk,realCartierOfFactorial hf _⟩,?_⟩,?_⟩
  · intro T hn a E
    obtain ⟨u,v,_,hv,hu',h⟩ := H T hn a E
    exact ⟨v,hv,hu'.trans h⟩
  intro T hn a E hne d hd
  obtain ⟨u,v,hu',⟨M,hm,hp,hc⟩,hpos,hv⟩ := H T hn a E
  obtain ⟨L,hl,hl',hd'⟩ := hd
  have hM : M = L := (canonicalLift a hx hn K hk).unique ⟨hm,hp⟩ ⟨hl,hl'⟩
  subst M
  have hval : v = d := by linarith only [hc.unique hd' hx]
  subst v
  by_contra! hneg
  have h0 : u = 0 := le_antisymm (hv.trans hneg) hpos
  subst u
  obtain ⟨V,hV,hzero⟩ := h.2
  have hs := sncSubset hg hle (hV _ (hzero T hn a E hu'))
  obtain ⟨n,t,b,hdim,ht,hb,hbound,hstrict⟩ := strictCoefficient a E G rfl hs
    (fun P => (hle P).trans (h.1.2.bound P)) J hu hn hne
  obtain ⟨F,hF,_⟩ := pullbackExists hx hn a K (realCartierOfFactorial hf K)
  have he := (coeffAdd (hF E) hb).unique hd' hx
  obtain ⟨hh,hpar⟩ := parameterEstimate hx hn a K L hk hl hl' E (F E) (hF E)
    _ (specializes_refl _) n t hdim ht
  linarith only [hstrict (by linarith), hpar, he, hneg]

theorem single [IsAlgClosed k] {K B : Divisor X} (h : Dlt K B)
    (J : Prime X) (hu : ∀ P, P ≠ J → B P < 1) : Plt K B := by
  refine ⟨h.1,fun T hn a E hne d hd => ?_⟩
  have hx := h.1.2.1.1
  have hk := h.1.2.1.2.1
  obtain ⟨u,⟨M,hm,hp,hc⟩,hpos⟩ := h.1.2.2 T hn a E
  obtain ⟨L,hl,hl',hd'⟩ := hd
  have hM : M = L := (canonicalLift a hx hn K hk).unique ⟨hm,hp⟩ ⟨hl,hl'⟩
  subst M
  have hval : u = d := by linarith only [hc.unique hd' hx]
  subst u
  by_contra! hneg
  have h0 := le_antisymm hneg hpos
  subst d
  obtain ⟨V,hV,hzero⟩ := h.2
  have hs := hV _ (hzero T hn a E ⟨L,hl,hl',hd'⟩)
  obtain ⟨n,t,b,hdim,ht,hb,hbound,hstrict⟩ := strictCoefficient a E B rfl hs
    h.1.2.bound J hu hn hne
  have he := coeffSub hd' hb
  rw [add_sub_cancel_right] at he
  obtain ⟨hh,hpar⟩ := parameterEstimate hx hn a K L hk hl hl' E _ he
    _ (specializes_refl _) n t hdim ht
  linarith only [hstrict (by linarith),hpar]

theorem oneFloor [IsAlgClosed k] {K B : Divisor X} {L A : Prime X}
    (hf : QFactorial X) (h : Dlt K (L.divisor + A.divisor + B))
    (hne : L ≠ A) (hb : 0 ≤ B) (ha : B A = 0) (hB : ∀ P, B P < 1)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ < 1) :
    Plt K (L.divisor + (1-δ) • A.divisor + B) := by
  apply plt hf h _ (add_nonneg (add_nonneg (primeEffective _)
    (smul_nonneg (sub_nonneg.mpr hd.le) (primeEffective _))) hb) _ L
  · intro P hp
    by_cases he : A = P
    · subst P
      simp [Prime.divisor,hne,ha,hδ]
    simpa [Prime.divisor,Ne.symm hp,he] using hB P
  · intro P
    have hpos : 0 ≤ A.divisor P := primeEffective A P
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith [mul_nonneg hδ.le hpos]

end BCHM.Comparison.Floors
end
