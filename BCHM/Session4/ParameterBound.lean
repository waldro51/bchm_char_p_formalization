module
public import BCHM.Session1.BaseEquations
public import BCHM.Session4.NonLocus
public import BCHM.Valuations
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Graphs
variable {k : Type u} [Field k] {X W : Variety k}

theorem centre_order (a : Modification W X) (hn : IsNormal W.S)
    (E : Prime W) : Center X (fun t => (ord E (a.pull t) : ℝ)) (a.f E.val) := by
  have := primeStalkDVR hn E
  intro z hz
  have hne : a.f.stalkMap E.val z ≠ 0 := by
    intro h
    have e := a.pull_stalk E.val z
    rw [h,map_zero] at e
    exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz) e.symm
  simp only [germ,ord,← a.pull_stalk,Int.cast_pos]
  refine ⟨by exact_mod_cast Scheme.ord_algebraMap_nonneg hne,?_⟩
  rw [Int.lt_iff_add_one_le,zero_add,← Scheme.mem_maximalIdeal_iff_one_le_ord hne,
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff (a.f.stalkMap E.val).hom]

theorem parameter_sum {a : Modification W X} (hw : IsNormal W.S)
    {E : Prime W} {d : ℝ} (hd : Discrepancy X (fun f => (ord E (a.pull f) : ℝ)) d)
    (hr : Regular X) {n : ℕ} (t : Fin n → X.S.presheaf.stalk (a.f E.val))
    (hdim : ringKrullDim (X.S.presheaf.stalk (a.f E.val)) = n)
    (hspan : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    ∑ i, (ord E (a.pull (germ X (a.f E.val) (t i))) : ℝ) ≤ d := by
  let v := fun f => (ord E (a.pull f) : ℝ)
  let x := a.f E.val
  have hc : Center X v x := centre_order a hw E
  obtain ⟨L,⟨hn,hL,hcart⟩,_,hlub⟩ := hd
  have hpush : PushesTo (Modification.identity X) L L := fun Q E h => congrArg L (Subtype.ext h)
  have hpull : PullsTo (Modification.identity X) (L+0) (L+0) := by
    intro Q
    obtain ⟨c,hc',_⟩ := pullbackCoeffUnique hn hn (.identity X) Q (L+0) hcart
    rwa [← identityCoeff _ _ hc']
  have hzero : Value v (L-(L+0)) 0 := by
    rw [add_zero,sub_self]
    exact ⟨x,⊤,0,Fin.elim0,Fin.elim0,hc,trivial,fun i => Fin.elim0 i,by simp,by simp⟩
  apply hlub.1
  exact ⟨X,hr,.identity X,L,L+0,hL,hpush,hpull,x,n,t,0,hc,hdim,hspan,
    hzero,(zero_add _).symm⟩

end BCHM.Directed
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Graphs
variable {k : Type u} [Field k] {X W : Variety k} {K B : Divisor X} {a : Modification W X}
   {δ b : ℝ}

/-- All components have discrepancy at least δ. At an intersection of
two components at least one of the two discrepancies is at least b. -/
def SeparatedWeights (B : Divisor X) (δ b : ℝ) : Prop :=
  (∀ P, δ ≤ 1 - B P) ∧ ∀ P Q, P ≠ Q → B P ≠ 0 → B Q ≠ 0 →
    ¬ Disjoint P.locus Q.locus → b ≤ 1 - B P ∨ b ≤ 1 - B Q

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

theorem parameterWeights {E : Prime W} (hs : SNCAt B (a.f E.val))
    (hδ' : δ ≤ 1) (hb : b ≤ 1) (h : SeparatedWeights B δ b) :
    ∃ (n : ℕ) (t : Fin n → X.S.presheaf.stalk (a.f E.val)) (c : Fin n → ℝ),
      ringKrullDim (X.S.presheaf.stalk (a.f E.val)) = n ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      (∀ i, δ ≤ 1-c i) ∧ (∀ i j, i ≠ j → b ≤ 1-c i ∨ b ≤ 1-c j) ∧
      (∀ y : X.S, SNCAt B y → y ⤳ a.f E.val →
        (∀ P, B P ≠ 0 → a.f E.val ∈ P.locus → y ∈ P.locus) →
        (∀ i, t i ≠ 0 → c i ≠ 0) → y = a.f E.val) ∧
      PullbackCoeff a B E (∑ i, c i * (ord E
        (a.pull (germ X (a.f E.val) (t i))) : ℝ)) := by
  let x := a.f E.val
  obtain ⟨_,n,t,hd,ht,j,hj,hEq⟩ := hs
  let T := {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus}
  let J (i : Fin n) (hi : i ∈ Set.range j) : T := Classical.choose hi
  have hj' (i) (hi : i ∈ Set.range j) : j (J i hi) = i := Classical.choose_spec hi
  let c (i) := if hi : i ∈ Set.range j then B (J i hi).val else 0
  let f (i) := if i ∈ Set.range j then germ X x (t i) else 1
  have hc (P : T) : c (j P) = B P.val := by
    have hh := Set.mem_range_self (f := j) P
    simp only [c,dite_eq_left hh,hj (hj' _ hh)]
  have heq (i : Fin n) : ∃ U : X.S.Opens, x ∈ U ∧ f i ≠ 0 ∧
      ∀ Q : Prime X, Q.val ∈ U →
        (ord Q (f i) : ℝ) = if ∃ P : T, P.val = Q ∧ j P = i then 1 else 0 := by
    by_cases hi : i ∈ Set.range j
    · obtain ⟨P,rfl⟩ := hi
      obtain ⟨U,hu,hn,he⟩ := hEq P
      have hf : f (j P) = germ X x (t (j P)) := ite_eq_left (Set.mem_range_self _)
      refine ⟨U,hu,hf.symm ▸ hn,fun Q hQ => ?_⟩
      rw [hf,← he Q hQ,Prime.divisor,Finsupp.single_apply]
      simp [hj.eq_iff]
    · refine ⟨⊤,trivial,by simp only [f,ite_eq_right hi,ne_eq,one_ne_zero,not_false_eq_true],fun P _ => ?_⟩
      have hne : ¬ ∃ Q : T, Q.val = P ∧ j Q = i := fun ⟨Q,_,he⟩ => hi ⟨Q,he⟩
      rw [show f i = 1 from ite_eq_right hi,ite_eq_right hne]; simp [ord]
  refine ⟨n,t,c,hd,ht,fun i => ?_,fun i l hil => ?_,?_,?_⟩
  · by_cases hi : i ∈ Set.range j
    · obtain ⟨P,rfl⟩ := hi
      rw [hc]
      exact h.1 _
    simpa only [c,dite_eq_right hi,sub_zero] using hδ'
  · by_cases hi : i ∈ Set.range j
    · obtain ⟨P,rfl⟩ := hi
      by_cases hl : l ∈ Set.range j
      · obtain ⟨Q,rfl⟩ := hl
        rw [hc,hc]
        exact h.2 _ _ (fun he => hil (congrArg j (Subtype.ext he))) P.property.1 Q.property.1
          (fun hd => Set.disjoint_left.mp hd P.property.2 Q.property.2)
      exact Or.inr (by simpa only [c,dite_eq_right hl,sub_zero] using hb)
    exact Or.inl (by simpa only [c,dite_eq_right hi,sub_zero] using hb)
  · intro y hs hy hkeep ht'
    obtain ⟨_,m,_,hm,_,u,hu,_⟩ := hs
    let I := {i : Fin n // t i ≠ 0}
    have hit (i : I) : i.val ∈ Set.range j := by
      by_contra hnot
      exact ht' i.val i.property (by simp only [c,dite_eq_right hnot])
    let R (i : I) := J i.val (hit i)
    let g (i : I) : {P : Prime X // B P ≠ 0 ∧ y ∈ P.locus} :=
      ⟨(R i).val,(R i).property.1,hkeep _ (R i).property.1 (R i).property.2⟩
    have hg : Function.Injective (u ∘ g) := by
      intro i l e
      have hu' : (g i).val = (g l).val := congrArg Subtype.val (hu e)
      have hR : R i = R l := Subtype.ext hu'
      exact Subtype.ext ((hj' _ (hit i)).symm.trans ((congrArg j hR).trans (hj' _ (hit l))))
    let w (i : I) := t i.val
    have hw : Ideal.span (Set.range w) = IsLocalRing.maximalIdeal _ := by
      rw [← ht]
      refine le_antisymm (Ideal.span_mono (by rintro _ ⟨i,rfl⟩; exact Set.mem_range_self _))
        (Ideal.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      by_cases h : t i = 0
      · rw [h]; exact Ideal.zero_mem _
      exact Ideal.subset_span ⟨⟨i,h⟩,rfl⟩
    have hspan : (IsLocalRing.maximalIdeal (X.S.presheaf.stalk x)).spanFinrank ≤ m := by
      rw [← hw]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      have hc : Fintype.card I ≤ m := by simpa using Fintype.card_le_of_injective _ hg
      exact le_trans (by simpa using Set.ncard_image_le (f := w) Set.finite_univ) hc
    have hdim : ringKrullDim (X.S.presheaf.stalk x) ≤ m :=
      (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hspan)
    rw [ringKrullDim_stalk_eq_coheight] at hdim hm hd
    have hy' : x ≤ y := Scheme.le_iff_specializes.mpr hy
    by_contra hne
    have hlt : x < y := lt_of_le_not_ge hy' (fun hyx =>
      hne (hy.antisymm (Scheme.le_iff_specializes.mp hyx)).eq)
    have hxy : Order.coheight x ≤ m := by exact_mod_cast hdim
    have hmy : Order.coheight y = m := by exact_mod_cast hm
    exact (Order.coheight_le_coe_iff.mp hxy y hlt).ne hmy
  choose V hx hn hv using heq
  let O : X.S.Opens := ⟨(⋂ i, (V i : Set X.S)) ∩
      (⋂ P ∈ B.support.filter (fun P => x ∉ P.locus), P.locusᶜ),
    (isOpen_iInter_of_finite (fun i => (V i).isOpen)).inter
      (isOpen_biInter_finset fun P _ => isClosed_closure.isOpen_compl)⟩
  have hxO : x ∈ O := ⟨Set.mem_iInter.mpr hx,
    Set.mem_iInter₂.mpr (fun _ hP => (Finset.mem_filter.mp hP).2)⟩
  refine ⟨O,n,c,f,hxO,hn,?_,?_⟩
  · intro Q hQ
    by_cases h0 : B Q = 0
    · rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hh : ¬ ∃ P : T, P.val = Q ∧ j P = i := by
        rintro ⟨P,rfl,_⟩
        exact P.property.1 h0
      rw [hv i Q (Set.mem_iInter.mp hQ.1 i),ite_eq_right hh,mul_zero]
    have hqx : x ∈ Q.locus := by
      by_contra hq'
      exact Set.mem_iInter₂.mp hQ.2 Q (Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr h0,hq'⟩) (subset_closure (Set.mem_singleton _))
    let q : T := ⟨Q,h0,hqx⟩
    change B q.val = ∑ i, c i * (ord q.val (f i) : ℝ)
    rw [Finset.sum_eq_single (j q)]
    · rw [hv _ _ (Set.mem_iInter.mp hQ.1 _),ite_eq_left ⟨q,rfl,rfl⟩,mul_one,hc]
    · intro i _ hi
      have hne : ¬ ∃ P : T, P.val = q.val ∧ j P = i := by
        rintro ⟨P,hP,he⟩
        exact hi (he.symm.trans (congrArg j (Subtype.ext hP)))
      rw [hv _ _ (Set.mem_iInter.mp hQ.1 _),ite_eq_right hne,mul_zero]
    · simp
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ Set.range j
    · rw [show f i = germ X x (t i) from ite_eq_left hi]
    simp only [c,dite_eq_right hi,zero_mul]

/-- An exceptional centre has at least two nonzero parameters. If at
most one can have small discrepancy, the total cost is at least b + δ. -/
theorem lowBound [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (hs : ∀ x, SNCAt B x)
    (hw : IsNormal W.S) {E : Prime W} (he : Exceptional a E)
    {d : ℝ} (hd : LogDiscrepancy a K B E d)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hb : b ≤ 1) (hwgt : SeparatedWeights B δ b) :
    b + δ ≤ d := by
  obtain ⟨n,t,c,hdim,ht,hc,hlarge,_,hB⟩ := parameterWeights (a := a) (E := E)
    (hs _) hδ' hb hwgt
  obtain ⟨i,j,hij,hi,hj⟩ := twoParameters hw he t ht
  obtain ⟨L,hl,hpush,hD⟩ := hd
  have hr : Regular X := fun x => (hs x).1
  obtain ⟨M,hM,_,_⟩ := pullbackExists h.1 hw a K
    (Dilution.realCartierOnRegular h.1 hr _)
  have hdisc := discrepancyAtPrime hp hr hw a K L h.2.1 hl hpush E (M E) (hM E)
  let v (l) := (ord E (a.pull (germ X (a.f E.val) (t l))) : ℝ)
  have huv : ∑ l, v l ≤ 1+L E-M E :=
    Directed.parameter_sum hw hdisc hr t hdim ht
  have heq : 1 + L E - d = M E + ∑ l, c l * v l := by
    apply hD.unique _ h.1
    simpa only [one_smul,one_mul] using (hM E).add_smul hB 1
  have hv (l) (hl : t l ≠ 0) : 1 ≤ v l := by
    have hpos := (Directed.centre_order a hw E _ hl).2.mpr (by
      rw [← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,← ht]
      exact Ideal.subset_span (Set.mem_range_self l))
    rw [Int.cast_pos,Int.lt_iff_add_one_le,zero_add] at hpos
    unfold v
    exact_mod_cast hpos
  have hn (l) : 0 ≤ (1-c l) * v l := by
    apply mul_nonneg (hδ.trans (hc _))
    by_cases h0 : t l = 0
    · simp [v,h0,germ,ord]
    exact zero_le_one.trans (hv l h0)
  calc
    b+δ ≤ (1-c i) * v i + (1-c j) * v j := by
      have h₁ := le_mul_of_one_le_right (hδ.trans (hc i)) (hv i hi)
      have h₂ := le_mul_of_one_le_right (hδ.trans (hc j)) (hv j hj)
      rcases hlarge i j hij with hh|hh <;> linarith [hc i,hc j]
    _ = ∑ l ∈ ({i,j} : Finset (Fin n)), (1-c l)*v l := by simp [hij]
    _ ≤ ∑ l, (1-c l)*v l := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun l _ _ => hn l
    _ ≤ d := by
      simp only [sub_mul,one_mul,Finset.sum_sub_distrib]
      linarith

end BCHM.Session4
end
end
