module

public import BCHM.Session1.SystemsOrders
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Exceptional divisors over a regular crossing model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X W : Variety k}

/-- Push forward the change of frame between the given canonical divisor
and the lift of a fixed canonical divisor. -/
private theorem canonicalDown [IsAlgClosed k] (a : Modification W X)
    (hw : IsNormal W.S) (hx : IsNormal X.S) {K : Divisor X} {L : Divisor W}
    (hL : IsCanonical L) (hp : PushesTo a L K) : IsCanonical K := by
  obtain ⟨J,hJ⟩ := canonicalExists X hx
  obtain ⟨M,⟨hM,hp'⟩,_⟩ := canonicalLift a hx hw J hJ
  obtain ⟨s,hs,hs'⟩ := canonicalRatio L M hL hM
  obtain ⟨t,rfl⟩ := a.pull.surjective s
  have he : Principal (K-J) t := by
    refine ⟨(map_ne_zero_iff _ a.pull.injective).mp hs, fun P => ?_⟩
    obtain ⟨E, hE, _⟩ := a.primeOver hx P
    rw [← a.ord_pull hx hw E P hE, ← hs', Finsupp.sub_apply, Finsupp.sub_apply, hp P E hE, hp' P E hE]
  have hk := hJ.changeFrame he
  rw [add_comm J, sub_add_cancel] at hk
  exact hk

theorem notGeneric (a : Modification W X) (hw : IsNormal W.S) (E : Prime W) :
    a.f E.val ≠ genericPoint X.S := by
  intro he
  have := primeStalkDVR hw E
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (W.S.presheaf.stalk E.val)
  let z := algebraMap (W.S.presheaf.stalk E.val) W.S.functionField u
  obtain ⟨t, ht⟩ : ∃ t : X.S.presheaf.stalk (a.f E.val),
      algebraMap (X.S.presheaf.stalk (a.f E.val)) X.S.functionField t = a.pull.symm z := by
    rw [he]
    refine ⟨a.pull.symm z, ?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have ht' : t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact (map_ne_zero a.pull.symm).mpr (Scheme.algebraMap_functionField_ne_zero hu.ne_zero)
      ht.symm
  have hfield : IsField (X.S.presheaf.stalk (a.f E.val)) := by rw [he]; exact Field.toIsField _
  have ht'' : IsUnit t := by
    let _ := hfield.toField
    exact isUnit_iff_ne_zero.mpr ht'
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (x := E.val)
    (IsUnit.map (a.f.stalkMap E.val).hom ht'')
  rw [a.pull_stalk, ht, RingEquiv.apply_symm_apply, show W.S.ord z E.val = 1 from
    Scheme.ord_algebraMap_irreducible hu] at h0
  exact one_ne_zero h0

set_option maxHeartbeats 700000 in
/-- At the centre of an exceptional prime there must be at least two
nonzero parameters, both of strictly positive integral order. -/
private theorem parameterOrders (a : Modification W X) (hw : IsNormal W.S)
    (E : Prime W) (hex : Order.coheight (a.f E.val) ≠ 1)
    {n : ℕ} (t : Fin n → X.S.presheaf.stalk (a.f E.val))
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) :
    1 < ∑ i, (ord E (a.pull (Graphs.germ X (a.f E.val) (t i))) : ℝ) := by
  let R := X.S.presheaf.stalk (a.f E.val)
  have := primeStalkDVR hw E
  have hgt : 1 < Order.coheight (a.f E.val) := by
    have hlt : a.f E.val < genericPoint X.S := by
      refine ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes _),fun h => ?_⟩
      exact notGeneric a hw E ((Scheme.le_iff_specializes.mp h).antisymm
        (genericPoint_specializes _)).eq
    have hh : 1 ≤ Order.coheight (a.f E.val) :=
      le_trans le_add_self (Order.coheight_add_one_le hlt)
    exact lt_of_le_of_ne hh (Ne.symm hex)
  let S := Finset.univ.filter (fun i => t i ≠ 0)
  have hs : 1 < S.card := by
    have he : IsLocalRing.maximalIdeal R = Ideal.span (↑(S.image t) : Set R) := by
      rw [← ht]
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        by_cases h0 : t i = 0
        · rw [h0]
          exact Ideal.zero_mem _
        exact Ideal.subset_span (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩, rfl⟩)
      · apply Ideal.span_mono
        intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨i,rfl⟩
    have hle : (IsLocalRing.maximalIdeal R).spanFinrank ≤ S.card := by
      rw [he]
      apply le_trans _ (show (S.image t).card ≤ S.card from Finset.card_image_le)
      simpa only [Set.ncard_coe_finset] using Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
        (S.image t).finite_toSet
    have hd : ringKrullDim (X.S.presheaf.stalk (a.f E.val)) ≤ S.card :=
      (ringKrullDim_le_spanFinrank_maximalIdeal R).trans (by exact_mod_cast hle)
    rw [ringKrullDim_stalk_eq_coheight] at hd
    by_contra! h
    exact hgt.not_ge (by exact_mod_cast hd.trans (show (S.card : WithBot ℕ∞) ≤ 1 by
      exact_mod_cast h))
  let v (i : Fin n) := (ord E (a.pull (Graphs.germ X (a.f E.val) (t i))) : ℝ)
  have hpos (i) (hi : i ∈ S) : 1 ≤ v i := by
    have hz := (Finset.mem_filter.mp hi).2
    have hne : a.f.stalkMap E.val (t i) ≠ 0 := by
      intro h
      have e := a.pull_stalk E.val (t i)
      rw [h,map_zero] at e
      exact (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz) e.symm
    have hm : t i ∈ IsLocalRing.maximalIdeal R := by
      rw [← ht]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hm' : a.f.stalkMap E.val (t i) ∈ IsLocalRing.maximalIdeal _ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        isUnit_map_iff (a.f.stalkMap E.val).hom]
      exact hm
    simp only [v,Graphs.germ,ord,← a.pull_stalk]
    exact_mod_cast (Scheme.mem_maximalIdeal_iff_one_le_ord hne).mp hm'
  calc
    (1 : ℝ) < S.card := by exact_mod_cast hs
    _ = ∑ _i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, v i := Finset.sum_le_sum hpos
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => a.pull_germ_nonneg E (specializes_refl _) _)

private theorem integralOnRegular (hx : Graphs.Regular X)
    (a : Modification W X) (E : Prime W) {D : Divisor X} (hD : IntegralDiv D) :
    ∃ z : ℤ, PullbackCoeff a D E z := by
  obtain ⟨V,f,hV,he⟩ := hx.integralCartier D hD (a.f E.val)
  exact ⟨_,(show EquationOn D V f from he).pullCoeff a E hV⟩

private theorem smallerThanReduced (B S : Divisor X) (hr : ∀ P, S P = 0 ∨ S P = 1)
    (hb : ∀ P, B P ≠ 0 → S P = 1 ∧ B P < 1) :
    ∃ c : ℝ, c < 1 ∧ B ≤ c • S := by
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, c < 1 ∧ ∀ P, B P ≤ c := by
    let T := insert (0 : ℝ) (B.support.image B)
    obtain ⟨c, hc, hm⟩ := T.exists_max_image id (Finset.insert_nonempty _ _)
    refine ⟨c,?_,fun P => hm (B P) ?_⟩
    · rcases Finset.mem_insert.mp hc with rfl | h
      · exact zero_lt_one
      obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp h
      exact (hb P (Finsupp.mem_support_iff.mp hP)).2
    · by_cases h : B P = 0
      · exact Finset.mem_insert.mpr (Or.inl h)
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨P,Finsupp.mem_support_iff.mpr h,rfl⟩))
  refine ⟨c,hc,fun P => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul]
  rcases hr P with h | h
  · have h0 : B P = 0 := by
      by_contra hn
      exact zero_ne_one (h.symm.trans (hb P hn).1)
    rw [h0,h,mul_zero]
  rw [h,mul_one]
  exact hc' P

set_option maxHeartbeats 800000 in
theorem exceptionalMarking [IsAlgClosed k] (a : Modification W X) (hw : IsNormal W.S)
    (E : Prime W) (hex : Order.coheight (a.f E.val) ≠ 1)
    (K B S : Divisor X) (hs : ∀ x, SNCAt S x) (hr : ∀ P, S P = 0 ∨ S P = 1)
    (hb : ∀ P, B P ≠ 0 → S P = 1 ∧ B P < 1)
    (δ : ℝ) (he : LogDiscrepancy a K B E δ) (hd : δ ≤ 1) :
    LogDiscrepancy a K S E 0 := by
  have hx : Graphs.Regular X := fun x => (hs x).1
  obtain ⟨L,hL,hp,hb'⟩ := he
  have hK := canonicalDown a hw hx.normal hL hp
  obtain ⟨d,hk⟩ := integralOnRegular hx a E (D := K) (by
    obtain ⟨_,_,_,_,hK'⟩ := hK
    exact fun P => (hK' P).imp (fun _ h => h.1))
  obtain ⟨u,hu⟩ := integralOnRegular hx a E (D := S) (by
    intro P
    rcases hr P with h | h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩)
  obtain ⟨_,n,t,hdt,ht,_⟩ := hs (a.f E.val)
  have hbare := (parameterOrders a hw E hex t ht).trans_le
    (localParameterBound hx hw a K L hK hL hp E d hk _ (specializes_refl _) n t hdt ht)
  have h : SubPair K S := ⟨hx.normal,hK,hx.realCartier _⟩
  have hle (P) : S P ≤ 1 := (hr P).elim (fun e => e.le.trans zero_le_one) Eq.le
  obtain ⟨z,hz,hz0⟩ := ((sncSubLC K S h hs).mpr hle).2 W hw a E
  have hdisc : LogDiscrepancy a K S E (1 + L E - (d + (u : ℝ))) :=
    ⟨L,hL,hp,by rw [sub_sub_cancel]; exact coeffAdd hk hu⟩
  have hn : 0 ≤ 1 + L E - (d + (u : ℝ)) := (discUnique h hw hdisc hz).symm ▸ hz0
  obtain ⟨c,hc,hc'⟩ := smallerThanReduced B S hr hb
  have hnn : 0 ≤ K + c • S + (-1:ℝ) • (K+B) := by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_nonneg]
    exact add_le_add le_rfl hc'
  have he := ((hk.add_smul hu c).add_smul hb' (-1)).nonneg hx.normal hnn
  have hu0 := hu.nonneg hx.normal (fun P => (hr P).elim Eq.ge (fun e => zero_le_one.trans e.ge))
  have hlt : 1 + L E - (d + (u : ℝ)) < 1 := by
    rcases hu0.eq_or_lt with h0 | hpos
    · rw [← h0,mul_zero] at he
      linarith
    linarith [mul_lt_of_lt_one_left hpos hc]
  obtain ⟨_,_,_,_,hL'⟩ := hL
  obtain ⟨q,hq,_⟩ := hL' E
  have hzero : 1 + L E - (d + (u : ℝ)) = 0 := by
    rw [hq] at hn hlt ⊢
    have hn' : 0 ≤ 1 + q - (d + u) := by exact_mod_cast hn
    have hl' : 1 + q - (d + u) < 1 := by exact_mod_cast hlt
    exact_mod_cast (show 1 + q - (d + u) = 0 from by omega)
  rwa [hzero] at hdisc

end BCHM.Bounded
end
