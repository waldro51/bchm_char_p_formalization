module

public import BCHM.Types.Systems
import BCHM.Foundations
import BCHM.Session1.Normalize
import BCHM.Session1.PrincipalDegree
import BCHM.Session2.FoundationsDegree
import BCHM.Session3.Frames
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalCurveDegree
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-! The degree formula on the ordinary generic fibre uses residue degrees,
including the inseparable degrees of the horizontal primes. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
open Foundations Stacks.Chow

variable {k : Type u} [Field k] {X Z : Variety k}

private theorem positiveDegree (hd : topologicalKrullDim X.S = 1) (P : Prime X) :
    0 < X.toSpec.residueDegree P.val := by
  have hd' : Order.KrullDimLE 1 X.S := by
    rw [Order.krullDimLE_iff, ← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S)), Nat.cast_one]
    exact hd.le
  have hm := Order.isMin_of_le_coheight_of_krullDimLE (n := 1) (x := P.val)
    (by rw [Nat.cast_one, P.property])
  have hc : IsClosed ({P.val} : Set X.S) := by
    apply isClosed_of_closure_subset
    intro y hy
    have he : P.val ⤳ y := specializes_iff_mem_closure.mpr hy
    exact (Specializes.antisymm (show y ⤳ P.val from hm he) he).eq
  have := X.locallyFiniteType
  let := Algebra.compHom (X.S.residueField P.val)
    ((X.S.Γevaluation P.val).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom)
  have := Session1.residueFinite X P.val hc
  rw [Scheme.Hom.residueDegree_eq_finrank]
  exact Module.finrank_pos

private theorem principalTotal (hx : IsNormal X.S) (hd : topologicalKrullDim X.S = 1)
    (hp : IsHProjective X.toSpec) {G : Divisor X} {f : X.F}
    (h : Principal G f) : weighted X G = 0 := by
  let : X.S.Over (Spec (.of k)) := ⟨X.toSpec⟩
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have : IsVariety k X.toSpec := IsVariety.mk
  have : IsCurve k (X.S ↘ Spec (.of k)) := (isCurve_iff k X.toSpec).mpr ⟨inferInstance, hd⟩
  have : IsProper (X.S ↘ Spec (.of k)) := isProper_of_isProjectiveMorphism X.toSpec hp
  have hz : principalDivisorDegree X.toSpec f = 0 :=
    principalDivisorDegree_eq_zero_of_isNormal k X.S f h.1
  unfold principalDivisorDegree at hz
  have hs : Function.support (fun x : X.S =>
      X.S.ord f x * (X.toSpec.residueDegree x : ℤ)) ⊆
      ↑(G.support.image Subtype.val) := by
    intro x hx
    have hn : X.S.ord f x ≠ 0 := fun he => hx (by simp [he])
    have hc : Order.coheight x = 1 := by
      by_contra hh
      exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hh f)
    refine Finset.mem_image.mpr ⟨⟨x,hc⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [h.2]
    exact_mod_cast hn
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image Subtype.val_injective.injOn] at hz
  rw [weighted_eq, Finsupp.sum]
  simp_rw [h.2, ord]
  exact_mod_cast hz

theorem horizontalPrimes (π : X.S ⟶ Z.S) {V : Variety Z.F} (p : V.S ⟶ X.S)
    [IsDominant p] [IsPreimmersion p]
    (hs : IsPullback p V.toSpec π (Z.S.fromSpecStalk (genericPoint Z.S))) :
    ∃ j : Prime V → Prime X, Function.Injective j ∧
      (∀ Q, (j Q).val = p Q.val) ∧ (∀ R, R ∈ Set.range j ↔ Horizontal π R) := by
  let j : Prime V → Prime X := fun Q => ⟨p Q.val,
    (coheight_eq_of_isDominant_of_isPreimmersion p Q.val).trans Q.property⟩
  refine ⟨j, fun _ _ e => Subtype.ext (p.isEmbedding.injective (congrArg Subtype.val e)),
    fun _ => rfl, fun R => ⟨?_, ?_⟩⟩
  · rintro ⟨Q,rfl⟩
    change π (p Q.val) = genericPoint Z.S
    rw [← Scheme.Hom.comp_apply, hs.w, Scheme.Hom.comp_apply]
    exact (congrArg (Z.S.fromSpecStalk (genericPoint Z.S))
      (Subsingleton.elim (α := PrimeSpectrum Z.S.functionField)
        _ (IsLocalRing.closedPoint Z.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
  · intro hr
    obtain ⟨x,hx,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
      (genericPoint Z.S) R.val hr
    have e : p (hs.isoPullback.inv x) = R.val := by
      rw [← Scheme.Hom.comp_apply, hs.isoPullback_inv_fst]
      exact hx
    exact ⟨⟨hs.isoPullback.inv x, by rw [← coheight_eq_of_isDominant_of_isPreimmersion p,
      show p.base (hs.isoPullback.inv x) = R.val from e, R.property]⟩, Subtype.ext e⟩

set_option maxHeartbeats 600000 in
private theorem weightedTwist (π : X.S ⟶ Z.S) {V : Variety Z.F} (p : V.S ⟶ X.S)
    [IsDominant p] [IsPreimmersion p]
    (hn : IsNormal V.S) (hd : topologicalKrullDim V.S = 1) (hv : IsHProjective V.toSpec)
    (j : Prime V → Prime X) (hj : ∀ Q, (j Q).val = p Q.val)
    (hor : ∀ R, R ∈ Set.range j ↔ Horizontal π R) (K B : Divisor X)
    (ht : QRel π (K + B) 0) (D H : Divisor V)
    (hD : ∀ Q, D Q = K (j Q)) (hH : ∀ Q, H Q = B (j Q)) :
    Foundations.curveDegree D + weighted V H = 0 := by
  obtain ⟨m,hm,_,I,U,s,hcov,he,_⟩ := ht
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp
    (show genericPoint Z.S ∈ iSup U by rw [hcov]; trivial)
  have hpr : Principal (m • (D + H)) (dominantFunctionFieldMap p (s i)) := by
    refine ⟨(map_ne_zero_iff _ (dominantFunctionFieldMap p).injective).mpr (he i).1,
      fun Q => ?_⟩
    have hh := (hor (j Q)).mp ⟨Q,rfl⟩
    have hz := (he i).2 (j Q) (show π (j Q).val ∈ U i by rw [show π (j Q).val = genericPoint Z.S from hh]; exact hi)
    rw [sub_zero, Finsupp.smul_apply, Finsupp.add_apply] at hz
    rw [Finsupp.smul_apply, Finsupp.add_apply, hD, hH, hz, ord, ord, hj]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isPreimmersion p (s i) Q.val).symm
  have eq : Foundations.curveDegree D = weighted V D := by
    rw [weighted_eq]
    unfold Foundations.curveDegree
    refine Finsupp.sum_congr ?_
    intro Q _
    rw [show V.toSpec.residueDegree Q.val = pointDegree Q from specDegree Q]
  rw [eq, ← map_add]
  have h := principalTotal hn hd hv hpr
  rw [map_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hm.ne')

set_option maxHeartbeats 1200000 in
theorem genericCurveWeights [IsAlgClosed k] (π : X.S ⟶ Z.S) (hf : Contraction π)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + 1)
    (K B : Divisor X) (hc : Completion π K B) (P : Prime X)
    (hp : Horizontal π P) (hb : 0 < B P) :
    ∃ w : Prime X → ℕ, (∀ Q ∈ B.support, 0 < w Q ↔ Horizontal π Q) ∧
      ∑ Q ∈ B.support, (w Q : ℝ) * B Q = 2 := by
  have hx := hc.2.1.2.1.1
  obtain ⟨V,p,hn,hv,hs,_,hgen⟩ := Session1.ordinary_fibre hx hf
  have hdV : topologicalKrullDim V.S = 1 := by
    have h := (Session1.ordinary_dimension hf).symm.trans hd
    rw [← hs.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq] at h
    obtain ⟨d, ed⟩ : ∃ d : ℕ, topologicalKrullDim V.S = d := ⟨_, V.genericDimension.2⟩
    obtain ⟨e, ee⟩ : ∃ e : ℕ, topologicalKrullDim Z.S = e := ⟨_, Z.genericDimension.2⟩
    rw [ed, ee] at h
    have hde : d + e = e + 1 := by exact_mod_cast h
    rw [ed, show d = 1 by omega, Nat.cast_one]
  let G : GenericCurve π := ⟨V,p,hs,hdV,hn,hv⟩
  obtain ⟨h0,D,htr,hD⟩ := localizeDualizing hx hf G K hc.2.1.2.1.2.1
  have hdeg := (canonicalLowerBound hn hv hdV h0 D hD).1
  have : IsDominant p := ((tfae_isDominant_of_isIntegral p).out 1 2).mpr hgen
  have : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  obtain ⟨j,hj,he,hor⟩ := horizontalPrimes π p hs
  let H : Divisor V := Finsupp.comapDomain j B hj.injOn
  have htw := weightedTwist π p hn hdV hv j he hor K B hc.2.2 D H
    (fun Q => htr Q (j Q) (he Q).symm) (fun _ => rfl)
  let w : Prime X → ℕ := Function.extend j (fun Q => V.toSpec.residueDegree Q.val) (fun _ => 0)
  have hw (Q : Prime X) : 0 < w Q ↔ Horizontal π Q := by
    rw [← hor]
    by_cases h : Q ∈ Set.range j
    · obtain ⟨R,rfl⟩ := h
      exact iff_of_true (by unfold w; rw [hj.extend_apply]; exact positiveDegree hdV R)
        ⟨R,rfl⟩
    · simp [w, Function.extend_apply' _ _ _ h, h]
  refine ⟨w, fun Q _ => hw Q, ?_⟩
  have hsum : ∑ Q ∈ B.support, (w Q : ℝ) * B Q = weighted V H := by
    rw [weighted_eq, Finsupp.sum,
      ← Finset.sum_preimage j B.support hj.injOn (fun Q => (w Q : ℝ) * B Q)
        (fun Q _ hQ => by rw [show w Q = 0 from Function.extend_apply' _ _ _ hQ]; simp)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (w (j Q) : ℝ) * B (j Q) = B (j Q) * V.toSpec.residueDegree Q.val
    unfold w
    rw [hj.extend_apply, mul_comm]
  have hpos : 0 < weighted V H := by
    rw [← hsum]
    refine Finset.sum_pos' (fun Q _ => mul_nonneg (Nat.cast_nonneg _) (hc.2.1.1 Q)) ?_
    exact ⟨P, Finsupp.mem_support_iff.mpr hb.ne', mul_pos (by exact_mod_cast (hw P).mpr hp) hb⟩
  have hz : hZero D = 0 := by
    by_contra h
    have h1 : (1 : ℝ) ≤ hZero D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith
  rw [hz, Nat.cast_zero] at hdeg
  rw [hsum]
  linarith

set_option maxHeartbeats 900000 in
/-- Linear degree on horizontal Weil classes, obtained by localization at
the generic point of the base. -/
theorem horizontalDegree [IsAlgClosed k] (π : X.S ⟶ Z.S) (hf : Contraction π)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + 1)
    (hx : IsNormal X.S) {K : Divisor X} (hk : IsCanonical K) :
    ∃ w : Divisor X →ₗ[ℝ] ℝ, -2 ≤ w K ∧
      (∀ A B, QRel π A B → w A = w B) ∧
      (∀ A, 0 ≤ A → 0 ≤ w A) ∧
      (∀ A, 0 ≤ A → ∀ P, Horizontal π P → 0 < A P → 0 < w A) ∧
      ∀ A : Divisor X, (∀ P, Horizontal π P → ∃ z : ℤ, A P = z) → ∃ z : ℤ, w A = z := by
  obtain ⟨V,p,hn,hv,hs,_,hgen⟩ := Session1.ordinary_fibre hx hf
  have hdV : topologicalKrullDim V.S = 1 := by
    have h := (Session1.ordinary_dimension hf).symm.trans hd
    rw [← hs.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq] at h
    obtain ⟨d, ed⟩ : ∃ d : ℕ, topologicalKrullDim V.S = d := ⟨_, V.genericDimension.2⟩
    obtain ⟨e, ee⟩ : ∃ e : ℕ, topologicalKrullDim Z.S = e := ⟨_, Z.genericDimension.2⟩
    rw [ed, ee] at h
    have hde : d + e = e + 1 := by exact_mod_cast h
    rw [ed, show d = 1 by omega, Nat.cast_one]
  let G : GenericCurve π := ⟨V,p,hs,hdV,hn,hv⟩
  obtain ⟨h0,D,htr,hD⟩ := localizeDualizing hx hf G K hk
  have hdeg := (canonicalLowerBound hn hv hdV h0 D hD).1
  have : IsDominant p := ((tfae_isDominant_of_isIntegral p).out 1 2).mpr hgen
  have : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  obtain ⟨j,hj,he,hor⟩ := horizontalPrimes π p hs
  let m : Divisor X →ₗ[ℝ] Divisor V :=
    { toFun := fun D => Finsupp.comapDomain j D hj.injOn
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let w := (weighted V).comp m
  have hval (A : Divisor X) : w A = Foundations.curveDegree (m A) := by
    change weighted V (m A) = _
    rw [weighted_eq]
    unfold Foundations.curveDegree
    refine Finsupp.sum_congr ?_
    intro Q _
    rw [show V.toSpec.residueDegree Q.val = pointDegree Q from specDegree Q]
  have hsum (A : Divisor X) :
      w A = ∑ Q ∈ (m A).support, A (j Q) * V.toSpec.residueDegree Q.val := by
    change weighted V (m A) = _
    rw [weighted_eq]
    rfl
  have hnn (A : Divisor X) (ha : 0 ≤ A) (Q : Prime V) :
      0 ≤ A (j Q) * V.toSpec.residueDegree Q.val :=
    mul_nonneg (ha _) (Nat.cast_nonneg _)
  refine ⟨w,?_,?_,fun A ha => by rw [hsum]; exact Finset.sum_nonneg (fun i _ => hnn A ha i),
    ?_,?_⟩
  · have eq : m K = D := by ext Q; exact (htr Q (j Q) (he Q).symm).symm
    rw [hval,eq]
    linarith [Nat.cast_nonneg (α := ℝ) (hZero D)]
  · intro A B h
    have ht : QRel π (A-B+0) 0 := by simpa [QRel] using h
    have htw := weightedTwist π p hn hdV hv j he hor _ _ ht (m (A-B)) 0
      (fun _ => rfl) (fun _ => rfl)
    rw [map_zero,add_zero,← hval,map_sub] at htw
    exact sub_eq_zero.mp htw
  · intro A ha P hP hpos
    obtain ⟨Q,rfl⟩ := (hor P).mpr hP
    rw [hsum]
    exact Finset.sum_pos' (fun i _ => hnn A ha i)
      ⟨Q,Finsupp.mem_support_iff.mpr hpos.ne',
        mul_pos hpos (Nat.cast_pos.mpr (positiveDegree hdV Q))⟩
  intro A ha
  choose z hz using fun Q => ha (j Q) ((hor _).mp ⟨Q,rfl⟩)
  refine ⟨∑ Q ∈ (m A).support, z Q * (V.toSpec.residueDegree Q.val : ℤ),?_⟩
  simp only [hsum,hz,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

end BCHM.Bounded
end
