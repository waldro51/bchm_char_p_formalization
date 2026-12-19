module

import BCHM.Session4.DirGeneric
import BCHM.Session4.DirAvoid
import BCHM.Session4.DirSafe
import BCHM.Session4.Perturb
import Mathlib.Tactic.Linarith
import BCHM.Session4.StageRestrict
public import BCHM.Session4.DirCuts
import all BCHM.Adjunction
import BCHM.Session2.AdjunctionIndex
import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel

/-! The unit-cut argument can also use normalized adjunction to lc pairs
whose floors need not be rational Cartier. This formulation passes one
rational Cartier divisor at a time, retaining its support and the open
containing all places of discrepancy zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X}

def Label (B H : Divisor X) : Prop :=
  QCartier H ∧ 0 ≤ H ∧ H ≤ B ∧ ∀ P, H P ≠ 0 → B P = 1

def ContainsZero (K B : Divisor X) (U : X.S.Opens) : Prop :=
  ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X) (E : Prime W),
    LogDiscrepancy a K B E 0 → a.f E.val ∈ U

def LabelAdjunction (k : Type u) [Field k] : Prop :=
  ∀ {X : Variety k} {K B : Divisor X}, LC K B → ∀ (V : X.S.Opens),
    genericPoint X.S ∈ V → ContainsZero K B V → ∀ P : Prime X, B P = 1 →
      ∃ (Y : Variety k) (f : Y.S ⟶ X.S) (L G : Divisor Y),
        Set.range f = P.locus ∧ LC L G ∧ f (genericPoint Y.S) ∈ V ∧
        ContainsZero L G (f ⁻¹ᵁ V) ∧
        ∀ D, Label B D → D P = 0 → ∃ F, Label G F ∧ support F = f ⁻¹' support D

/-- The fractional restriction inequality with the negative label as
twisting divisor makes the new coefficient at least the ceiling of the cut. -/
theorem unit_of_fraction_bound {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (h : -a - (⌊-a⌋ : ℝ) ≤ b-a) : b = 1 ∧ a ≤ 1 := by
  have hlt : ⌊-a⌋ < 0 := Int.floor_lt.mpr (by rw [Int.cast_zero]; linarith)
  have hle : (⌊-a⌋ : ℝ) ≤ -1 := by exact_mod_cast (show ⌊-a⌋ ≤ -1 by omega)
  constructor
  · linarith
  · linarith [Int.floor_le (-a)]

private theorem lift_labels (hadj : LabelAdjunction k) (n : ℕ) :
    ∀ {X : Variety k} {K B : Divisor X}, LC K B → ∀ V : X.S.Opens,
      genericPoint X.S ∈ V → ContainsZero K B V →
      ∀ (J : Finset (Divisor X)) (x : X.S), J.card ≤ n →
      (∀ A ∈ J, Label B A ∧ x ∈ support A) →
      ∃ z : X.S, z ⤳ x ∧ z ∈ V ∧ ∀ A ∈ J, z ∈ support A := by
  induction n with
  | zero =>
    intro X K B h V hv hz J x hcard _
    have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨_,genericPoint_specializes x,hv,by simp [he]⟩
  | succ n ih =>
    intro X K B h V hv hz J x hcard hx
    rcases J.eq_empty_or_nonempty with hJ | ⟨A,hA⟩
    · exact ⟨_,genericPoint_specializes x,hv,by simp [hJ]⟩
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hx A hA).2
    have h1 := (hx A hA).1.2.2.2 P (Finsupp.mem_support_iff.mp hP)
    obtain ⟨Y,f,L,G,hf,hg,hv',hz',hrestrict⟩ := hadj h V hv hz P h1
    obtain ⟨y,hy⟩ := hf.symm.subset hxP
    let I := J.filter (fun R => R P = 0)
    have chooseM (R : I) : ∃ F, Label G F ∧ support F = f ⁻¹' support R.val := by
      obtain ⟨hR,hz⟩ := Finset.mem_filter.mp R.property
      exact hrestrict _ (hx _ hR).1 hz
    choose F hF using chooseM
    have hcard' : (Finset.univ.image F).card ≤ n := by
      have hlt : I ⊂ J := ⟨Finset.filter_subset _ _,fun hsub =>
        Finsupp.mem_support_iff.mp hP (Finset.mem_filter.mp (hsub hA)).2⟩
      have hlt' := Finset.card_lt_card hlt
      have hle : (Finset.univ.image F).card ≤ I.card := by
        simpa using Finset.card_image_le (s := Finset.univ) (f := F)
      omega
    obtain ⟨z,hzy,hzv,hzF⟩ := ih hg _ hv' hz' _ y hcard' (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      refine ⟨(hF R).1,?_⟩
      rw [(hF R).2,Set.mem_preimage,hy]
      exact (hx R.val (Finset.mem_filter.mp R.property).1).2)
    refine ⟨f z,(hzy.map f.continuous).trans (specializes_of_eq hy),hzv,fun R hR => ?_⟩
    by_cases hzero : R P = 0
    · let R' : I := ⟨R,Finset.mem_filter.mpr ⟨hR,hzero⟩⟩
      exact (hF R').2.subset (hzF (F R') (Finset.mem_image.mpr ⟨R',Finset.mem_univ _,rfl⟩))
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hzero,hf.subset (Set.mem_range_self _)⟩

variable [IsAlgClosed k]

theorem generic_snc_of_label_adjunction (hadj : LabelAdjunction k) (hf : QFactorial X)
    (h : Dlt K B) (x : X.S) (hx : Stratum B (closure {x})) : SNCAt B x := by
  obtain ⟨V,hV,hzero⟩ := h.2
  obtain ⟨J,⟨R,hR⟩,hu,hmax⟩ := stratum_point.mp hx
  have hv : genericPoint X.S ∈ V := by
    apply (genericPoint_specializes R.val).mem_open V.isOpen
    apply hzero X h.1.2.1.1 (Modification.identity X) R
    obtain ⟨D,hD,_,hD'⟩ := pullbackExists h.1.2.1.1 h.1.2.1.1 (Modification.identity X)
      _ h.1.2.1.2.2
    refine ⟨K,h.1.2.1.2.1,fun P Q he => congrArg K (Subtype.ext he),?_⟩
    rw [show 1 + K R - 0 = D R by rw [hD' R R rfl,Finsupp.add_apply,(hu R hR).1]; ring]
    exact hD R
  have hlabel (P : Prime X) (hP : P ∈ J) : Label B P.divisor := by
    refine ⟨hf _ ?_,?_,?_,?_⟩
    · intro E
      by_cases he : P = E
      · exact ⟨1,by simp [Prime.divisor,he]⟩
      exact ⟨0,by simp [Prime.divisor,he]⟩
    · intro E
      simp only [Prime.divisor,Finsupp.single_apply,Finsupp.zero_apply]
      split_ifs <;> norm_num
    · intro E
      by_cases hpe : P = E
      · subst E
        simp [Prime.divisor,(hu P hP).1]
      simpa [Prime.divisor,hpe] using h.1.1 E
    intro E he
    by_cases hpe : P = E
    · exact hpe ▸ (hu P hP).1
    exact (he (by simp [Prime.divisor,hpe])).elim
  have he (P : Prime X) : support P.divisor = P.locus := by simp [support,Prime.divisor]
  obtain ⟨z,hzx,hzv,hz⟩ := lift_labels hadj _ h.1 V hv hzero (J.image Prime.divisor) x le_rfl (by
    rintro _ hA
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hlabel P hP,(he P).symm.subset (hu P hP).2⟩)
  have hxz := hmax z hzx (fun P hP => (he P).subset (hz _ (Finset.mem_image_of_mem _ hP)))
  exact hxz ▸ hV z hzv

end BCHM.Directed
end

/-! Applying adjunction with the twisting divisor equal to the negative
of a label. The successive normalized pairs need not be factorial. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4
variable {k : Type u} [Field k] {X Y : Variety k} {K B : Divisor X}

theorem proper_label (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (P : Prime X) (hf : f (genericPoint Y.S) = P.val)
    (D : Divisor X) (hD : QCartier D) (he : 0 ≤ D) (hz : D P = 0) :
    ∃ G, QCartier G ∧ 0 ≤ G ∧ ProperRestriction f D G ∧ support G = f ⁻¹' support D := by
  obtain ⟨m,hm,hM⟩ := hD
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsup : support (m • D) = support D := by
    have h : (m • D).support = D.support := by
      ext E
      simp [Finsupp.mem_support_iff,hn]
    unfold support
    rw [h]
  have hη : f (genericPoint Y.S) ∉ support (m • D) := by
    rw [hsup,hf]
    intro hm'
    obtain ⟨T,hT,ht⟩ := Set.mem_iUnion₂.mp hm'
    have hle : P.val ≤ T.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr ht)
    have heq : P = T := by
      apply Subtype.ext
      by_contra h'
      have ht' : P.val < T.val := lt_of_le_not_ge hle (fun hh =>
        h' ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp hle)).eq)
      have hlt := Order.coheight_add_one_le ht'
      rw [P.property,T.property] at hlt
      norm_num at hlt
    exact Finsupp.mem_support_iff.mp hT (heq ▸ hz)
  obtain ⟨G,hg,hprop,he',hs⟩ := BPF.properEffectiveCartier hy hx hM
    (nsmul_nonneg he m) hη
  refine ⟨(m : ℝ)⁻¹ • G,⟨m,hm,?_⟩,smul_nonneg (by positivity) he',?_,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn]
    exact hg.2.1
  · obtain ⟨r,c,A,hA,hM,hf⟩ := hprop
    refine ⟨r,fun i => (m : ℝ)⁻¹ * c i,A,hA,?_,fun Q => ?_⟩
    · simp only [mul_smul,← Finset.smul_sum,← hM,← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ hn]
    · obtain ⟨a,b,h,hb⟩ := hf Q
      refine ⟨a,b,h,?_⟩
      rw [Finsupp.smul_apply,smul_eq_mul,hb,Finset.mul_sum]
      simp only [mul_assoc]
  rw [hsup] at hs
  rw [← hs]
  have h : ((m : ℝ)⁻¹ • G).support = G.support := by
    ext E
    simp [Finsupp.mem_support_iff,hn]
  unfold support
  rw [h]

def BranchRestriction (k : Type u) [Field k] : Prop :=
  ∀ {X : Variety k} {P : Prime X} {K B : Divisor X},
    LC K (P.divisor+B) → B P = 0 → 0 ≤ B → ∀ V : X.S.Opens,
    genericPoint X.S ∈ V → ContainsZero K (P.divisor+B) V →
    ∀ N : PrimeNormalization P,
      ∃ L Θ, LC L Θ ∧ ContainsZero L Θ (N.ν ⁻¹ᵁ V) ∧
        ∀ D G, QCartier D → D P = 0 → ProperRestriction N.ν D G →
          (∀ R, -D R - (⌊-D R⌋ : ℝ) ≤ B R - D R) →
          ∀ Q, -G Q - (⌊-G Q⌋ : ℝ) ≤ Θ Q - G Q

theorem labels_of_branch [IsAlgClosed k] (hadj : BranchRestriction k) : LabelAdjunction k := by
  intro X K B h V hv hz P hP
  obtain ⟨N,hN⟩ := reducedPrime P
  have hmem : P.val ∈ V := by
    apply hz X h.2.1.1 (Modification.identity X) P
    obtain ⟨D,hD,_,hd⟩ := pullbackExists h.2.1.1 h.2.1.1 (Modification.identity X) _ h.2.1.2.2
    refine ⟨K,h.2.1.2.1,fun R S he => congrArg K (Subtype.ext he),?_⟩
    rw [show 1 + K P - 0 = D P by rw [hd P P rfl,Finsupp.add_apply,hP]; ring]
    exact hD P
  let A := B-P.divisor
  have ha : A P = 0 := by simp [A,hP,Prime.divisor]
  have he : P.divisor+A = B := by unfold A; abel
  have hle : 0 ≤ A := by
    intro R
    by_cases hr : P = R
    · subst R; exact ha.ge
    simpa [A,Prime.divisor,hr] using h.1 R
  obtain ⟨L,Θ,hL,hz',hfrac⟩ := hadj (he.symm ▸ h) ha hle V hv (by rwa [he]) N
  refine ⟨N.T,N.ν,L,Θ,hN,hL,by rw [N.data.2.1]; exact hmem,hz',?_⟩
  intro D hD hDP
  obtain ⟨G,hG,hpos,hres,hs⟩ := proper_label h.2.1.1 N.normal N.ν P N.data.2.1 D hD.1 hD.2.1 hDP
  have hb (R) : -D R - (⌊-D R⌋ : ℝ) ≤ A R - D R := by
    by_cases hR : D R = 0
    · simpa [hR] using hle R
    have hR' : P ≠ R := fun he => hR (he ▸ hDP)
    have hB := hD.2.2.2 R hR
    have hAR : A R = 1 := by simp [A,hB,Prime.divisor,hR']
    have hDR : D R ≤ B R := hD.2.2.1 R
    have he' : (-1:ℤ) ≤ ⌊-D R⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have he'' : (-1:ℝ) ≤ (⌊-D R⌋ : ℝ) := by exact_mod_cast he'
    linarith
  have hunit (Q) (hQ : G Q ≠ 0) : Θ Q = 1 ∧ G Q ≤ 1 :=
    unit_of_fraction_bound (lt_of_le_of_ne (hpos Q) hQ.symm) (coeff_le_one hL Q)
      (hfrac D G hD.1 hDP hres hb Q)
  refine ⟨G,⟨hG,hpos,?_,fun Q hQ => (hunit Q hQ).1⟩,hs⟩
  intro Q
  by_cases hQ : G Q = 0
  · rw [hQ]
    exact hL.1 Q
  exact (hunit Q hQ).2.trans_eq (hunit Q hQ).1.symm

end BCHM.Directed
end

/-! No lower bound on the positive characteristic is needed in the
upper discrepancy and fractional restriction estimates. We record the
construction of the frames and adjoint without a dimension hypothesis. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [ch : CharP k p]
  {X : Variety k} {P : Prime X}
attribute [local instance] Variety.scalars

private theorem branch_frame (K : Divisor X)
    (hx : IsNormal X.S) (hk : IsCanonical K) (N : PrimeNormalization P) :
    ∃ K' L, LinEq K' K ∧ ResiduePair N K' L ∧ IsCanonical L := by
  obtain ⟨ho, hP, hf⟩ := N.data
  obtain ⟨_, hd'⟩ := N.T.differentialDimension
  let d := Module.finrank N.T.F (KaehlerDifferential k N.T.F)
  obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : N.T.F => x)
    (KaehlerDifferential.span_range_derivation k N.T.F) (N.T.topLine d hd')
  choose a ha using fun i => hf (s i)
  let t (i : Fin d) := algebraMap (X.S.presheaf.stalk (N.ν (genericPoint N.T.S)))
    X.S.functionField (a i)
  have ht (i) : RestrictsFunction N.ν (t i) (s i) := ⟨_,rfl,ha i⟩
  have := primeStalkDVR hx P
  obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let e := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField b
  have he : ord P e = 1 := Scheme.ord_algebraMap_irreducible hb
  obtain ⟨hX, hw, _⟩ := Adjunction.residueFrameOrder N.ν ho hf P hP hx s hd' hs e he t ht
  have hw' : (1 / e : X.F) • Adjunction.wedge X (Fin.cons e t) ≠ 0 :=
    smul_ne_zero (div_ne_zero one_ne_zero (Scheme.algebraMap_functionField_ne_zero hb.ne_zero)) hw
  have hs' : (1 : N.T.F) • Adjunction.wedge N.T s ≠ 0 := by simpa using hs
  obtain ⟨K', hK'⟩ := canonicalFromFrame hx hX _ hw'
  obtain ⟨L, hL⟩ := canonicalFromFrame N.normal hd' _ hs'
  exact ⟨K',L, canonicalRatio K' K ⟨_,hX,_,hw',hK'⟩ hk,
    ⟨d,e,1,1,t,s,he, ⟨1,map_one _,map_one (N.ν.stalkMap _).hom⟩, one_ne_zero,ht,
      ⟨hX,hw',hK'⟩,⟨hd',hs',hL⟩⟩, ⟨d,hd',_,hs',hL⟩⟩

include ch in
private theorem branch_adjoint (K B : Divisor X)
    (h : LC K (P.divisor+B)) (hb : B P = 0) (N : PrimeNormalization P)
    (K' : Divisor X) (L : Divisor N.T) (hl : LinEq K' K) (hr : ResiduePair N K' L) :
    ∃ Θ : Divisor N.T, ProperRestriction N.ν (K'+P.divisor+B) (L+Θ) := by
  have hx := h.2.1.1
  have hP := N.data.2.1
  have hzero := adjointOrder hx B hb N K' L hr
  obtain ⟨z, hz⟩ := hl
  have hc := Session1.realAdd (Session1.realCartier (Adjunction.principalCartier hz)) h.2.1.2.2
  rw [← add_assoc, sub_add_cancel, ← add_assoc] at hc
  obtain ⟨G,hG⟩ := Adjunction.properReal hx hP _ hc hzero
  refine ⟨G-L, ?_⟩
  rw [add_sub_cancel]
  exact hG

theorem positive_branch (hp : p.Prime) : BranchRestriction k := by
  letI : Fact p.Prime := ⟨hp⟩
  intro X P K B h hb he V hv hz N
  have hx := h.2.1.1
  obtain ⟨K',L,hl,hr,_⟩ := branch_frame K hx h.2.1.2.1 N
  obtain ⟨Θ,hΘ⟩ := branch_adjoint K B h hb N K' L hl hr
  have hdiff : IsDifferent N K B L Θ := ⟨hb,K',hl,hr,hΘ⟩
  obtain ⟨hc,hcent⟩ := differentCentres hp K B h N L Θ hdiff V hv hz
  refine ⟨L,Θ,⟨?_,hc⟩,hcent,?_⟩
  · intro Q
    obtain ⟨_,F,G,hres,_,_,hrest⟩ := differentFrame N hx hdiff Q
    exact Adjunction.passedZero p N.comparison hx F G hres Q B Θ hrest he
  intro D H hD hd hR hf Q
  obtain ⟨_,F,G,hres,_,_,hrest⟩ := differentFrame N hx hdiff Q
  have hq : QCartier (-D) := by
    obtain ⟨d,hd,hc'⟩ := hD
    exact ⟨d,hd,by rw [smul_neg]; exact cartier_neg hc'⟩
  have hn : (-D) P = 0 := by rw [Finsupp.neg_apply,hd,neg_zero]
  obtain ⟨T,hT,_⟩ := Comparison.restrictionExists hx N.comparison hq hn
  have hTH : T = -H := by
    have hzero := Adjunction.properSub hR hR
    rw [sub_self,sub_self] at hzero
    refine Adjunction.properUnique hx (rationalProper hT) ?_
    change ProperRestriction N.ν (-D) (-H)
    simpa only [zero_sub] using Adjunction.properSub hzero hR
  subst T
  have hs : Adjunction.LocalRestriction N.comparison (N.ν Q.val)
      (F.K+P.divisor+(B-D)) (G.K+(Θ-H)) := by
    obtain ⟨_,c,A,_,hA,hG⟩ := hR
    rw [← add_sub_assoc,← add_sub_assoc]
    exact hrest.sub (Adjunction.LocalRestriction.ofReal N.comparison hx Q A c hA hG)
  have hf' : Comparison.FractionBound (-D) (B-D) := by
    intro R
    simpa only [Finsupp.neg_apply,Finsupp.sub_apply] using hf R
  simpa only [Finsupp.neg_apply,Finsupp.sub_apply] using
    Adjunction.fractionBound p N.comparison hx F G hres Q
      (Adjunction.codimensionOfPrime N.comparison F G Q).1 (B-D) (-D) (Θ-H) (-H) hs hf' hn hT

end BCHM.Directed
end
