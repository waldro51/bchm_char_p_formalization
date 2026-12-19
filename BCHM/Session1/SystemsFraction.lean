module

public import BCHM.Types.Systems
import BCHM.Session1.SystemsResolution
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session2.Sections
import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.AdjunctionRelation
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session2.AdjunctionFraction
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.ResolutionGraph
import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fractional bounds for integer linear combinations of marked adjoint
divisors on the normalization of a boundary component. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Branch
open BCHM.Comparison BCHM.Adjunction
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {D E : Divisor X} {G H : Divisor Y} {n : ℕ}
theorem normalData {P : Prime X} (N : PrimeNormalization P) :
    N.ν ≫ X.toSpec = N.T.toSpec ∧ N.ν (genericPoint N.T.S) = P.val ∧
      Function.Surjective (N.ν.stalkMap (genericPoint N.T.S)) := by
  have hi := N.closed
  refine ⟨by rw [PrimeNormalization.ν, Category.assoc, N.overK, N.n.projective.2], ?_, ?_⟩
  · have hmem : N.ν (genericPoint N.T.S) ∈ P.locus := by
      rw [← N.image]
      exact ⟨_,rfl⟩
    have hP : P.val ∈ Set.range N.i := by rw [N.image]; exact subset_closure rfl
    obtain ⟨x,hx⟩ := hP
    obtain ⟨y,hy⟩ := Resolution.surjective N.n x
    have h : N.ν (genericPoint N.T.S) ⤳ N.ν y :=
      (genericPoint_specializes y).map N.ν.continuous
    have he : N.ν y = P.val := (congrArg N.i hy).trans hx
    exact ((he ▸ h : N.ν (genericPoint N.T.S) ⤳ P.val).antisymm
      (specializes_iff_mem_closure.mpr hmem)).eq
  · rw [PrimeNormalization.ν, Scheme.Hom.stalkMap_comp]
    have := N.n.birational.isIso_stalkMap (genericPoint N.T.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso
      (N.n.f.stalkMap (genericPoint N.T.S))).surjective.comp
      (N.i.stalkMap_surjective (N.n.f (genericPoint N.T.S)))


private def normalize (N : PrimeNormalization P) : Normalization P N.T where
  ι := N.ν
  finite := by
    have := N.finite
    have := N.closed
    unfold PrimeNormalization.ν
    infer_instance
  normal := N.normal
  overK := (normalData N).1
  generic := (normalData N).2.1
  birational f := by
    obtain ⟨s,hs⟩ := (normalData N).2.2 f
    exact ⟨_,s,rfl,hs⟩

private theorem codimension (ν : Normalization P Y) (hx : topologicalKrullDim X.S = ↑(n+1 : ℕ))
    (hy : topologicalKrullDim Y.S = n) (E : Prime Y) :
    Order.coheight (ν.ι E.val) = 2 ∧ ν.ι E.val ∈ P.locus := by
  have := ν.finite
  have hs : P.val ⤳ ν.ι E.val := by
    rw [← ν.generic]
    exact (genericPoint_specializes _).map ν.ι.continuous
  have hne : ν.ι E.val ≠ P.val := by
    intro he
    let F := ν.ι ⁻¹' ({P.val} : Set X.S)
    have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
      (ν.ι.isDiscrete_preimage_singleton P.val)
    have ht : (⟨genericPoint Y.S, ν.generic⟩ : F) ⤳ ⟨E.val, he⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
    have heq : genericPoint Y.S = E.val := congrArg Subtype.val ht.eq
    have hmax : IsMax E.val := by
      rw [← heq]
      exact fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    have hc := Order.coheight_eq_zero.mpr hmax
    rw [E.property] at hc
    exact one_ne_zero hc
  refine ⟨le_antisymm ?_ ?_, specializes_iff_mem_closure.mp hs⟩
  · have hp : ProjectiveOver ν.ι := ⟨Resolution.finiteProjective _, ν.overK⟩
    have h := Session4.dimClosure hp 0
      (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (ν.ι.fiber y)) E.val
    rw [Nat.cast_zero, zero_add] at h
    let y := ν.ι E.val
    let c := topologicalKrullDim (closure ({y} : Set X.S))
    have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hx.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
    have hb : c ≠ ⊥ := fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨y, subset_closure (Set.mem_singleton _)⟩
    let m := (c.unbotD 0).toNat
    have he : c = (m : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
    have hh : (m : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ m + 2 := by
      rw [← he]
      unfold c
      rw [← Session4.dimensionAt X y, hx, Nat.cast_add, Nat.cast_one,
        ← hy, Session4.dimensionAt Y E.val, E.property, WithBot.coe_one, add_assoc,
        one_add_one_eq_two]
      exact add_le_add_left h _
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
      (show (m : ℕ∞) + Order.coheight y ≤ m + 2 by
        apply WithBot.coe_le_coe.mp
        simpa only [WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_ofNat] using hh)
  · have h := Order.coheight_add_one_le (show ν.ι E.val < P.val from
      lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hs, fun h =>
        hne (Specializes.antisymm (Scheme.le_iff_specializes.mp h) hs).eq⟩)
    simpa only [P.property, one_add_one_eq_two] using h


section Linear

variable {ν : Normalization P Y} {x : X.S}

private theorem localize (ν : Normalization P Y) (hx : IsNormal X.S) (Q : Prime Y)
    (hr : ProperRestriction ν.ι D G) : LocalRestriction ν (ν.ι Q.val) D G := by
  obtain ⟨r,c,A,_,e,h⟩ := hr
  exact LocalRestriction.ofReal ν hx Q A c e h

private theorem localInt (h : LocalRestriction ν x D G) (m : ℤ) :
    LocalRestriction ν x (m • D) (m • G) := by
  obtain ⟨r,c,t,s,hu,ht,hs⟩ := h
  refine ⟨r,fun i => m*c i,t,s,hu,?_,?_⟩
  · intro Q hQ
    simp only [Finsupp.smul_apply,zsmul_eq_mul,ht Q hQ,Finset.mul_sum,mul_assoc]
  intro Q hQ
  simp only [Finsupp.smul_apply,zsmul_eq_mul,hs Q hQ,Finset.mul_sum,mul_assoc]

private theorem localAdd (hd : LocalRestriction ν x D G) (he : LocalRestriction ν x E H) :
    LocalRestriction ν x (D+E) (G+H) := by
  simpa using hd.sub (localInt he (-1))

private theorem localCombination {R : Fin n → Divisor X} {S : Fin n → Divisor Y}
    (hd : LocalRestriction ν x D G) (hr : ∀ i, LocalRestriction ν x (R i) (S i))
    (m : ℤ) (z : Fin n → ℤ) :
    LocalRestriction ν x (m • D + ∑ i, z i • R i) (m • G + ∑ i, z i • S i) := by
  apply localAdd (localInt hd m)
  suffices h : ∀ s : Finset (Fin n),
      LocalRestriction ν x (∑ i ∈ s, z i • R i) (∑ i ∈ s, z i • S i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hd.sub hd
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact localAdd (localInt (hr i) _) ih

private theorem localValue (hx : IsNormal X.S) (Q : Prime Y)
    (hd : LocalRestriction ν (ν.ι Q.val) D G) (he : LocalRestriction ν (ν.ι Q.val) D H) :
    G Q = H Q := by
  obtain ⟨_,c,a,b,ha,hc,hg⟩ := hd
  obtain ⟨_,d,u,v,hu,hd',hh⟩ := he
  rw [hg Q rfl,hh Q rfl]
  exact Adjunction.compareOrder hx c d Q a b u v ha hu (fun R hR =>
    (hc R hR).symm.trans (hd' R hR))

private theorem localZero (hx : IsNormal X.S) (Q : Prime Y)
    (h : LocalRestriction ν (ν.ι Q.val) D G) : D P = 0 := by
  obtain ⟨_,c,a,b,ha,hc,_⟩ := h
  have hs : P.val ⤳ ν.ι Q.val := ν.generic ▸ (genericPoint_specializes _).map ν.ι.continuous
  rw [hc P hs]
  exact Finset.sum_eq_zero fun i _ => by
    rw [orderOfRestriction hx ν.generic (ha i).2.1 (ha i).2.2,Int.cast_zero,mul_zero]

theorem addQ (hd : QCartier D) (he : QCartier E) : QCartier (D+E) := by
  obtain ⟨m,hm,hd⟩ := hd
  obtain ⟨r,hr,he⟩ := he
  refine ⟨m*r,Nat.mul_pos hm hr,?_⟩
  rw [smul_add,mul_smul,smul_comm m r D,mul_smul]
  exact cartierAdd (cartierNat hd _) (cartierNat he _)

private theorem intQ (hd : QCartier D) (m : ℤ) : QCartier (m • D) := by
  simpa only [Rat.cast_intCast,Int.cast_smul_eq_zsmul] using rationalCartierScale hd (m : ℚ)

private theorem combinationQ {R : Fin n → Divisor X} (hd : QCartier D)
    (hr : ∀ i, QCartier (R i)) (m : ℤ) (z : Fin n → ℤ) :
    QCartier (m • D + ∑ i, z i • R i) :=
  addQ (intQ hd m) (rationalCartierSum fun i => intQ (hr i) (z i))

end Linear


set_option maxHeartbeats 900000 in
theorem simultaneous [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (N : PrimeNormalization P) {K B : Divisor X} {L Θ : Divisor N.T}
    {R : Fin n → Divisor X} {S : Fin n → Divisor N.T}
    (h : LC K B) (hK : QCartier (K+B)) (hP : B P = 1)
    (hd : IsDifferent N K (B-P.divisor) L Θ)
    (hr : ∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ R i P = 0 ∧ ProperRestriction N.ν (R i) (S i))
    (hf : Fractions B (K+B) R) : Fractions Θ (L+Θ) S := by
  let ν := normalize N
  have hx := h.2.1.1
  have : Fact p.Prime := ⟨hp⟩
  intro m z Q
  obtain ⟨_,K',⟨f,hf'⟩,hres,hrest⟩ := hd
  have hA := localize ν hx Q hrest
  rw [add_assoc,add_sub_cancel] at hA
  have hzero := localZero hx Q hA
  have hk' : K' P = -1 := by
    rw [Finsupp.add_apply,hP] at hzero
    linarith
  have hq : QCartier (K'+B) := by
    have hc : QCartier (K'-K) := ⟨1,one_pos,by rw [one_smul]; exact principalCartier hf'⟩
    have he := addQ hc hK
    rwa [← add_assoc,sub_add_cancel] at he
  let D := m • (K'+B) + ∑ i, z i • R i
  let G := m • (L+Θ) + ∑ i, z i • S i
  have hQD : QCartier D := combinationQ hq (fun i => (hr i).2.1) m z
  have hres' : LocalRestriction ν (ν.ι Q.val) D G :=
    localCombination hA (fun i => localize ν hx Q (hr i).2.2.2) m z
  have hDP : D P = 0 := localZero hx Q hres'
  have hfrac : FractionBound D (B-P.divisor) := by
    intro A
    change Int.fract (D A) ≤ _
    by_cases hAP : P = A
    · subst A; simp [hDP,hP,Prime.divisor]
    have eq : D A = (m • (K+B) + ∑ i, z i • R i) A + ((m * ord A f : ℤ) : ℝ) := by
      have h' := hf'.2 A
      rw [Finsupp.sub_apply] at h'
      simp only [D,Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul,Int.cast_mul,← h']
      ring
    rw [eq,Int.fract_add_intCast]
    simpa [Prime.divisor,hAP] using hf m z A
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK'⟩,⟨hY,hs,hL⟩⟩ := hres
  let F : Comparison.Frame X (d+1) :=
    ⟨hX,(u/e) • Comparison.wedge X (Fin.cons e t),hw,K',hK'⟩
  let A : Comparison.Frame N.T d := ⟨hY,v • Comparison.wedge N.T s,hs,L,hL⟩
  have hframes : Residue ν F A := ⟨hk',e,u,t,v,s,by
    intro hz
    simp [hz,ord] at he,he,hu,ht,rfl,rfl⟩
  obtain ⟨H,hH,_,_⟩ := restrictionExists hx ν hQD hDP
  have hvQ := localValue hx Q hres' (LocalRestriction.ofRational ν hx Q hH)
  change Int.fract (G Q) ≤ _
  rw [hvQ]
  exact fractionBound p ν hx F A hframes Q (codimension ν hX hY Q).1 (B-P.divisor) D Θ H
    (by change LocalRestriction _ _ (K'+P.divisor+(B-P.divisor)) (L+Θ)
        rw [add_assoc,add_sub_cancel]; exact hA) hfrac hDP hH

end BCHM.Bounded.Branch
end
