module

public import BCHM.Adjunction
import BCHM.Session2.AdjunctionIndex
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.AdjunctionMarkers
import BCHM.Session2.AdjunctionTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjunction for an ordinary threshold

The characteristic bound is needed on the variety supporting the horizontal
coefficient argument. On the ambient variety, possibly of dimension p,
use the residue and period computations from Adjunction directly. Measure
the period with zero marking. Then apply it to the full marking, including
at branches where the resulting different has coefficient one.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Meeting
variable {k : Type u} [Field k] {X : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] {P : Prime X}
attribute [local instance] Variety.scalars
include alg ch

theorem restrictBranch (K B : Divisor X)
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

theorem branchCentres (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ)
    (U : X.S.Opens) (huGen : genericPoint X.S ∈ U)
    (hzero : Adjunction.ContainsZeroCentres K (P.divisor+B) U) :
    SubLC L Θ ∧ Adjunction.ContainsZeroCentres L Θ (N.ν ⁻¹ᵁ U) := by
  obtain ⟨hb,K',hl,hr,hg⟩ := he
  obtain ⟨hc,hc'⟩ := Adjunction.lcPrincipal h.2 hl U hzero
  have hx := hc.1.1
  obtain ⟨ho,hP,hf⟩ := N.data
  have hz := adjointOrder hx B hb N K' L hr
  rw [add_assoc] at hz hg
  obtain ⟨r,c,A,H,hA,ha,hH⟩ := Adjunction.properFrames hx hP _ hc.1.2.2 hz
  have hh : L + Θ = ∑ i, c i • H i := by
    refine Adjunction.properUnique hx hg ⟨r,c,A,hA,ha,fun Q => ?_⟩
    choose t s ht hs hu using hH Q.val
    choose V hv heq using hu
    refine ⟨t,s,fun i => ⟨ht i,hs i,(heq i).1⟩,?_⟩
    rw [Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.smul_apply,smul_eq_mul,(heq i).2 Q (hv i)]
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) :=
    ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  exact Adjunction.branchSubLc hp N.ν ho hf P hP N.normal F G e u v t s he hu hv ht rfl rfl
    (P.divisor+B) Θ (by simp [Prime.divisor,hb]) hc U huGen hc' c A H ha hh hH

theorem branchFrame (N : PrimeNormalization P)
    (hx : IsNormal X.S) {K B : Divisor X} {L Θ : Divisor N.T}
    (h : IsDifferent N K B L Θ) (Q : Prime N.T) :
    ∃ (d : ℕ) (F : Comparison.Frame X (d+1)) (G : Comparison.Frame N.T d),
      Comparison.Residue N.comparison F G ∧ G.K = L ∧
      ProperRestriction N.ν (F.K+P.divisor+B) (L+Θ) ∧
      Adjunction.LocalRestriction N.comparison (N.ν Q.val) (F.K+P.divisor+B) (G.K+Θ) := by
  obtain ⟨hb,K',_,hr,hg⟩ := h
  have hzero := adjointOrder hx B hb N K' L hr
  obtain ⟨d,e,u,v,t,s,he,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) := ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  have hK' : K' P = -1 := by
    simp [Prime.divisor,hb] at hzero
    linarith
  refine ⟨d,F,G,⟨hK',e,u,t,v,s,?_,he,hu,ht,rfl,rfl⟩,rfl,hg,?_⟩
  · intro hz; simp [hz,ord] at he
  · obtain ⟨r,c,A,_,hA,h⟩ := hg
    exact Adjunction.LocalRestriction.ofReal N.comparison hx Q A c hA h

theorem bareStrict (hp : p.Prime) (K : Divisor X)
    (h : Plt K P.divisor) (hf : QFactorial X) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (he : IsDifferent N K 0 L Θ) (Q : Prime N.T) : Θ Q < 1 := by
  have hx := h.1.2.1.1
  obtain ⟨_,F,G,_,_,_,_⟩ := branchFrame N hx he Q
  obtain ⟨hc,hP⟩ := Adjunction.codimensionOfPrime N.comparison F G Q
  have hn : N.ν Q.val ≠ P.val := fun hq => by
    change Order.coheight (N.ν Q.val) = 2 at hc
    rw [hq,P.property] at hc
    norm_num at hc
  obtain ⟨R,hR,hr⟩ := Adjunction.throughPoint hx P _ (specializes_iff_mem_closure.mpr hP) hn
  have hRP : R.divisor P = 0 := by simp [Prime.divisor,hR]
  obtain ⟨D,hD,_⟩ := Comparison.restrictionExists hx N.comparison
    (hf _ (Comparison.primeIntegral R)) hRP
  have hpos : 0 < D Q := (Adjunction.meetsRestriction N.comparison hx hD
    (Comparison.primeEffective R) Q).2.mpr (Set.mem_iUnion₂.mpr
      ⟨R,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hr⟩)
  obtain ⟨ε,hε,hlc⟩ := Adjunction.pltPerturb hp h hf (Comparison.primeEffective R) hRP
  obtain ⟨K',hl,hs,hg⟩ := he.2
  rw [add_zero] at hg
  have hdiff : IsDifferent N K (ε • R.divisor) L (Θ + ε • D) :=
    ⟨by simp [hRP],K',hl,hs,by rw [← add_assoc]; exact Adjunction.properLinear hg (rationalProper hD) ε⟩
  have hb := (branchCentres hp K _ hlc N L _ hdiff ⊤ trivial
    (fun _ _ _ _ _ => trivial)).1.bound Q
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hb
  exact (lt_add_of_pos_right _ (mul_pos hε hpos)).trans_le hb


open BCHM.Adjunction BCHM.Adjunction.Duality BCHM.Comparison in
private theorem markPeriod {n : ℕ} (hp : p.Prime) (hx : IsNormal X.S)
    {Y : Variety k} (ν : Normalization P Y) (K : Frame X (n+1)) (R : Frame Y n)
    (hr : Residue ν K R) (Q : Prime Y) (B : Divisor X) (hB : B P = 0)
    (Θ₀ Θ : Divisor Y)
    (h0 : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+0) (R.K+Θ₀))
    (h : LocalRestriction ν (ν.ι Q.val) (K.K+P.divisor+B) (R.K+Θ))
    (hlt : Θ₀ Q < 1) :
    ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
      Θ Q = 1 - (1 - ∑ T ∈ B.support, (l T : ℝ) * B T) / m ∧
      ∀ T ∈ B.support, ν.ι Q.val ∈ T.locus → 0 < l T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm,⟨G,hG,hGQ⟩,he⟩ := period p hx ν K R hr Q
    (codimensionOfPrime ν K R Q).1 0 le_rfl Θ₀ h0 hlt
  have mark (T : Prime X) : ∃ (D : Divisor Y) (l : ℕ), T ∈ B.support →
      LocalRestriction ν (ν.ι Q.val) (m • T.divisor) D ∧ D Q = l ∧
      (ν.ι Q.val ∈ T.locus → 0 < l) := by
    by_cases hT : T ∈ B.support
    · have hn : T ≠ P := fun h => Finsupp.mem_support_iff.mp hT (h.symm ▸ hB)
      obtain ⟨t,s,ht,ht',hs⟩ := he _ (primeIntegral T) (by simp [Prime.divisor,hn])
      obtain ⟨D,hD,_⟩ := principalExists s hs
      obtain ⟨h₀,h₁⟩ := markPositive hx hm T ht ht' hs
      exact ⟨D,(ord Q s).toNat,fun _ => ⟨.localEquation ht ht' hD,
        by rw [hD.2];exact_mod_cast (Int.toNat_of_nonneg h₀).symm,
        fun h => by have := h₁ h; omega⟩⟩
    exact ⟨0,0,fun h => (hT h).elim⟩
  choose D l hl using mark
  refine ⟨m,l,hm,?_,fun T hT => (hl T hT).2.2⟩
  have hv := hG.add (LocalRestriction.marked m B D (fun T hT => (hl T hT).1))
  rw [← smul_add m (K.K + P.divisor) B] at hv
  have hq := (h.nsmul m).unique hx Q hv
  rw [Finsupp.smul_apply,nsmul_eq_mul,Finsupp.add_apply,Finsupp.add_apply,hGQ,
    Finsupp.finsetSum_apply] at hq
  have hsum : (∑ T ∈ B.support, (B T • D T) Q) =
      ∑ T ∈ B.support, (l T : ℝ) * B T :=
    Finset.sum_congr rfl fun T hT => by
      rw [Finsupp.smul_apply,smul_eq_mul,(hl T hT).2.1,mul_comm]
  rw [hsum] at hq
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linarith only [hq]


/-- The horizontal coefficient formula needs no dimension restriction
on the ambient space when the bare prime is plt. -/
theorem markedAdjunction (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (hplt : Plt K P.divisor) (hf : QFactorial X)
    (hb : 0 ≤ B) (hz : B P = 0) (N : PrimeNormalization P) :
    ∃ L Θ, IsDifferent N K B L Θ ∧ LC L Θ ∧
      ∀ Q : Prime N.T, ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
        Θ Q = 1 - (1 - ∑ T ∈ B.support, (l T : ℝ) * B T) / m ∧
        ∀ T ∈ B.support, N.ν Q.val ∈ T.locus → 0 < l T := by
  have : Fact p.Prime := ⟨hp⟩
  have hx := h.2.1.1
  obtain ⟨K',L,hl,hr,_⟩ := simpleFrame K hx h.2.1.2.1 N
  obtain ⟨Θ,hΘ⟩ := restrictBranch K B h hz N K' L hl hr
  have he : IsDifferent N K B L Θ := ⟨hz,K',hl,hr,hΘ⟩
  obtain ⟨Θ₀,hΘ₀⟩ := restrictBranch K 0 (by simpa using hplt.1) rfl N K' L hl hr
  have he₀ : IsDifferent N K 0 L Θ₀ := ⟨rfl,K',hl,hr,hΘ₀⟩
  refine ⟨L,Θ,he,⟨?_,(branchCentres hp K B h N L Θ he ⊤ trivial
    (fun _ _ _ _ _ => trivial)).1⟩,?_⟩
  · intro Q
    obtain ⟨_,F,G,hres,_,_,hrest⟩ := branchFrame N hx he Q
    exact Adjunction.passedZero p N.comparison hx F G hres Q B Θ hrest hb
  intro Q
  have hlt := bareStrict hp K hplt hf N L Θ₀ he₀ Q
  obtain ⟨d,e,u,v,t,s,hord,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩ := hr
  let F : Comparison.Frame X (d+1) :=
    ⟨hX,(u/e) • Adjunction.wedge X (Fin.cons e t),hw,K',hK⟩
  let G : Comparison.Frame N.T d := ⟨hY,v • Adjunction.wedge N.T s,hs,L,hL⟩
  have hK' : K' P = -1 := by
    have hz' := adjointOrder hx B hz N K' L
      ⟨d,e,u,v,t,s,hord,hu,hv,ht,⟨hX,hw,hK⟩,⟨hY,hs,hL⟩⟩
    simp [Prime.divisor,hz] at hz'
    linarith
  have hres : Comparison.Residue N.comparison F G :=
    ⟨hK',e,u,t,v,s,by intro he; simp [he,ord] at hord,hord,hu,ht,rfl,rfl⟩
  refine markPeriod hp hx N.comparison F G hres Q B hz Θ₀ Θ ?_ ?_ hlt
  · obtain ⟨r,c,A,_,ha,h⟩ := hΘ₀
    exact Adjunction.LocalRestriction.ofReal N.comparison hx Q A c ha h
  · obtain ⟨r,c,A,_,ha,h⟩ := hΘ
    exact Adjunction.LocalRestriction.ofReal N.comparison hx Q A c ha h

theorem subLcCritical (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ) : SubLC L Θ := by
  exact (branchCentres hp K B h N L Θ he ⊤ trivial (fun _ _ _ _ _ => trivial)).1

theorem differentNonnegativeCritical (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) (L Θ : Divisor N.T)
    (he : IsDifferent N K B L Θ) (Q : Prime N.T) : 0 ≤ Θ Q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,F,G,hr,_,_,hrest⟩ := branchFrame N h.2.1.1 he Q
  have hb : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R
      exact he.1.ge
    · simpa [Prime.divisor, Finsupp.single_apply, hR, Ne.symm hR] using h.1 R
  exact Adjunction.passedZero p N.comparison h.2.1.1 F G hr Q B Θ hrest hb

theorem differentCoefficientCritical (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor + B)) (N : PrimeNormalization P)
    (L Θ : Divisor N.T) (hΘ : IsDifferent N K B L Θ) (Q : Prime N.T) :
    Θ Q = 1 ∨ ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
      Θ Q = 1 - (1 - ∑ R ∈ B.support, (l R : ℝ) * B R) / m ∧
      (QFactorial X → ∀ R ∈ B.support, N.ν Q.val ∈ R.locus → 0 < l R) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ((subLcCritical hp K B h N L Θ hΘ).bound Q).eq_or_lt with he | ht
  · exact .inl he
  obtain ⟨_,F,G,hr,_,_,hrest⟩ := branchFrame N h.2.1.1 hΘ Q
  have hb : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R
      exact hΘ.1.ge
    simpa [Prime.divisor,Finsupp.single_apply,hR,Ne.symm hR] using h.1 R
  obtain ⟨m,l,hm,h₁,h₂⟩ := Adjunction.Duality.markedFormula p h.2.1.1 N.comparison F G hr Q
    (Adjunction.codimensionOfPrime N.comparison F G Q).1 B hb hΘ.1 Θ hrest ht
  exact .inr ⟨m,l,hm,h₁,fun _ => h₂⟩

/-- The range is not needed to construct the different on a normalized
component. The ambient lc hypothesis already gives both bounds. -/
theorem adjunctionCritical (hp : p.Prime) (K B : Divisor X)
    (h : LC K (P.divisor+B)) (hB : B P = 0) (N : PrimeNormalization P) :
    ∃ L Θ, IsDifferent N K B L Θ ∧ LC L Θ := by
  obtain ⟨K',L,hl,hr,_⟩ := simpleFrame K h.2.1.1 h.2.1.2.1 N
  obtain ⟨Θ,hΘ⟩ := restrictBranch K B h hB N K' L hl hr
  have he : IsDifferent N K B L Θ := ⟨hB,K',hl,hr,hΘ⟩
  exact ⟨L,Θ,he,differentNonnegativeCritical hp K B h N L Θ he,
    subLcCritical hp K B h N L Θ he⟩

private theorem liftCritical (hp : p.Prime) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0) (N : PrimeNormalization P) :
    Adjunction.LiftInTwo N.comparison := by
  have : Fact p.Prime := ⟨hp⟩
  have hP' : (P.divisor + B) P = 1 := by simp [Prime.divisor,hB]
  have hbe : 0 ≤ B := by
    intro R
    by_cases hR : R = P
    · subst R; exact hB.ge
    simpa [Prime.divisor,hR,Ne.symm hR] using h.1.1 R
  obtain ⟨V,hs,hv⟩ := h.2
  have hV := (genericPoint_specializes P.val).mem_open V.isOpen
    (Adjunction.unitInOpen h.1.2.1 P hP' hv)
  obtain ⟨L,Θ,he,_⟩ := adjunctionCritical hp K B h.1 hB N
  obtain ⟨hc,hc'⟩ := branchCentres hp K B h.1 N L Θ he V hV hv
  have hx := h.1.2.1.1
  have hin : Adjunction.LiftInTwo N.comparison := by
    intro x hp' hcod z hz
    by_cases hz0 : z = 0
    · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (N.ν.stalkMap _).hom).trans hz0.symm⟩
    by_cases hq : ∃ Q : Prime N.T, N.comparison.ι Q.val = x
    case neg =>
      obtain ⟨b,_,hb⟩ := Adjunction.localConductor N.comparison hx x hcod hp' 0 rfl
      exact hb z hz0 fun Q hQ => (hq ⟨Q,hQ⟩).elim
    obtain ⟨Q,rfl⟩ := hq
    by_cases hgood : N.comparison.ι Q.val ∈ V
    · exact Adjunction.liftByStalk N.comparison Q
        (Adjunction.surjectiveOnCrossing N.n N.finite N.i N.closed N.image Q.val
          (hP'.trans_ne one_ne_zero) (hs _ hgood)) z (hz Q rfl)
    obtain ⟨_,F,G,hres,_,_,hrest⟩ := branchFrame N hx he Q
    have hzero : Adjunction.LocalRestriction N.comparison (N.comparison.ι Q.val) 0 0 :=
      ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
        fun _ _ => by simp,fun _ _ => by simp⟩
    refine Adjunction.surfaceLift p N.comparison hx F G hres _ hcod hp' B 0 _ (hzero.sub hrest)
      (fun R => by simpa using hbe R) z (fun R hR => ?_) rfl
    have hlt : Θ R < 1 := (hc.bound R).lt_of_ne fun hR' => hgood
      (hR ▸ (show N.comparison.ι R.val ∈ V from Adjunction.unitInOpen hc.1 R hR' hc'))
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
    linarith only [hlt,show (0:ℝ) ≤ ord R z by exact_mod_cast hz R hR]
  exact hin

/-- Normalization of a unit component in a rationally factorial dlt pair. -/
theorem normalizeCritical (hp : p.Prime) (hf : QFactorial X) (K B : Divisor X)
    (h : Dlt K (P.divisor + B)) (hB : B P = 0)
    (N : PrimeNormalization P) : UniversallyInjective N.n.f ∧ Function.Surjective N.n.f := by
  have hx := h.1.2.1.1
  have hin := liftCritical hp K B h hB N
  have hν := Adjunction.universalOfLift hp hx N.comparison (hf _ (Comparison.primeIntegral P)) hin
  refine ⟨((tfae_universallyInjective N.n.f).out 2 1).mp ?_,Resolution.surjective N.n⟩
  intro F hF g₁ g₂ hg
  change g₁ ≫ N.n.f = g₂ ≫ N.n.f at hg
  have hinj : ∀ (F : Type u) [Field F],
      Function.Injective (fun g : Spec (.of F) ⟶ N.T.S => g ≫ N.comparison.ι) :=
    ((tfae_universallyInjective N.comparison.ι).out 1 2).mp hν
  apply hinj F
  change g₁ ≫ N.n.f ≫ N.i = g₂ ≫ N.n.f ≫ N.i
  rw [← Category.assoc,← Category.assoc,hg]

/-- The normalized different of a plt pair is klt also in dimension p. -/
theorem kltCritical (hp : p.Prime) (hf : QFactorial X) (K B : Divisor X)
    (h : Dlt K (P.divisor+B)) (hB : B P = 0) (hplt : Plt K (P.divisor+B))
    (N : PrimeNormalization P) (L Θ : Divisor N.T) (he : IsDifferent N K B L Θ)
    (hlc : LC L Θ) : KltPair L Θ := by
  have hun := (normalizeCritical hp hf K B h hB N).1
  have hin' : Function.Injective N.n.f ∧ ∀ x, (N.n.f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective N.n.f).out 1 3).mp hun
  have hi := N.closed
  have hin : Function.Injective N.ν := N.i.isClosedEmbedding.injective.comp hin'.1
  refine Adjunction.kltOfPositive hlc fun Y hy a E hE => ?_
  obtain ⟨U,hU,hz,hn⟩ := Adjunction.noZeroFromPlt N.comparison hin hplt a E
  exact hn ((branchCentres hp K B h.1 N L Θ he U hU hz).2 Y hy a E hE)


end BCHM.Bounded.Meeting
end
