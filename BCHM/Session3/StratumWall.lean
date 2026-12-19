module

public import BCHM.Adjunction
public import BCHM.Session1.Linear
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import BCHM.Session4.StageRestrict
import BCHM.Session4.ExDimension
import BCHM.Session5.MovMulti
import BCHM.Session2.ResolutionProduct
public import BCHM.Session3.FlipOpen
public import BCHM.Types.Graphs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import BCHM.Session4.FibreDimensions
import BCHM.Session4.DirAmple
import BCHM.Session4.DirSupport
import BCHM.Session4.DirWall
import BCHM.Session4.ExPullback
import BCHM.Session5.Relative
import BCHM.Session5.Twists
import BCHM.Session2.DilutionDescent
import BCHM.Dilution
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

universe u

/-!
Restriction of a Cartier divisor supported on coefficient-one components.
We vary all its components together. If a coefficient of the different is
strictly below one, the coefficient formula cannot involve any component
whose perturbed coefficient is still larger. The resulting countable set
of possible answers cannot contain a nonconstant interval.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Strata
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}
variable [IsAlgClosed k] {p : ℕ} [CharP k p] {P : Prime X} {K B H : Divisor X}

theorem proper_add {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y} (hd : ProperRestriction f D G)
    (he : ProperRestriction f E H) (t : ℝ) :
    ProperRestriction f (D + t • E) (G + t • H) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => t*b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add, Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]
private theorem lcLower {K B B' : Divisor X} (h : LC K B) (hcart : RCartier (K+B'))
    (heff : 0 ≤ B') (hle : B' ≤ B) : LC K B' := by
  have hs := h.2.1
  refine ⟨heff, ⟨hs.1, hs.2.1, hcart⟩, ?_⟩
  intro W hw a E
  obtain ⟨d, ⟨L,hL,hLp,hc⟩, hd⟩ := h.2.2 W hw a E
  obtain ⟨M,hM,_,_⟩ := pullbackExists hs.1 hw a _ (Session1.realSub hs.2.2 hcart)
  have hM₀ := (hM E).nonneg hs.1 (sub_nonneg.mpr (add_le_add_right hle K))
  refine ⟨d+M E,⟨L,hL,hLp,?_⟩,add_nonneg hd hM₀⟩
  have he := hc.add_smul (hM E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at he
  exact he

private theorem possible_values (B : Divisor X) (c r : ℝ) :
    {x : ℝ | ∃ (m : ℕ) (l : Prime X → ℕ),
      x = (c - (1 - (1 - ∑ R ∈ B.support, (l R : ℝ) * B R) / m)) / r}.Countable := by
  let F (i : ℕ × (↥B.support → ℕ)) :=
    (c - (1 - (1 - ∑ R : ↥B.support, (i.2 R : ℝ) * B R.val) / i.1)) / r
  refine (Set.countable_range F).mono ?_
  rintro _ ⟨m,l,rfl⟩
  refine ⟨⟨m,fun R => l R.val⟩,?_⟩
  simp [F]
  rw [B.support.sum_attach (fun R => (l R : ℝ) * B R)]

private theorem no_variation (D H : Divisor X) (c r : ℝ) (hc : c < 1) (hr : 0 < r)
    (he : 0 ≤ H) (hu : ∀ R, H R ≠ 0 → D R = 1) (hd : 0 ≤ D)
    (hh : ∀ x : ℝ, 0 < x → 0 ≤ D - x • H →
      c - x * r = 1 ∨ ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
        c - x * r = 1 - (1 - ∑ R ∈ (D-x • H).support, (l R : ℝ) * (D-x • H) R) / m) :
    False := by
  let b := 1 + ∑ R ∈ H.support, H R
  have hb : 0 < b := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun R _ => he R)
  have hmin : 0 < min 1 (1-c) := lt_min one_pos (sub_pos.mpr hc)
  have hp := div_pos hmin hb
  apply hp.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply (possible_values D c r).mono
  intro x hx
  have hx0 := hx.1
  have hx1 := (lt_div_iff₀ hb).mp hx.2
  have hlarge (R : Prime X) (h : H R ≠ 0) :
      0 < (D-x • H) R ∧ c < (D-x • H) R := by
    have hle : H R ≤ ∑ Q ∈ H.support, H Q := Finset.single_le_sum
      (fun Q _ => he Q) (Finsupp.mem_support_iff.mpr h)
    have hlt : x * H R < min 1 (1-c) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hle.trans (le_add_of_nonneg_left zero_le_one)) hx0.le) hx1
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hu R h]
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hlt
    exact ⟨sub_pos.mpr h₁,by linarith⟩
  have hpos : 0 ≤ D - x • H := by
    intro R
    by_cases h : H R = 0
    · simpa [h] using hd R
    exact (hlarge R h).1.le
  have hs : (D-x • H).support = D.support := by
    ext R
    by_cases h : H R = 0
    · simp [Finsupp.mem_support_iff,h]
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,hu R h]
    exact iff_of_true (hlarge R h).1.ne' one_ne_zero
  have hlt := sub_lt_self c (mul_pos hx0 hr)
  rcases hh x hx0 hpos with h | ⟨m,l,hm,h⟩
  · exact ((hlt.trans hc).ne h).elim
  have hz (R : Prime X) (hR : H R ≠ 0) : l R = 0 := by
    by_contra hne
    let s := ∑ Q ∈ (D-x • H).support, (l Q : ℝ) * (D-x • H) Q
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hs' : (D-x • H) R ≤ s := by
      refine (le_mul_of_one_le_left (hpos R) (show (1 : ℝ) ≤ l R by
        exact_mod_cast Nat.pos_of_ne_zero hne)).trans ?_
      exact Finset.single_le_sum (fun Q _ => mul_nonneg (Nat.cast_nonneg _) (hpos Q))
        (Finsupp.mem_support_iff.mpr (hlarge R hR).1.ne')
    have hle : s ≤ c - x * r := by
      change c - x * r = 1 - (1 - s) / m at h
      have heq := (div_eq_iff hm0.ne').mp
        (show (1 - s) / (m : ℝ) = 1 - (c - x * r) by linarith only [h])
      have hmul := le_mul_of_one_le_right (sub_nonneg.mpr (hlt.trans hc).le) hm'
      linarith only [heq,hmul]
    exact (hlarge R hR).2.not_ge ((hs'.trans hle).trans hlt.le)
  have heq : (∑ R ∈ (D-x • H).support, (l R : ℝ) * (D-x • H) R) =
      ∑ R ∈ D.support, (l R : ℝ) * D R := by
    rw [hs]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : H R = 0
    · simp [hR]
    simp [hz R hR]
  rw [heq] at h
  exact ⟨m,l,(eq_div_iff hr.ne').mpr (by linarith only [h])⟩

theorem floor_restriction (hp : p.Prime) (hr : InRange p X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) {L G M : Divisor N.T}
    (hg : IsDifferent N K B L G) (hl : LC L G) (hc : Cartier H) (he : 0 ≤ H)
    (hz : H P = 0) (hu : ∀ R, H R ≠ 0 → B R = 1)
    (hm : ProperRestriction N.ν H M) (hm' : 0 ≤ M) (Q : Prime N.T) (hq : M Q ≠ 0) :
    G Q = 1 := by
  by_contra hn
  have hd : 0 ≤ B := by
    intro R
    by_cases e : P = R
    · subst R; exact hg.1.ge
    simpa [Prime.divisor,e] using h.1 R
  apply no_variation B H (G Q) (M Q) (lt_of_le_of_ne (hl.2.bound Q) hn)
    (lt_of_le_of_ne (hm' Q) (Ne.symm hq)) he hu hd
  intro x hx hxe
  have hc' : RCartier (K + (P.divisor + (B - x • H))) := by
    rw [← add_sub_assoc,← add_sub_assoc]
    exact realSub h.2.1.2.2 (realSmul (realCartier hc) x)
  have h' : LC K (P.divisor + (B - x • H)) := lcLower h hc'
    (add_nonneg (fun R => by simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) hxe)
    (add_le_add_right (sub_le_self _ (smul_nonneg hx.le he)) _)
  have hd' : IsDifferent N K (B-x • H) L (G-x • M) := by
    obtain ⟨hb,K',hk,hres,hd⟩ := hg
    refine ⟨by simp [hb,hz],K',hk,hres,?_⟩
    simpa only [neg_smul,← sub_eq_add_neg,add_sub_assoc] using proper_add hd hm (-x)
  rcases differentCoefficient hp hr K _ h' N L _ hd' Q with hq'|⟨m,l,hm,hq',_⟩
  · left; simpa using hq'
  exact .inr ⟨m,l,hm,by simpa using hq'⟩

end BCHM.Session3.Strata
end

/-! Generic points of intersections of Cartier divisors supported on
the floor miss the support of every effective lc perturbation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Strata
open Session4
variable {k : Type u} [Field k] {X Y : Variety k}
variable [IsAlgClosed k] {p : ℕ} [CharP k p] {P : Prime X} {K B H : Divisor X}

private theorem normalize (P : Prime X) (hr : InRange p X) :
    ∃ N : PrimeNormalization P, Set.range N.ν = P.locus ∧ InRange p N.T := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure P.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization P := ⟨R,T,i,hc,hi.2,he,n,hf,hn⟩
  refine ⟨N,?_,hr.1,?_⟩
  · change Set.range (n.f ≫ i) = P.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {P.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim T.S < _
    rw [dimensionOfModification n, hdim]
    exact (topologicalKrullDim_subspace_le _ _).trans_lt hr.2

private theorem in_support {D : Divisor X} (P : Prime X) :
    P.val ∈ support D ↔ D P ≠ 0 := by
  refine ⟨fun h => ?_, fun h => Set.mem_iUnion₂.mpr
    ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩⟩
  obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp h
  have he : P = Q := by
    have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hPQ)
    apply Subtype.ext
    by_contra hn
    have hnqp : ¬ Q.val ≤ P.val := fun hqp => hn
      (((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)).eq)
    have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hpq hnqp)
      (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
    rw [P.property,Q.property] at hlt
    exact (lt_irrefl _ hlt)
  exact he.symm ▸ Finsupp.mem_support_iff.mp hQ

private theorem restrict (h : IsNormal X.S) (N : PrimeNormalization P)
    (hn : Set.range N.ν = P.locus) (hc : Cartier H) (he : 0 ≤ H) (hz : H P = 0) :
    ∃ M : Divisor N.T, Cartier M ∧ ProperRestriction N.ν H M ∧
      0 ≤ M ∧ support M = N.ν ⁻¹' support H := by
  have hη : N.ν (genericPoint N.T.S) ∉ support H := by
    intro hm
    obtain ⟨y,hy⟩ := hn.symm.subset (show P.val ∈ P.locus from subset_closure rfl)
    exact (in_support P).mp (hy ▸ ((genericPoint_specializes y).map N.ν.continuous).mem_closed
      (Session3.supportClosed H) hm) hz
  obtain ⟨M,hm,hr,hp,hs⟩ := BPF.properEffectiveCartier N.normal h hc he hη
  exact ⟨M,hm.2.1,hr,hp,hs⟩

private def UnitCut (B H : Divisor X) : Prop :=
  Cartier H ∧ 0 ≤ H ∧ ∀ R, H R ≠ 0 → B R = 1

private theorem lift_selected (hp : p.Prime) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∀ {X : Variety k} {K B H : Divisor X}, InRange p X → LC K B → Cartier H → 0 ≤ H →
      LC K (B+t • H) → ∀ (J : Finset (Divisor X)) (x : X.S), J.card ≤ n →
      (∀ A ∈ J, UnitCut B A ∧ x ∈ support A) →
      ∃ z : X.S, z ⤳ x ∧ z ∉ support H ∧ ∀ A ∈ J, z ∈ support A := by
  induction n with
  | zero =>
    intro X K B H _ _ _ _ _ J x hcard _
    have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [he]⟩
  | succ n ih =>
    intro X K B H hr h hc he hL J x hcard hx
    rcases J.eq_empty_or_nonempty with hJ | ⟨A,hA⟩
    · exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [hJ]⟩
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hx A hA).2
    have h1 := (hx A hA).1.2.2 P (Finsupp.mem_support_iff.mp hP)
    obtain ⟨N,hN,hr'⟩ := normalize P hr
    obtain ⟨y,hy⟩ := hN.symm.subset hxP
    let D := B-P.divisor
    have hd : D P = 0 := by simp [D,h1,Prime.divisor]
    have heq : P.divisor+D = B := by unfold D; abel
    have h' : LC K (P.divisor+D) := heq.symm ▸ h
    obtain ⟨L,G,hG,hg⟩ := lcAdjunction hp hr K D h' hd N
    have hH : H P = 0 := by
      have hle := hL.2.bound P
      rw [Finsupp.add_apply,h1,Finsupp.smul_apply,smul_eq_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hle]) ht) (he P)
    obtain ⟨M,hM,hm,hpos,hs⟩ := restrict h.2.1.1 N hN hc he hH
    have hnew : LC L (G+t • M) := by
      have hL' : LC K (P.divisor+(D+t • H)) := by rwa [← add_assoc,heq]
      refine ⟨add_nonneg hg.1 (smul_nonneg ht.le hpos),subLcDifferent hp hr K _ hL' N L _ ?_⟩
      obtain ⟨_,K',hk,hres,hg⟩ := hG
      refine ⟨by simp [hd,hH],K',hk,hres,?_⟩
      simpa only [add_assoc] using proper_add hg hm t
    let I := J.filter (fun R => R P = 0)
    have chooseM (R : I) : ∃ F : Divisor N.T, UnitCut G F ∧ support F = N.ν ⁻¹' support R.val := by
      obtain ⟨hR,hz⟩ := Finset.mem_filter.mp R.property
      obtain ⟨⟨hc',he',hu⟩,_⟩ := hx R.val hR
      obtain ⟨F,hf,hf',hF,hS⟩ := restrict h.2.1.1 N hN hc' he' hz
      refine ⟨F,⟨hf,hF,floor_restriction hp hr h' N hG hg hc' he' hz ?_ hf' hF⟩,hS⟩
      intro Q hQ
      have hne : P ≠ Q := fun e => hQ (e ▸ hz)
      simp [D,Prime.divisor,hne,hu Q hQ]
    choose F hF using chooseM
    have hcard' : (Finset.univ.image F).card ≤ n := by
      have hlt : I ⊂ J := ⟨Finset.filter_subset _ _,fun hsub =>
        Finsupp.mem_support_iff.mp hP (Finset.mem_filter.mp (hsub hA)).2⟩
      have hlt' := Finset.card_lt_card hlt
      have hle : (Finset.univ.image F).card ≤ I.card := by
        simpa using Finset.card_image_le (s := Finset.univ) (f := F)
      omega
    obtain ⟨z,hzy,hz,hz'⟩ := ih hr' hg hM hpos hnew _ y hcard' (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      refine ⟨(hF R).1,?_⟩
      rw [(hF R).2,Set.mem_preimage,hy]
      exact (hx R.val (Finset.mem_filter.mp R.property).1).2)
    refine ⟨N.ν z,(hzy.map N.ν.continuous).trans (specializes_of_eq hy),?_,fun R hR => ?_⟩
    · exact fun hmem => hz (hs.symm.subset hmem)
    by_cases hzero : R P = 0
    · let R' : I := ⟨R,Finset.mem_filter.mpr ⟨hR,hzero⟩⟩
      exact (hF R').2.subset (hz' (F R') (Finset.mem_image.mpr ⟨R',Finset.mem_univ _,rfl⟩))
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hzero,hN.subset (Set.mem_range_self _)⟩

theorem perturbation_misses (hp : p.Prime) (hr : InRange p X) (hf : QFactorial X)
    (h : Dlt K B) (hH : Cartier H) (he : 0 ≤ H) {t : ℝ} (ht : 0 < t) (hL : LC K (B+t • H))
    {x : X.S} (hx : Stratum B (closure {x})) : x ∉ support H := by
  obtain ⟨J,_,hu,_,hs,hm⟩ := hx
  have chooseA (P : J) : ∃ A : Divisor X, UnitCut B A ∧ support A = P.val.locus := by
    obtain ⟨m,hm,hc⟩ := hf P.val.divisor (fun Q => by
      by_cases e : P.val = Q
      · exact ⟨1, by simp [Prime.divisor,e]⟩
      · exact ⟨0, by simp [Prime.divisor,e]⟩)
    have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨m • P.val.divisor,⟨hc,nsmul_nonneg (fun Q => by
      simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) _,fun Q hQ => ?_⟩,?_⟩
    · by_cases e : P.val = Q
      · exact e ▸ hu P.val P.property
      simp [Prime.divisor,e] at hQ
    ext y
    constructor
    · intro hmem
      obtain ⟨Q,hQ,hy⟩ := Set.mem_iUnion₂.mp hmem
      by_cases e : P.val = Q
      · rw [e]; exact hy
      exact (Finsupp.mem_support_iff.mp hQ (by simp [Prime.divisor,e])).elim
    exact fun hy => Set.mem_iUnion₂.mpr
      ⟨P.val,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hne]),hy⟩
  choose A hA using chooseA
  obtain ⟨z,hz,hn,hz'⟩ := lift_selected hp t ht (Finset.univ.image A).card hr h.1 hH he hL
    _ x le_rfl (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      exact ⟨(hA R).1,(hA R).2.symm.subset (hs R.val R.property (subset_closure rfl))⟩)
  have hsub : closure {z} ⊆ closure {x} := by
    refine hm _ isIrreducible_singleton.closure (fun P hP => ?_)
      (closure_minimal (Set.singleton_subset_iff.mpr hz.mem_closure) isClosed_closure)
    let R : J := ⟨P,hP⟩
    exact closure_minimal (Set.singleton_subset_iff.mpr ((hA R).2.subset
      (hz' (A R) (Finset.mem_image.mpr ⟨R,Finset.mem_univ _,rfl⟩)))) isClosed_closure
  intro hmem
  exact hn (closure_minimal (Set.singleton_subset_iff.mpr hmem) (Session3.supportClosed H)
    (hsub (subset_closure rfl)))

end BCHM.Session3.Strata
end

/-! Transport of the finite set of generic points of strata across open
immersions and across the common isomorphism open of a wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Strata
variable {k : Type u} [Field k] {X Y Z W : Variety k} {B : Divisor X} {G : Divisor Y}

def Points (B : Divisor X) := {x : X.S // Stratum B (closure {x})}

theorem finite_points (B : Divisor X) :
    {x : X.S | Stratum B (closure {x})}.Finite := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  let I (J : Finset (Prime X)) : Set X.S := ⋂ P ∈ J, P.locus
  have hcl (J) : IsClosed (I J) := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_closure
  have sob (J) : QuasiSober (I J) := (hcl J).isClosedEmbedding_subtypeVal.quasiSober
  let F (J : Finset (Prime X)) :=
    Set.range (fun C : irreducibleComponents (I J) => (genericPoints.ofComponent C).val.val)
  have hf (J) : (F J).Finite := by
    have : Finite (irreducibleComponents (I J)) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    exact Set.finite_range _
  let S := B.support.powerset.finite_toSet.biUnion (fun J _ => hf J)
  refine S.subset ?_
  rintro x ⟨J, _, hu, hz, hc, hmax⟩
  have hJ : J ⊆ B.support := fun P hp => Finsupp.mem_support_iff.mpr
    ((hu P hp).trans_ne one_ne_zero)
  let w : I J := ⟨x,Set.mem_iInter₂.mpr fun P hP => hc P hP (subset_closure rfl)⟩
  let C : irreducibleComponents (I J) :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have htx : t.val ⤳ x := ht.map continuous_subtypeVal
  have hsub := hmax _ isIrreducible_singleton.closure
    (fun P hp => closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_iInter₂.mp t.property P hp)) isClosed_closure)
    (closure_minimal (Set.singleton_subset_iff.mpr htx.mem_closure) isClosed_closure)
  have he : t.val = x := (htx.antisymm
    (specializes_iff_mem_closure.mpr (hsub (subset_closure rfl)))).eq
  exact Set.mem_iUnion₂.mpr ⟨J, Finset.mem_powerset.mpr hJ, C, he⟩

noncomputable instance (B : Divisor X) : Fintype (Points B) :=
  (finite_points B).fintype

private def Reflect {T S : Scheme.{u}} (f : T ⟶ S) (z : S) : Prop :=
  ∀ {x y : T}, f y ⤳ z → f x ⤳ f y → x ⤳ y

private theorem reflect {T S : Scheme.{u}} {f : T ⟶ S} {z : S}
    (h : IsoAt f z) : Reflect f z := by
  obtain ⟨V,hv,hi⟩ := h
  intro x y hy hx
  let x' : (f ⁻¹ᵁ V).toScheme := ⟨x,(hx.trans hy).mem_open V.isOpen hv⟩
  let y' : (f ⁻¹ᵁ V).toScheme := ⟨y,hy.mem_open V.isOpen hv⟩
  have hxy : (f ∣_ V) x' ⤳ (f ∣_ V) y' := by
    apply V.ι.isOpenEmbedding.isInducing.specializes_iff.mp
    change ((f ∣_ V) x').val ⤳ ((f ∣_ V) y').val
    rw [morphismRestrict_base_coe,morphismRestrict_base_coe]
    exact hx
  exact ((f ∣_ V).isOpenEmbedding.isInducing.specializes_iff.mp hxy).map (f ⁻¹ᵁ V).ι.continuous

private theorem transfer (f : X.S ⟶ Z.S) (g : Y.S ⟶ Z.S) {x : X.S} {y : Y.S}
    (hy : Stratum G (closure {y})) (hxy : f x = g y)
    (hf : Reflect f (g y)) (hg : Reflect g (g y))
    (hl : ∀ z, z ⤳ g y → ∃ w, g w = z)
    (hp : ∀ Q : Prime Y, G Q = 1 → ∃ P : Prime X, B P = 1 ∧ f P.val = g Q.val) :
    Stratum B (closure {x}) := by
  obtain ⟨J,hJ,hu,_,hc,hm⟩ := hy
  choose P hP using (fun Q : J => hp Q.val (hu Q.val Q.property))
  have : Nonempty J := hJ.to_subtype
  have hpx (Q : J) : (P Q).val ⤳ x := by
    apply hf (specializes_of_eq hxy)
    rw [(hP Q).2,hxy]
    exact (specializes_iff_mem_closure.mpr (hc Q.val Q.property
      (subset_closure rfl))).map g.continuous
  refine ⟨Finset.univ.image P,Finset.univ_nonempty.image _,?_,isIrreducible_singleton.closure,
    ?_,fun T ht hT hxt => ?_⟩
  · intro R hR
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hR
    exact (hP Q).1
  · intro R hR
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hR
    exact closure_minimal (Set.singleton_subset_iff.mpr (hpx Q).mem_closure) isClosed_closure
  let t := ht.genericPoint
  have htx : t ⤳ x := ht.isGenericPoint_genericPoint_closure.specializes
    (subset_closure (hxt (subset_closure rfl)))
  have hty := (htx.map f.continuous).trans (specializes_of_eq hxy)
  obtain ⟨w,hw⟩ := hl _ hty
  have hwy : w ⤳ y := hg (specializes_of_eq rfl) (hw.symm ▸ hty)
  have hwy' : closure {w} ⊆ closure {y} := by
    refine hm _ isIrreducible_singleton.closure ?_
      (closure_minimal (Set.singleton_subset_iff.mpr hwy.mem_closure) isClosed_closure)
    intro Q hQ
    let R : J := ⟨Q,hQ⟩
    have hpt : (P R).val ⤳ t := specializes_iff_mem_closure.mpr
      (closure_minimal (hT (P R) (Finset.mem_image.mpr ⟨R,Finset.mem_univ _,rfl⟩))
        isClosed_closure ht.isGenericPoint_genericPoint_closure.mem)
    have hqw : Q.val ⤳ w := by
      apply hg (hwy.map g.continuous)
      rw [hw,← show f (P R).val = g Q.val from (hP R).2]
      exact hpt.map f.continuous
    exact closure_minimal (Set.singleton_subset_iff.mpr hqw.mem_closure) isClosed_closure
  have hxt' : x ⤳ t := by
    apply hf hty
    rw [hxy,← hw]
    exact (specializes_iff_mem_closure.mpr (hwy' (subset_closure rfl))).map g.continuous
  refine subset_closure.trans ?_
  rw [← ht.genericPoint_closure_eq]
  exact closure_minimal (Set.singleton_subset_iff.mpr hxt'.mem_closure) isClosed_closure

theorem open_transfer (g : Y.S ⟶ X.S) [IsOpenImmersion g]
    (h : ProperRestriction g B G) (y : Y.S) (hy : Stratum G (closure {y})) :
    Stratum B (closure {g y}) := by
  refine transfer (𝟙 X.S) g hy rfl (fun {_ _} _ h => h)
    (fun {_ _} _ h => g.isOpenEmbedding.isInducing.specializes_iff.mp h) ?_ ?_
  · intro z hz
    exact hz.mem_open g.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  · intro Q hQ
    exact ⟨Open.prime g Q,(((Open.proper g).mp h).2 Q).symm.trans hQ,rfl⟩

open Filter in
/-- If sets of possible centres inject into the preceding sets, infinitely
many incidences lift to a single compatible sequence of centres. -/
theorem compatible {A : ℕ → Type u} [Finite (A 0)] (e : ∀ i, A (i+1) ↪ A i)
    (B : ∀ i, A i → Prop) (h : ∃ᶠ i in atTop, ∃ z, B i z) :
    ∃ z : ∀ i, A i, (∀ i, e i (z (i+1)) = z i) ∧ ∃ᶠ i in atTop, B i (z i) := by
  let g : (i : ℕ) → A i ↪ A 0 :=
    Nat.rec (motive := fun i => A i ↪ A 0) (Function.Embedding.refl _)
      (fun i p => (e i).trans p)
  have ht : ∃ᶠ i in atTop, ∃ x : A 0, ∃ y : A i, g i y = x ∧ B i y :=
    h.mono fun i hi => by obtain ⟨y,hy⟩ := hi; exact ⟨_,y,rfl,hy⟩
  obtain ⟨x,hx⟩ := frequently_exists.mp ht
  have hall (i : ℕ) : ∃ y, g i y = x := by
    obtain ⟨j,hij,y,hy,hby⟩ := frequently_atTop.mp hx i
    suffices ∀ y, g j y = x → ∃ z, g i z = x from this y hy
    clear hby hy y
    induction j,hij using Nat.le_induction with
    | base => exact fun y hy => ⟨y,hy⟩
    | succ j _ ih => exact fun y hy => ih (e j y) hy
  choose z hz using hall
  refine ⟨z,fun i => (g i).injective ((hz (i+1)).trans (hz i).symm),?_⟩
  refine hx.mono fun i hi => ?_
  obtain ⟨y,hy,hB⟩ := hi
  rwa [← (g i).injective (hy.trans (hz i).symm)]

theorem correspondence {s t : Stage W} {v : ℝ} (w : Wall s t v)
    (h : ∀ y, Stratum t.B (closure {y}) → IsoAt w.f.f (w.g.f y) ∧ IsoAt w.g.f (w.g.f y)) :
    ∃ e : Points t.B ↪ Points s.B, ∀ y,
      IsoAt w.f.f (w.f.f (e y).val) ∧ IsoAt w.g.f (w.g.f y.val) ∧
      w.f.f (e y).val = w.g.f y.val := by
  choose x hx using fun y : Points t.B => Resolution.surjective w.f (w.g.f y.val)
  have hs (y : Points t.B) : Stratum s.B (closure {x y}) := by
    obtain ⟨hf,hg⟩ := h _ y.property
    refine transfer w.f.f w.g.f y.property (hx y) (reflect hf) (reflect hg)
      (fun z _ => Resolution.surjective w.g z) ?_
    intro Q hQ
    obtain ⟨E,hE⟩ := (w.b.primeOver t.pair.1.2.1.1 Q).exists
    have he : w.f.f (w.a.f E.val) = w.g.f Q.val := by
      rw [← Scheme.Hom.comp_apply,w.comm,Scheme.Hom.comp_apply,hE]
    let P : Prime s.X := ⟨_,Resolution.coheight_one w.f w.cf.2.1 (w.a.f E.val) (by
      rw [he]; exact w.small Q)⟩
    exact ⟨P,(w.boundary E P Q rfl hE).symm.trans hQ,he⟩
  refine ⟨⟨fun y => ⟨x y,hs y⟩,?_⟩,fun y => ?_⟩
  · intro y z hyz
    have he : w.g.f y.val = w.g.f z.val := (hx y).symm.trans
      ((congrArg w.f.f (show x y = x z from congrArg Subtype.val hyz)).trans (hx z))
    have hr : Reflect w.g.f (w.g.f z.val) := reflect (h _ z.property).2
    exact Subtype.ext ((hr (specializes_of_eq rfl) (specializes_of_eq he)).antisymm
      (hr (specializes_of_eq he) (specializes_of_eq he.symm))).eq
  · exact ⟨by change IsoAt w.f.f (w.f.f (x y)); rw [hx]; exact (h _ y.property).1,
      (h _ y.property).2,hx y⟩

theorem injection {s t : Stage W} {v : ℝ} (w : Wall s t v)
    (h : ∀ y, Stratum t.B (closure {y}) → IsoAt w.f.f (w.g.f y) ∧ IsoAt w.g.f (w.g.f y)) :
    ∃ e : Points t.B ↪ Points s.B, ∀ y, IsoAt w.f.f (w.f.f (e y).val) := by
  obtain ⟨e,he⟩ := correspondence w h
  exact ⟨e,fun y => (he y).1⟩

/-- A horizontal point on a stratum of dimension at most that of the
base is necessarily the generic point of the stratum. -/
theorem horizontal_point (f : X.S ⟶ W.S) (hf : f ≫ W.toSpec = X.toSpec)
    (x : X.S) (hx : f x = genericPoint W.S) (Z : Set X.S) (hz : x ∈ Z)
    (h : Stratum B Z) (hd : topologicalKrullDim Z ≤ topologicalKrullDim W.S) :
    Stratum B (closure {x}) := by
  obtain ⟨J,hJ,hb,hi,hs,hm⟩ := h
  have hc : closure Z = Z := Set.Subset.antisymm
    (hm _ hi.closure (fun P hp => closure_minimal (hs P hp) isClosed_closure)
      subset_closure) subset_closure
  obtain ⟨T,i,hp,hi',he⟩ := NV.pointClosure hi.genericPoint
  rw [hi.genericPoint_closure_eq,hc] at he
  obtain ⟨t,ht⟩ := he.symm.subset hz
  have hdim : topologicalKrullDim T.S = topologicalKrullDim Z :=
    (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
  have hle := (Graphs.target_dimension_le (W := T) (U := W) (i ≫ f)
    (by rw [Category.assoc,hf,hp.2]) t (by rw [Scheme.Hom.comp_apply,ht,hx])).trans
      (hdim.le.trans hd)
  obtain ⟨n,hn⟩ := Session4.dimensionNatural W
  rw [hn] at hle
  have hh : Order.coheight t ≤ 0 :=
    (ENat.add_le_add_iff_left (ENat.natCast_ne_top n)).mp (by
      rw [add_zero]; exact WithBot.coe_le_coe.mp hle)
  have ht' : t = genericPoint T.S :=
    ((genericPoint_specializes t).antisymm (Order.coheight_eq_zero.mp
      (le_antisymm hh zero_le)
      (show t ≤ genericPoint T.S from genericPoint_specializes t))).eq.symm
  have hsub : Z ⊆ closure {x} := by
    rw [← he,← ht,ht']
    rintro _ ⟨y,rfl⟩
    exact ((genericPoint_specializes y).map i.continuous).mem_closure
  have he' : closure {x} = Z :=
    Set.Subset.antisymm ((closure_mono (Set.singleton_subset_iff.mpr hz)).trans hc.subset) hsub
  rw [he']
  exact ⟨J,hJ,hb,hi,hs,hm⟩

end BCHM.Session3.Strata
end

/-! Compare the two pullbacks on a graph carrying a prime above a chosen
target stratum. The perturbation argument follows Session 4's DirSafe,
using the Cartier cut lemma in place of a factorialization and using only
the individual wall comparison. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Strata
open Session4 Session1 BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] {X U : Variety k}
    {K B G : Divisor X} {s t : Stage U} {v : ℝ}

theorem perturbation_real (hp : p.Prime) (hr : InRange p X) (hf : QFactorial X)
    (h : Dlt K B) (he : 0 ≤ G) (hL : LC K (B+G))
    {x : X.S} (hx : Stratum B (closure {x})) : x ∉ support G := by
  intro hmem
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hmem
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor,e]⟩
    · exact ⟨0, by simp [Prime.divisor,e]⟩
  obtain ⟨m,hm,hM⟩ := hq
  have hp' : 0 < G P := lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
  have hpos : 0 ≤ m • P.divisor := nsmul_nonneg (fun Q => by
    simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine perturbation_misses hp hr hf h hM hpos (div_pos hp' hm') ?_ hx
    (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hm'.ne']),hxP⟩)
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ hm'.ne']
  have hle : G P • P.divisor ≤ G := by
    intro Q
    by_cases e : P = Q
    · subst Q; simp [Prime.divisor]
    simpa [Prime.divisor,e] using he Q
  have ha := h.1.2.1
  refine ⟨?_,⟨ha.1,ha.2.1,realCartierOfFactorial hf _⟩,?_⟩
  · rw [← div_mul_cancel₀ (G P) hm'.ne',← smul_smul,Nat.cast_smul_eq_nsmul]
    exact add_nonneg h.1.1 (smul_nonneg (div_pos hp' hm').le hpos)
  intro W hw a E
  obtain ⟨d,⟨L,hl,hp,hc⟩,hd⟩ := hL.2.2 W hw a E
  obtain ⟨M,hm,_⟩ := pullbackExists ha.1 hw a (G - G P • P.divisor) (realCartierOfFactorial hf _)
  have hn := (hm E).nonneg ha.1 (sub_nonneg.mpr hle)
  refine ⟨d+M E,⟨L,hl,hp,?_⟩,add_nonneg hd hn⟩
  have hh := hc.add_smul (hm E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,add_sub_assoc,add_sub_assoc,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at hh
  exact hh

theorem place_at (hp : p.Prime) (h : SubPair K B)
    (x : X.S) (hx : x ∈ support B) : ∃ u : Place X, u.center = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
  have hI : (I.support : Set X.S) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hne : I.support ≠ ⊤ := by
    intro he
    have hz : genericPoint X.S ∈ (I.support : Set X.S) := by rw [he]; trivial
    exact genericOutside B (closure_minimal (Set.singleton_subset_iff.mpr hx) (Session3.supportClosed B)
      (hI.subset hz))
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let M : Markings X := ⟨∅,by simp,{I},by simpa using hne,∅,∅,by simp⟩
  have hgood : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨W,a,_,hw,_,_,hinv,_⟩ := simultaneousResolution hfrob h.1 M ⊥ hgood
  obtain ⟨y,hy⟩ := Resolution.surjective a x
  obtain ⟨A,hyA,t,ht,he⟩ := hinv I (Finset.mem_singleton_self _) y
  have : Nonempty A.val := ⟨⟨y,hyA⟩⟩
  have : IsDomain Γ(W.S,A.val) := IsIntegral.component_integral _
  let f := W.S.germToFunctionField A.val t
  have hf : f ≠ 0 := (map_ne_zero_iff _ (W.S.germToFunctionField_injective _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ht)
  obtain ⟨D,hD,_⟩ := principalExists f hf
  have hm (z : W.S) (hz : z ∈ A.val) : z ∉ support D ↔ a.f z ∉ closure {x} := by
    have hg : algebraMap _ W.S.functionField (W.S.presheaf.germ A.val z hz t) = f :=
      W.S.algebraMap_germ_eq_germToFunctionField hz _
    have hg' : LocalEquation D z f := ⟨⊤,trivial,hD.1,fun P _ => hD.2 P⟩
    rw [← BPF.unitOfFrame hw hg hg',← Ideal.span_singleton_eq_top]
    have heq := IdealSheafData.stalk_eq_top_iff_not_mem_support (I.comap a.f) z
    rw [IdealSheafData.stalk_eq_map_germ _ _ A hz,he,Ideal.map_span,Set.image_singleton,
      Scheme.IdealSheafData.support_comap] at heq
    rw [← hI]
    exact heq
  have hyD : y ∈ support D := by
    by_contra hn
    exact (hm y hyA).mp hn (by rw [hy]; exact subset_closure rfl)
  obtain ⟨E,hE,hyE⟩ := Set.mem_iUnion₂.mp hyD
  have hs := specializes_iff_mem_closure.mpr hyE
  have hxE : a.f E.val ∈ closure {x} := by
    by_contra hn
    exact (hm _ (hs.mem_open A.val.isOpen hyA)).mpr hn
      (Set.mem_iUnion₂.mpr ⟨E,hE,subset_closure rfl⟩)
  exact ⟨⟨W,hw,a,E⟩,(((hs.map a.f.continuous).trans (specializes_of_eq hy)).antisymm
    (specializes_iff_mem_closure.mpr hxE)).eq⟩


theorem generic_target (hp : p.Prime) (hr : InRange p s.X) (htarget : InRange p t.X)
    (w : Wall s t v) (hv : 0 < v) (y : t.X.S) (hy' : Stratum t.B (closure {y})) :
    IsoAt w.f.f (w.g.f y) ∧ IsoAt w.g.f (w.g.f y) := by
  have hym : y ∈ support t.B := by
    obtain ⟨J,⟨P,hP⟩,hu,_,hs,_⟩ := hy'
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr ((hu P hP).trans_ne one_ne_zero),
      hs P hP (subset_closure rfl)⟩
  obtain ⟨u,hu⟩ := place_at hp t.pair.1.2.1 y hym
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨T,a,b,ht,he⟩ := commonModel hy w.b u.a
  obtain ⟨F,hF⟩ := (b.primeOver u.normal u.E).exists
  let l := composeModification a w.a
  let r := composeModification b u.a
  have comm : l.f ≫ w.f.f = r.f ≫ w.g.f := by
    change (a.f ≫ w.a.f) ≫ _ = (b.f ≫ u.a.f) ≫ _
    rw [Category.assoc,w.comm,← Category.assoc,he]
  have tr {D : Divisor s.X} {G : Divisor t.X} (hd : SameTransform w.a w.b D G) :
      SameTransform l r D G := by
    intro J P Q hP hQ
    let R : Prime w.W := ⟨_,Resolution.coheight_one w.a hx _ (by
      change Order.coheight (l.f J.val) = 1; rw [hP,P.property])⟩
    refine hd R P Q hP ?_
    change w.b.f (a.f J.val) = _
    rw [← Scheme.Hom.comp_apply,he]
    exact hQ
  obtain ⟨K,hK,hKx,hKy⟩ := w.canonical
  obtain ⟨L,⟨hL,hpL⟩,_⟩ := canonicalLift a w.normal ht K hK
  have hl : PushesTo l L s.K := PushesTo.compose rfl hx w.normal hKx hpL
  have hr' : PushesTo r L t.K := PushesTo.compose he hy w.normal hKy hpL
  let W : Wall s t v := { w with
    W := T
    normal := ht
    a := l
    b := r
    comm := comm
    canonical := ⟨L,hL,hl,hr'⟩
    boundary := tr w.boundary
    scaling := tr w.scaling }
  let φ : BirationalContraction w.f.f :=
    ⟨t.X,hy,w.g.f,w.g.projective,T,ht,l,r,comm,by
      intro E he
      apply Resolution.coheight_one w.f w.cf.2.1
      rw [← Scheme.Hom.comp_apply,comm,Scheme.Hom.comp_apply]
      exact w.small ⟨_,he⟩⟩
  obtain ⟨A,hA,heA,_,_,hpert⟩ := Dilution.dltPerturbation hp w.f.f w.f.projective s.K s.B _
    s.pair (semiample_of_ample hx _ w.neg) 1 one_pos
  obtain ⟨hpair,_,_⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hpair
  obtain ⟨G,hG,_⟩ := transformUnique hx φ A
  have hrel : RelLinEq w.f.f (s.D+A) 0 := heA.congrDiff (by abel)
  have htr : TransformsTo φ (s.D+A) (t.D+G) := by
    intro J P Q hP hQ
    simp only [Stage.D,Finsupp.add_apply,hG J P Q hP hQ,W.boundary J P Q hP hQ,
      (hr' Q J hQ).symm.trans (hl P J hP)]
  obtain ⟨_,M,hm,hm'⟩ := Session5.transportRelation hx φ hrel htr
    (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl)
  rw [sub_zero] at hm hm'
  have hGe : 0 ≤ G := by
    intro Q
    obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
    let P : Prime s.X := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
    rw [hG E P Q rfl hE]
    exact hA P
  have hlc : LC t.K (t.B+G) := by
    rw [Stage.D,add_assoc] at hm hm'
    have hsub : SubPair L (M-L) := ⟨ht,hL,by
      rw [add_sub_cancel]
      exact pullRCartier l hx ht hpair.1.2.1.2.2 hm⟩
    have hlc' := (Dilution.subLcCrepant l hpair.1.2.1 hsub hl
      (by simpa using hm)).mp hpair.1.2
    refine ⟨add_nonneg t.pair.1.1 hGe,(Dilution.subLcCrepant r
      ⟨hy,t.pair.1.2.1.2.1,realCartierOfFactorial t.fac _⟩ hsub hr' ?_).mpr hlc'⟩
    simpa using hm'
  have hn := perturbation_real hp htarget t.fac t.pair hGe hlc hy'
  obtain ⟨_,_,D,N,_,_,hD,hN,hle,_⟩ := wall_difference W 0 hv
  have hfy : r.f F.val = y := by
    change u.a.f (b.f F.val) = _
    rw [hF]
    exact hu
  have hlow : D F ≤ M F := by
    have hh := (hm F).add_smul (hD F) (-1)
    rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_left,neg_one_mul,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp (hh.nonneg hx hA)
  have heq : M F = N F := by
    have hh := (hm' F).add_smul (hN F) (-1)
    rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_left,neg_one_mul,← sub_eq_add_neg] at hh
    let O : t.X.S.Opens := ⟨(support G)ᶜ,(Session3.supportClosed G).isOpen_compl⟩
    apply sub_eq_zero.mp
    apply coeff_local_zero hy O (show r.f F.val ∈ O from by rw [hfy]; exact hn) hh
    intro P hP
    exact by_contra fun h => hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  have hEq : N F = D F := le_antisymm (hle F) (hlow.trans_eq heq)
  obtain ⟨hf,hg⟩ := iso_of_zero W hD hN hle F hEq
  have hfy' : w.f.f (l.f F.val) = w.g.f y := by
    rw [← Scheme.Hom.comp_apply,comm,Scheme.Hom.comp_apply,hfy]
  change IsoAt w.f.f (w.f.f (l.f F.val)) at hf
  change IsoAt w.g.f (w.g.f (r.f F.val)) at hg
  rw [hfy'] at hf
  rw [hfy] at hg
  exact ⟨hf,hg⟩

end BCHM.Session3.Strata
end
