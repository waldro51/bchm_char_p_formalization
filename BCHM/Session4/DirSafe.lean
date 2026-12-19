module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirAvoid
public import BCHM.Session4.DirTermination
import BCHM.Session4.DirSpread
import BCHM.Session4.DirAmple
import BCHM.Session4.DirSupport
import BCHM.Session4.Perturb
import BCHM.Session4.StageRestrict
import BCHM.Session4.DirRestart
import BCHM.Session4.DirTail
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session4.NonLocus
import BCHM.Session5.Relative
import BCHM.Session5.Twists
import BCHM.Dilution
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

/-! For a wall, dilute the relative anti-adjoint on the old side. Its
transform on the new side is an lc perturbation. A point outside its
support cannot lie on a changing fibre by strict graph comparison. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] {X U : Variety k}
    {K B G : Divisor X} {s t : Stage U} {v : ℝ}

theorem perturbation_real (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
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

theorem prime_of_invertible {W : Variety k} (a : Modification W X)
    (hw : IsNormal W.S) (x : X.S) (I : X.S.IdealSheafData)
    (hI : (I.support : Set X.S) = closure {x}) (hinv : ∀ y, InvertibleAt (I.comap a.f) y) :
    ∃ E : Prime W, a.f E.val = x := by
  obtain ⟨y,hy⟩ := Resolution.surjective a x
  obtain ⟨A,hyA,t,ht,he⟩ := hinv y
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
  exact ⟨E,(((hs.map a.f.continuous).trans (specializes_of_eq hy)).antisymm
    (specializes_iff_mem_closure.mpr hxE)).eq⟩


theorem place_at (hp : p.Prime) (h : SubPair K B)
    (x : X.S) (hx : x ∈ support B) : ∃ u : Place X, u.center = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
  have hI : (I.support : Set X.S) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hne : I.support ≠ ⊤ := by
    intro he
    have hz : genericPoint X.S ∈ (I.support : Set X.S) := by rw [he]; trivial
    exact genericOutside B (closure_minimal (Set.singleton_subset_iff.mpr hx) (supportClosed B)
      (hI.subset hz))
  obtain ⟨W,a,_,_,_,hw,_,_,_,_,hinv,_⟩ := resolveMarked hp h 0 realZero {I} (by simpa using hne)
  obtain ⟨E,hE⟩ := prime_of_invertible a hw x I hI (hinv I (Finset.mem_singleton_self _))
  exact ⟨⟨W,hw,a,E⟩,hE⟩

/-- A generic point of a stratum on the target side lies outside both
changing loci. Strict discrepancy improvement rules out either change. -/
theorem targetStratumAvoidsWall (hp : p.Prime) (hr : InScope p s.X) (htarget : InScope p t.X)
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
    ⟨t.X,hy,w.g.f,w.g.projective,T,ht,l,r,comm,(wallMark W).noExtraction⟩
  obtain ⟨A,hA,heA,_,_,hpert⟩ := Dilution.dltPerturbation hp w.f.f w.f.projective s.K s.B _
    s.pair (semiample_of_ample hx _ w.neg) 1 one_pos
  obtain ⟨hpair,_,_⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hpair
  obtain ⟨G,hG,_⟩ := transformUnique hx φ A
  have hrel : RelLinEq w.f.f (s.D+A) 0 := heA.congrDiff (by abel)
  have htr : TransformsTo φ (s.D+A) (t.D+G) := by
    intro J P Q hP hQ
    simp only [Finsupp.add_apply,hG J P Q hP hQ,wall_adj W J P Q hP hQ]
  obtain ⟨_,M,hm,hm'⟩ := Session5.transportRelation hx φ hrel htr
    (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl)
  rw [sub_zero] at hm hm'
  have hGe : 0 ≤ G := transform_nonneg φ hG hA
  have hlc : LC t.K (t.B+G) := by
    rw [Stage.D,add_assoc] at hm hm'
    exact ⟨add_nonneg t.pair.1.1 hGe,
      compare_lc φ hpair.1.2 t.pair.1.2.1.2.1 (wall_canonical W)
        (realCartierOfFactorial t.fac _) hm hm' le_rfl⟩
  have hn := perturbation_real hp htarget t.fac t.pair hGe hlc hy'
  obtain ⟨D,N,hD,hN,_,hs⟩ := wallComparison hp W hr.inRange 0 le_rfl hv.le hv
  rw [zero_smul,add_zero] at hD hN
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
    let O : t.X.S.Opens := ⟨(support G)ᶜ,(supportClosed G).isOpen_compl⟩
    apply sub_eq_zero.mp
    apply coeff_local_zero hy O (show r.f F.val ∈ O from by rw [hfy]; exact hn) hh
    intro P hP
    exact by_contra fun h => hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  have hfy' : W.f.f (W.a.f F.val) = w.g.f y := by
    change (W.a.f ≫ W.f.f) F.val = _
    rw [W.comm]
    change w.g.f (r.f F.val) = _
    rw [hfy]
  have hgy : W.g.f (W.b.f F.val) = w.g.f y := by
    change w.g.f (r.f F.val) = _
    rw [hfy]
  constructor
  · by_contra hbad
    exact (hs F hv (.inl (by rw [hfy']; exact hbad))).not_ge (hlow.trans_eq heq)
  · by_contra hbad
    exact (hs F hv (.inr (by rw [hgy]; exact hbad))).not_ge (hlow.trans_eq heq)

theorem generic_target (hp : p.Prime) (hr : InScope p s.X) (htarget : InScope p t.X)
    (w : Wall s t v) (hv : 0 < v) (y : t.X.S) (hy' : Stratum t.B (closure {y})) :
    IsoAt w.g.f (w.g.f y) := by
  exact (targetStratumAvoidsWall hp hr htarget w hv y hy').2

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
variable (r : Run U) (hr : InScope p (r.s 0).X)
include alg ch hp hr

-- @proof dir:strata | 851 | research
/-- Eventually the two changing loci miss the generic points of all strata
on their respective sides of every step. -/
theorem strataSurvive :
    ∀ᶠ i in atTop,
      (∀ x, Stratum (r.s i).B (closure {x}) → IsoAt (r.w i).f.f ((r.w i).f.f x)) ∧
      (∀ y, Stratum (r.s (i+1)).B (closure {y}) → IsoAt (r.w i).g.f ((r.w i).g.f y)) := by
  filter_upwards [Directed.source_strata hp r hr.inRange] with i hi
  exact ⟨hi, Directed.generic_target hp (Directed.stage_range hp r hr i)
    (Directed.stage_range hp r hr (i+1)) (r.w i) (r.pos i)⟩

omit alg ch hp hr in
private theorem point_stratum {B : Divisor X} {T : Set X.S} (h : Stratum B T)
    (hd : topologicalKrullDim T ≤ (↑(0 : ℕ))) {x : X.S} (hx : x ∈ T) :
    Stratum B (closure {x}) := by
  obtain ⟨J, hj, hb, ht, hs, hm⟩ := h
  have hcl : closure T ⊆ T := hm _ ht.closure
    (fun P hP => closure_minimal (hs P hP) isClosed_closure) subset_closure
  have : IrreducibleSpace T := isIrreducible_iff_irreducibleSpace.mp ht
  let A : IrreducibleCloseds T :=
    ⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
  let B' : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  rw [Nat.cast_zero] at hd
  have hle : B' ≤ A := Order.krullDim_nonpos_iff_forall_isMax.mp hd A
    (show (A : Set T) ⊆ Set.univ from Set.subset_univ _)
  have he : closure {x} = T := by
    refine Set.Subset.antisymm ((closure_mono (Set.singleton_subset_iff.mpr hx)).trans hcl) ?_
    intro y hy
    have hy' : (⟨y, hy⟩ : T) ∈ closure ({⟨x, hx⟩} : Set T) := hle (Set.mem_univ _)
    exact closure_minimal (Set.singleton_subset_iff.mpr (show (⟨x, hx⟩ : T) ∈
      Subtype.val ⁻¹' closure ({x} : Set X.S) from subset_closure (Set.mem_singleton _)))
      (isClosed_closure.preimage continuous_subtypeVal) hy'
  rw [he]
  exact ⟨J, hj, hb, ht, hs, hm⟩

-- @supports dir:representative
-- @proof dir:points | 855 | hard
/-- Once generic points of the strata survive, every zero-dimensional
stratum is disjoint from the changes on both sides. -/
theorem Directed.clearPoints : Directed.AvoidThrough r 0 := by
  filter_upwards [strataSurvive hp r hr] with i hi
  exact ⟨fun _ hT hd x hx => hi.1 x (point_stratum hT hd hx),
    fun _ hT hd y hy => hi.2 y (point_stratum hT hd hy)⟩

end BCHM
end
