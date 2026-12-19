module

public import BCHM.Numerical
public import BCHM.Session1.BBAffine
public import BCHM.Session1.BBGeneration
public import BCHM.Session1.BBJets
public import BCHM.Session1.BBValuation
public import BCHM.Session1.BoundedGeneration
public import BCHM.Session1.FrameRelations
public import BCHM.Session2.ResolutionBlowup
public import BCHM.Session2.ResolutionIdeal
public import BCHM.Session2.ResolutionStalk
public import BCHM.Session3.Frames
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.LocalSubring
import BCHM.Session1.BBDegree
import BCHM.Session2.ResolutionPlace
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import BCHM.Session1.BBRestriction
import BCHM.Session1.BBSections
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.ChartClearing
import BCHM.Session1.JetLength
import BCHM.Session1.PrincipalDegree
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk

/-! Valuative comparison of local ideals on a modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] {X Y : Variety k}

theorem valuationAbove (a : Modification Y X) (x : X.S) (V : ValuationSubring X.F)
    (hV : ∀ r : X.S.presheaf.stalk x, algebraMap _ X.S.functionField r ∈ V) :
    ∃ y : Y.S, a.f y = x ∧
      ∀ b : Y.S.presheaf.stalk y, a.pull.symm (algebraMap _ Y.S.functionField b) ∈ V := by
  let φ := (algebraMap (X.S.presheaf.stalk x) X.S.functionField).codRestrict V.toSubring hV
  let ρ := CommRingCat.ofHom a.pull.symm.toRingHom
  let i := Spec.map ρ ≫ Y.S.fromSpecStalk (genericPoint Y.S)
  let j := Spec.map (CommRingCat.ofHom φ) ≫ X.S.fromSpecStalk x
  let v := CommRingCat.ofHom (algebraMap V X.F)
  have h : CommSq i (Spec.map v) a.f j := by
    constructor
    unfold i j
    rw [Category.assoc,a.generic,← Category.assoc,← Spec.map_comp,
      show (CommRingCat.ofHom a.pull.toRingHom ≫ ρ) = 𝟙 _ by ext; exact a.pull.symm_apply_apply _,
      Spec.map_id,Category.id_comp,← Category.assoc,← Spec.map_comp]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
  have : IsProper a.f := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hc : UniversallyClosed a.f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨⟨⟨f,hf,hg⟩⟩⟩ := hc.1 ⟨V, X.F, i, j, h⟩
  let y := f (closedPoint V)
  have he : Scheme.stalkClosedPointTo f ≫ v =
      Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ ρ := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.S.fromSpecStalk y),Spec.map_comp,Spec.map_comp,
      Category.assoc,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact hf
  have hxy : a.f y ⤳ x := by
    let p := Spec.map (CommRingCat.ofHom φ) (closedPoint V)
    have hp : p ⤳ closedPoint (X.S.presheaf.stalk x) :=
      (PrimeSpectrum.le_iff_specializes _ _).mp (le_maximalIdeal p.isPrime.ne_top)
    have h1 := hp.map (X.S.fromSpecStalk x).continuous
    rw [Scheme.fromSpecStalk_closedPoint] at h1
    change (f ≫ a.f) (closedPoint V) ⤳ x
    rw [hg]
    exact h1
  obtain ⟨z,hz,hzx⟩ := hxy.mem_closed (a.f.isClosedMap _ isClosed_closure)
    (Set.mem_image_of_mem a.f (subset_closure (Set.mem_singleton y)))
  have hyz := specializes_iff_mem_closure.mpr hz
  refine ⟨z,hzx,fun b => ?_⟩
  have hb := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes y) hyz)) b
  change a.pull.symm (Y.S.presheaf.stalkSpecializes (genericPoint_specializes z) b) ∈ V
  rw [← hb]
  change (Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ ρ)
    (Y.S.presheaf.stalkSpecializes hyz b) ∈ V
  rw [← he]
  exact (Scheme.stalkClosedPointTo f _).property

private theorem localGenerator {R B : Type u} [CommRing R] [CommRing B]
    [IsDomain B] [IsLocalRing B] (φ : R →+* B) (T : Set R) (c : B) (hc : c ≠ 0)
    (ht : (Ideal.span T).map φ = Ideal.span {c}) :
    ∃ t ∈ T, φ t ≠ 0 ∧ Ideal.span {φ t} = Ideal.span {c} := by
  by_contra! h
  have hs : (Ideal.span T).map φ ≤ Ideal.span {c} * maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    intro t htt
    have h1 : φ t ∈ Ideal.span {c} := ht ▸ Ideal.mem_map_of_mem φ (Ideal.subset_span htt)
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp h1
    refine Ideal.mem_span_singleton_mul.mpr ⟨w,?_,hw.symm⟩
    by_contra hn
    have hu := notMem_maximalIdeal.mp hn
    exact h t htt (hw ▸ mul_ne_zero hc hu.ne_zero) (by rw [hw,Ideal.span_singleton_mul_right_unit hu])
  rw [ht] at hs
  obtain ⟨w,hw,he⟩ := Ideal.mem_span_singleton_mul.mp (hs (Ideal.subset_span (Set.mem_singleton c)))
  exact hw ((mul_left_cancel₀ hc (he.trans (mul_one c).symm)).symm ▸ isUnit_one)

theorem reductionOver (a : Modification Y X) (x : X.S) (d : ℕ)
    (S : ∀ z : X.S, Set (X.S.presheaf.stalk z))
    (hs : ∀ y : Y.S, a.f y = x →
      ∃ b : Y.S.presheaf.stalk y, b ≠ 0 ∧
        ((maximalIdeal (X.S.presheaf.stalk (a.f y)))^d).map (a.f.stalkMap y).hom =
          Ideal.span {b} ∧
        (Ideal.span (S (a.f y))).map (a.f.stalkMap y).hom = Ideal.span {b}) :
    let R := X.S.presheaf.stalk x
    let ι := algebraMap R X.S.functionField
    let M := maximalIdeal R
    ∀ V : ValuationSubring X.F, (∀ a : R, ι a ∈ V) →
      ∃ t ∈ M^d, ∃ s ∈ S x, ι t ≠ 0 ∧ ι s ≠ 0 ∧
        ∀ u ∈ M^d ⊔ Ideal.span (S x), ι u/ι t ∈ V ∧ ι u/ι s ∈ V := by
  dsimp only
  intro V hV
  obtain ⟨y,hy,h⟩ := valuationAbove a x V hV
  subst x
  obtain ⟨b,hb,hm,hs⟩ := hs y rfl
  let R := X.S.presheaf.stalk (a.f y)
  let B := Y.S.presheaf.stalk y
  let M := maximalIdeal R
  let φ := (a.f.stalkMap y).hom
  let ι := algebraMap R X.S.functionField
  let ρ := algebraMap B Y.S.functionField
  have he (u : R) : ι u = a.pull.symm (ρ (φ u)) := by
    rw [← show a.pull (ι u) = ρ (φ u) from Resolution.stalk_comm a y u,
      RingEquiv.symm_apply_apply]
  have hn (u : R) (h : φ u ≠ 0) : ι u ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ a.pull.symm.injective).mpr (Scheme.algebraMap_functionField_ne_zero h)
  obtain ⟨t,ht,ht0,hte⟩ := localGenerator φ (M^d : Ideal R) b hb (by rw [Ideal.span_eq]; exact hm)
  obtain ⟨s,hss,hs0,hse⟩ := localGenerator φ (S (a.f y)) b hb hs
  refine ⟨t,ht,s,hss,hn t ht0, hn s hs0,fun u hu => ?_⟩
  have hu' : φ u ∈ Ideal.span {b} := by
    have h' := Ideal.mem_map_of_mem φ hu
    rwa [Ideal.map_sup,hm,hs,sup_idem] at h'
  have hdiv (w : R) (hw : φ w ≠ 0) (hw' : Ideal.span {φ w} = Ideal.span {b}) : ι u/ι w ∈ V := by
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (show φ u ∈ Ideal.span {φ w} from hw'.symm ▸ hu')
    have he' : ι u = ι w * a.pull.symm (ρ r) := by
      rw [he,he,hr,map_mul,map_mul]
    rw [he',mul_div_cancel_left₀ _ (hn w hw)]
    exact h r
  exact ⟨hdiv t ht0 hte,hdiv s hs0 hse⟩

end BCHM.BB
end

/-! Coefficients of global sections near a regular point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical
universe u
namespace BCHM.BB
open Session1 Bounded.Generation
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {D H A : Divisor X}
  {f g : X.F} {x : X.S}

def coefficients (x : X.S) (D : Divisor X) (f : X.F) : Set (X.S.presheaf.stalk x) :=
  {a | ∃ s : X.F, IsSection D ⊤ 1 s ∧ algebraMap _ X.S.functionField a = f*s}

theorem coefficients_zero : 0 ∈ coefficients x D f := ⟨0,Or.inl rfl,by simp⟩

theorem coefficients_add (hx : IsNormal X.S) {a b : X.S.presheaf.stalk x}
    (ha : a ∈ coefficients x D f) (hb : b ∈ coefficients x D f) :
    a+b ∈ coefficients x D f := by
  obtain ⟨s,hs,hs'⟩ := ha
  obtain ⟨t,ht,ht'⟩ := hb
  refine ⟨s+t,section_span_mem hx _ _ (Submodule.add_mem _ (Submodule.subset_span hs)
    (Submodule.subset_span ht)),?_⟩
  rw [map_add,hs',ht',mul_add]

theorem coefficients_mul {a b : X.S.presheaf.stalk x}
    (ha : a ∈ coefficients x D f) (hb : b ∈ coefficients x H g) :
    a*b ∈ coefficients x (D+H) (f*g) := by
  obtain ⟨s,hs,hs'⟩ := ha
  obtain ⟨t,ht,ht'⟩ := hb
  refine ⟨s*t,Bounded.GrowthBound.multiply hs ht,?_⟩
  rw [map_mul,hs',ht',mul_mul_mul_comm]

theorem frame_power (hf : LocalEquation H x f) (m : ℕ) : LocalEquation (m • H) x (f^m) := by
  induction m with
  | zero =>
    rw [zero_smul,pow_zero]
    exact ⟨⊤,trivial,one_ne_zero,fun _ _ => by simp [ord]⟩
  | succ m ih => rw [succ_nsmul,pow_succ]; exact frame_mul ih hf

theorem eventualFree (hx : IsNormal X.S) (ha : AbsAmple H) (hh : Cartier H) (hA : Cartier A) :
    ∀ᶠ m : ℕ in atTop, Free (m • H - A) := by
  apply ample_shift hx ha _ (fun m => cartier_sub (cartier_nat hh m) hA) (A ⊔ -A)
  intro m P
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.sup_apply,Finsupp.neg_apply]
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact abs_le.mpr ⟨neg_le.mp (le_max_right _ _),le_max_left _ _⟩

theorem chartShift (hx : IsNormal X.S) (ha : AbsAmple H) (hh : Cartier H) :
    ∃ A : Divisor X, AffineSystem A ∧ ∀ d : ℕ, ∀ᶠ m : ℕ in atTop, Free (m • H - d • A) := by
  obtain ⟨Y,π,hy,_,n,c,L,h,_⟩ := show AbsAmple H from ha
  obtain ⟨e,_,hE⟩ := affinePower hy (h 0).2
  exact ⟨_,hE,fun d => eventualFree hx ha hh (cartier_nat hE.1 d)⟩

theorem generatorFrame (hs : GeneratesAt D 1 f x) : LocalEquation D x f⁻¹ := by
  obtain ⟨hf,V,hx,h⟩ := hs
  refine ⟨V,hx,inv_ne_zero hf,fun P hp => ?_⟩
  have hh := h P hp
  rw [Nat.cast_one,one_mul] at hh
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_right hh

private theorem overChart (hx : IsNormal X.S) (hf : LocalEquation D x f) (hA : AffineSystem A)
    (t : X.S.presheaf.stalk x) (ht : t ≠ 0) :
    ∃ (d : ℕ) (s b : X.F) (u : X.S.presheaf.stalk x),
      IsSection (D + d • A) ⊤ 1 s ∧ LocalEquation (d • A) x b ∧ IsUnit u ∧
        algebraMap _ X.S.functionField (t*u) = f*b*s := by
  obtain ⟨z,U,hU,hz,hzs,ha,hg⟩ := hA.2 x
  obtain ⟨W,hW,hf0,hW'⟩ := hf
  let ι := algebraMap (X.S.presheaf.stalk x) X.S.functionField
  have ht' : ι t ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht
  obtain ⟨V,hV,w,hw⟩ := X.S.presheaf.exists_germ_eq t
  have : Nonempty V := ⟨⟨x,hV⟩⟩
  have ht0 : ι t = X.S.germToFunctionField V w := by
    rw [← hw]; exact X.S.algebraMap_germ_eq_germToFunctionField hV w
  obtain ⟨q,hq,hxq⟩ := ha.exists_basicOpen_le (V := V ⊓ W) ⟨x,hV,hW⟩ hU
  obtain ⟨a,ha0,h1,h2⟩ := basic_boundary hx q x hxq
  obtain ⟨v,hv,hv'⟩ := germ_unit_of_order_zero hx hxq a ha0 h1
  obtain ⟨n,hn⟩ := clear_poles (V := X.S.basicOpen q) (W := U) D 0 (ι t / f) a
    (div_ne_zero ht' hf0) ha0 (fun P hp => by
      rw [hW' P (hq hp).2,ord,ord,Scheme.ord_div _ ht' hf0,Int.cast_sub,sub_add_cancel]
      rw [ht0]
      have hw' : w ≠ 0 := fun h => ht' (by rw [ht0,h,map_zero])
      have h0 := Scheme.ord_algebraMap_section_nonneg (⟨P.val,(hq hp).1⟩ : V) hw'
      exact_mod_cast h0) (fun P hp => by simp [h1 P hp]) (fun P hp hp' => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast h2 P hp hp')
  rw [smul_zero,add_zero] at hn
  let r := ι t / f * a^n
  have hr : r ≠ 0 := mul_ne_zero (div_ne_zero ht' hf0) (pow_ne_zero n ha0)
  obtain ⟨d,hd⟩ := clear_poles (V := U) (W := ⊤) D A r z hr hz hn
    (fun P hp => by
      obtain ⟨_,B,hB,h⟩ := (hg _).mp hp
      simpa using h P hB)
    (fun P hp hp' => by
      simpa using generator_boundary hz hzs P hp (fun h => hp' ((hg _).mpr h)))
  refine ⟨d,r*z^d,z⁻¹^d,v^n,?_,frame_power (generatorFrame ((hg _).mp hU)) _,
    hv.pow _,?_⟩
  · rw [unroundedSectionTest _ _ _ _ (mul_ne_zero hr (pow_ne_zero d hz))]
    simpa using hd
  change ι (t*v^n) = _
  rw [map_mul,map_pow,show ι v = a from hv',inv_pow]
  unfold r
  field_simp

private theorem eventualCoefficients (hx : IsNormal X.S) (ha : AbsAmple H) (hh : Cartier H)
    (hf : LocalEquation D x f) (hg : LocalEquation H x g) (t : X.S.presheaf.stalk x) :
    ∀ᶠ m : ℕ in atTop, ∃ u : X.S.presheaf.stalk x, IsUnit u ∧
      t*u ∈ coefficients x (D + m • H) (f*g^m) := by
  by_cases ht : t = 0
  · exact Eventually.of_forall fun m => ⟨1,isUnit_one,by rw [ht,zero_mul]; exact coefficients_zero⟩
  obtain ⟨A,hA,hA'⟩ := chartShift hx ha hh
  obtain ⟨d,s,b,u,hs,hb,hu,he⟩ := overChart hx hf hA t ht
  filter_upwards [hA' d] with m hm
  obtain ⟨w,hw,hw'⟩ := hm x
  have h := frame_mul hb (generatorFrame hw')
  rw [add_comm,sub_add_cancel] at h
  obtain ⟨v,hv,hv'⟩ := ratio_unit hx (frame_power hg m) h
  refine ⟨u*v,hu.mul hv,s*w,?_,?_⟩
  · have := Bounded.GrowthBound.multiply hs hw
    rw [add_assoc,add_comm (d • A),sub_add_cancel] at this
    exact this
  rw [← mul_assoc,map_mul,he,hv']
  have hb0 := hb.choose_spec.2.1
  have hw0 := hw'.1
  field_simp

theorem ampleResidues [IsAlgClosed k] (hx : IsNormal X.S) (ha : AbsAmple H)
    (hh : Cartier H) (hg : LocalEquation H x g) (hc : IsClosed ({x} : Set X.S))
    {u v : X.S.presheaf.stalk x} (huv : IsLocalRing.maximalIdeal _ = Ideal.span {u,v}) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ t : X.S.presheaf.stalk x,
      ∃ b ∈ coefficients x (d • (l • H)) ((g^l)^d),
        b - t ∈ IsLocalRing.maximalIdeal _ ^ d := by
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let M := IsLocalRing.maximalIdeal R
  let P (m : ℕ) := coefficients x (m • H) (g^m)
  have h0 : LocalEquation (0 : Divisor X) x 1 :=
    ⟨⊤,trivial,one_ne_zero,by simp [ord]⟩
  have ev (r : R) : ∀ᶠ m : ℕ in atTop, ∃ b : R, IsUnit b ∧ r*b ∈ P m := by
    simpa [P] using eventualCoefficients hx ha hh h0 hg r
  obtain ⟨n,⟨a,ha,hu⟩,⟨b,hb,hv⟩,hn⟩ :=
    ((ev u).and ((ev v).and (eventually_gt_atTop 0))).exists
  let S : Set R := {u*a,v*b}
  have he : Ideal.span S = M := by
    unfold S M
    rw [huv]
    have aux (r s : R) : Ideal.span {r,s} = Ideal.span {r} ⊔ Ideal.span {s} := by
      rw [← Ideal.span_union,Set.singleton_union]
    rw [aux,aux u v,Ideal.span_singleton_mul_right_unit ha,Ideal.span_singleton_mul_right_unit hb]
  have add (m) : ∀ x ∈ P m, ∀ y ∈ P m, x+y ∈ P m :=
    fun _ h _ h' => coefficients_add hx h h'
  have mul (m : ℕ) : ∀ x ∈ S, ∀ y ∈ P m, x*y ∈ P (m+n) := by
    intro t ht y hy
    have ht' : t ∈ P n := by rcases ht with rfl|rfl;exact hu;exact hv
    unfold P
    rw [add_smul,pow_add,mul_comm t]
    exact coefficients_mul hy ht'
  obtain ⟨α,β,hα,hβ,hβ'⟩ := evaluationAtClosed x hc
  have hf : Function.Surjective ((IsLocalRing.residue R).comp α) := by
    intro c
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨β z,?_⟩
    change IsLocalRing.residue R (α (β z)) = _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,IsLocalRing.ker_residue,← hβ',
      map_sub,hβ,sub_self]
  have scale (m) : ∀ c, ∀ t ∈ P m, α c*t ∈ P m := by
    rintro c t ⟨s,hs,he⟩
    refine ⟨c • s,section_span_mem hx _ _ (Submodule.smul_mem _ _ (Submodule.subset_span hs)),?_⟩
    rw [map_mul,hα,he,Algebra.smul_def,mul_left_comm]
  have base := boundedJets α hf P (fun _ => coefficients_zero) add scale ev
  filter_upwards [eventually_gt_atTop n] with l hl
  have hl' : (0:ℚ) < l := by exact_mod_cast hn.trans hl
  have hh : (n:ℚ) * (l:ℚ)⁻¹ < (↑(1:ℕ):ℚ) := by
    rw [← div_eq_mul_inv,Nat.cast_one,div_lt_one hl']
    exact_mod_cast hl
  have h := iterateJets M M S P n 1 hn (l:ℚ)⁻¹ (inv_pos.mpr hl') hh
    (by simp) he.le ⟨0,by simp⟩ ⟨0,by simp [he]⟩
    (fun _ => coefficients_zero) add mul base 0
  have ht : Tendsto (fun d : ℕ => l*d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_mul_of_pos_left d (hn.trans hl)) tendsto_id
  filter_upwards [ht.eventually h] with d hd
  change ∀ t, ∃ b ∈ P (l*d), b-t ∈ M ^ (⌊((l*d:ℕ):ℚ) * (l:ℚ)⁻¹⌋₊ + 0) at hd
  rw [Nat.cast_mul,mul_comm (l:ℚ),mul_inv_cancel_right₀ hl'.ne',Nat.floor_natCast,
    add_zero] at hd
  unfold P at hd
  rw [mul_comm l d,mul_smul,mul_comm d l,pow_mul] at hd
  exact hd

theorem jetsByReduction [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (ha : AbsAmple H) (hh : Cartier H) (hf : LocalEquation D x f) (hg : LocalEquation H x g)
    (hc : IsClosed ({x} : Set X.S)) (r : ℚ) (hr : 0 < r)
    (n d : ℕ) (hn : 0 < n) (hnd : (n : ℚ)*r < d)
    (S : Set (X.S.presheaf.stalk x)) (hS : S ⊆ coefficients x (n • H) (g^n))
    (hv : let R := X.S.presheaf.stalk x
          let ι := algebraMap R X.S.functionField
          let M := IsLocalRing.maximalIdeal R
          ∀ V : ValuationSubring X.F, (∀ a : R, ι a ∈ V) →
            ∃ t ∈ M^d, ∃ s ∈ S, ι t ≠ 0 ∧ ι s ≠ 0 ∧
              ∀ u ∈ M^d ⊔ Ideal.span S, ι u/ι t ∈ V ∧ ι u/ι s ∈ V) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ h, LocalEquation (D+m • H) x h ∧
      ∀ t : X.S.presheaf.stalk x,
        ∃ (s : X.F) (b : X.S.presheaf.stalk x), IsSection (D+m • H) ⊤ 1 s ∧
          algebraMap _ X.S.functionField b = h*s ∧
          b-t ∈ IsLocalRing.maximalIdeal _ ^ (⌊(m : ℚ)*r⌋₊ + a) := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let R := X.S.presheaf.stalk x
  let ι := algebraMap R X.S.functionField
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  let M := IsLocalRing.maximalIdeal R
  let W := M^d ⊔ Ideal.span S
  let P (m : ℕ) := coefficients x (D + m • H) (f*g^m)
  have red₁ : ∃ b : ℕ, W^(b+1) = W^b * M^d := by
    apply idealReduction hinj _ _ le_sup_left
    intro V hV u hu
    obtain ⟨t,ht,_,_,ht0,_,ht'⟩ := hv V hV
    exact ⟨t,ht,ht0,(ht' u hu).1⟩
  have red₂ : ∃ b : ℕ, W^(b+1) = W^b * Ideal.span S := by
    apply idealReduction hinj _ _ le_sup_right
    intro V hV u hu
    obtain ⟨_,_,s,hs,_,hs0,hs'⟩ := hv V hV
    exact ⟨s,Ideal.subset_span hs,hs0,(hs' u hu).2⟩
  have add (m) : ∀ x ∈ P m, ∀ y ∈ P m, x+y ∈ P m :=
    fun _ h _ h' => coefficients_add hx h h'
  have mul (m : ℕ) : ∀ x ∈ S, ∀ y ∈ P m, x*y ∈ P (m+n) := by
    intro t ht v h
    unfold P
    rw [add_smul,← add_assoc,pow_add,← mul_assoc,mul_comm t]
    exact coefficients_mul h (hS ht)
  obtain ⟨α,β,hα,hβ,hβ'⟩ := evaluationAtClosed x hc
  have hf' : Function.Surjective ((IsLocalRing.residue R).comp α) := by
    intro b
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective b
    refine ⟨β z,?_⟩
    change IsLocalRing.residue R (α (β z)) = _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,IsLocalRing.ker_residue,← hβ',
      map_sub,hβ,sub_self]
  have scale (m) : ∀ c, ∀ t ∈ P m, α c*t ∈ P m := by
    rintro c t ⟨s,hs,he⟩
    refine ⟨c • s,section_span_mem hx _ _ (Submodule.smul_mem _ _ (Submodule.subset_span hs)),?_⟩
    rw [map_mul,hα,he,Algebra.smul_def,mul_left_comm]
  have base := boundedJets α hf' P (fun _ => coefficients_zero) add scale
    (eventualCoefficients hx ha hh hf hg)
  filter_upwards [iterateJets M W S P n d hn r hr hnd le_sup_left le_sup_right red₁ red₂
    (fun _ => coefficients_zero) add mul base a] with m hm
  refine ⟨_,frame_mul hf (frame_power hg m),fun t => ?_⟩
  obtain ⟨b,⟨s,hs,he⟩,hbt⟩ := hm t
  exact ⟨s,b,hs,he,hbt⟩

end BCHM.BB
end

/-! The normalized blowup of the point ideal and its polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Resolution Resolution.ExceptionalDivisor
variable {k : Type u} [Field k] {X Y T : Variety k}

private theorem reflectsSpan {R A : Type u} [CommRing R] [CommRing A] [IsDomain A]
    [IsLocalRing R] [IsLocalRing A] (f : R →+* A) [IsLocalHom f] {I : Ideal R}
    {g t : R} (hg : I = Ideal.span {g}) (ht : t ∈ I) (hn : f t ≠ 0) :
    I = Ideal.span {t} ↔ I.map f = Ideal.span {f t} := by
  constructor
  · intro h; rw [h,Ideal.map_span,Set.image_singleton]
  rw [hg] at ht ⊢
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp ht
  intro he
  rw [map_mul] at hn
  have h : f g ∈ Ideal.span {f (g*r)} :=
    he ▸ Ideal.mem_map_of_mem f (Ideal.mem_span_singleton_self _)
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp h
  rw [map_mul,mul_assoc] at hs
  have hu := (isUnit_map_iff f r).mp (isUnit_iff_exists_inv.mpr
    ⟨s,mul_left_cancel₀ (left_ne_zero_of_mul hn) ((mul_one _).trans hs).symm⟩)
  exact (Ideal.span_singleton_mul_right_unit hu g).symm

open Stacks.Divisors

private theorem normalizedCharts (I : X.S.IdealSheafData)
    (u : Modification T X) (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = u.f)
    (hu : IsEffectiveCartierDivisor (I.comap u.f))
    (v : Modification Y T) [AlgebraicGeometry.IsFinite v.f]
    (a : Modification Y X) (h : v.f ≫ u.f = a.f)
    (U : X.S.affineOpens) (x : Y.S) (hx : a.f x ∈ U.val) :
    ∃ (t : I.ideal U) (A : Y.S.Opens), t.val ≠ 0 ∧ x ∈ A ∧ IsAffineOpen A ∧
      A ≤ a.f ⁻¹ᵁ U.val ∧ ∀ (y : Y.S) (hy : a.f y ∈ U.val),
        Resolution.Chart.atPoint a.f U y hy t.val ≠ 0 → (y ∈ A ↔
          (I.ideal U).map (Resolution.Chart.atPoint a.f U y hy).hom =
            Ideal.span {Resolution.Chart.atPoint a.f U y hy t.val}) := by
  rw [← h] at hx ⊢
  obtain ⟨t,A,ht,hxA,ha,hle,hA⟩ := Resolution.Chart.opens I u.f e he U (v.f x) hx
  refine ⟨t,v.f ⁻¹ᵁ A,ht,hxA,ha.preimage v.f,fun _ h => hle h,fun y hy hn => ?_⟩
  let φ := Resolution.Chart.atPoint u.f U (v.f y) hy
  let ψ := (v.f.stalkMap y).hom
  have heq : Resolution.Chart.atPoint (v.f ≫ u.f) U y hy = φ ≫ v.f.stalkMap y := by
    unfold φ Resolution.Chart.atPoint
    rw [Scheme.Hom.stalkMap_comp,Category.assoc];rfl
  rw [heq] at hn ⊢
  have hn' : φ t.val ≠ 0 := fun hz => hn (by change ψ (φ t.val) = 0;rw [hz,map_zero])
  have hst : (I.ideal U).map φ.hom = IdealSheafData.stalk (I.comap u.f) (v.f y) := by
    obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (v.f y))
    rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
    exact Resolution.Chart.comap_germ I u.f U _ hy _ hv
  obtain ⟨g,hg,_⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hu (v.f y)
  rw [CommRingCat.hom_comp,← Ideal.map_map]
  exact (hA _ hy hn').trans (reflectsSpan ψ (hst.trans hg)
    (Ideal.mem_map_of_mem _ t.property) hn)

/-- Transfer the affine blowup chart criterion of
Resolution.ExceptionalDivisor.ample to the finite normalization.
Principality before normalization makes the generator test reversible. -/
private theorem normalizedAmple (I : X.S.IdealSheafData)
    (u : Modification T X) (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = u.f)
    (hu : IsEffectiveCartierDivisor (I.comap u.f))
    (v : Modification Y T) [AlgebraicGeometry.IsFinite v.f] (hy : IsNormal Y.S)
    (hI : IsEffectiveCartierDivisor (I.comap (compose u v).f))
    (G : Divisor Y) (hc : Cartier G)
    (hg : ∀ (P : Prime Y) (s : Y.F), s ≠ 0 →
      equation (Y := Y) (I.comap (compose u v).f) s P.val → G P = (ord P s : ℝ)) :
    AmpleCartier (compose u v).f (-G) := by
  let a := compose u v
  refine ⟨by simpa using Comparison.cartierInt hc (-1), fun U x hx => ?_⟩
  obtain ⟨t, A, ht, ha, hA, hle, heq⟩ := normalizedCharts I u e he hu v a rfl U x hx
  have : Nonempty U.val := ⟨⟨a.f x, hx⟩⟩
  let s := a.pull (X.S.germToFunctionField U.val t.val)
  have hs : s ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr
    ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
  have hφ (y : Y.S) (hu : a.f y ∈ U.val) :
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (Resolution.Chart.atPoint a.f U y hu t.val) = s := by
    unfold s
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hu, stalk_comm]
    rfl
  have hn (y : Y.S) (hu : a.f y ∈ U.val) : Resolution.Chart.atPoint a.f U y hu t.val ≠ 0 :=
    fun h => hs ((hφ y hu).symm.trans (by rw [h, map_zero]))
  have hst (y : Y.S) (hu : a.f y ∈ U.val) : (I.ideal U).map (Resolution.Chart.atPoint a.f U y hu).hom =
      IdealSheafData.stalk (I.comap a.f) y := by
    obtain ⟨V, hV, hv, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,hV⟩ hv]
    exact Resolution.Chart.comap_germ I a.f U y hu ⟨V,hV⟩ hv
  refine ⟨1, s, A, one_pos, (section_iff _ _ _ _ hs).mpr ?_, ha, hA, fun y => ?_⟩
  · intro P hp
    obtain ⟨V, u, hv, hu, heu⟩ := local_equation (Y := Y) _ hI P.val
    have h := ord_le P u hu (heu _ hv) _ (hn P.val hp) (by
      rw [← hst P.val hp]
      exact Ideal.mem_map_of_mem _ t.property)
    rw [hφ P.val hp] at h
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, ← sub_eq_add_neg, hg P _ hu (heu _ hv)]
    exact sub_nonneg.mpr (Int.cast_le.mpr h)
  constructor
  · intro h
    refine ⟨hle h, hs, A, h, fun P hp => ?_⟩
    have hgen := (heq P.val (hle hp) (hn _ (hle hp))).mp hp
    rw [hst P.val (hle hp)] at hgen
    rw [Finsupp.neg_apply, Nat.cast_one, one_mul, hg P _ hs ⟨_, hφ P.val (hle hp), hgen⟩,
      add_neg_cancel]
  · rintro ⟨hu, h⟩
    obtain ⟨b,hb,hgen⟩ := generates_iff hy _ hI G hg s hs y h
    have hh := (FaithfulSMul.algebraMap_injective (Y.S.presheaf.stalk y) Y.S.functionField)
      ((hφ y hu).trans hb.symm)
    apply (heq y hu (hn y hu)).mpr
    rw [hst y hu, hh]
    exact hgen

def PointFrames (a : Modification Y X) (x : X.S) (E : Divisor Y) : Prop :=
  ∀ y : Y.S, ∃ b : Y.S.presheaf.stalk y, b ≠ 0 ∧
    LocalEquation E y (algebraMap _ Y.S.functionField b) ∧
    (a.f y = x → (IsLocalRing.maximalIdeal _).map (a.f.stalkMap y).hom = Ideal.span {b}) ∧
    (a.f y ≠ x → IsUnit b)

def atCentre (a : Modification Y X) (x : X.S) (y : Y.S) (he : a.f y = x) :
    X.S.presheaf.stalk x →+* Y.S.presheaf.stalk y := by
  subst x
  exact (a.f.stalkMap y).hom

theorem atCentre_comm (a : Modification Y X) (x : X.S) (y : Y.S) (he : a.f y = x)
    (t : X.S.presheaf.stalk x) :
    algebraMap _ Y.S.functionField (atCentre a x y he t) =
      a.pull (algebraMap _ X.S.functionField t) := by
  subst x
  exact (stalk_comm a y t).symm

theorem atCentre_local (a : Modification Y X) (x : X.S) (y : Y.S) (he : a.f y = x) :
    IsLocalHom (atCentre a x y he) := by
  subst x
  exact inferInstanceAs (IsLocalHom (a.f.stalkMap y).hom)

def PointCharts (a : Modification Y X) (x : X.S) : Prop :=
  ∀ y : Y.S, a.f y = x → ∃ t : X.S.presheaf.stalk x, t ∈ IsLocalRing.maximalIdeal _ ∧
    ∃ A : Y.S.Opens, y ∈ A ∧ IsAffineOpen A ∧
      ∀ (z : Y.S) (he : a.f z = x), z ∈ A ↔
        (IsLocalRing.maximalIdeal _).map (atCentre a x z he) =
          Ideal.span {atCentre a x z he t}

private theorem pointCharts (I : X.S.IdealSheafData)
    (u : Modification T X) (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = u.f)
    (hu : IsEffectiveCartierDivisor (I.comap u.f))
    (v : Modification Y T) [AlgebraicGeometry.IsFinite v.f]
    (a : Modification Y X) (h : v.f ≫ u.f = a.f)
    (x : X.S) (hm : IdealSheafData.stalk I x = IsLocalRing.maximalIdeal _) :
    PointCharts a x := by
  intro y hy
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  obtain ⟨t,A,ht,hya,ha,_,heq⟩ := normalizedCharts I u e he hu v a h U y (hy.symm ▸ hx)
  let g := (X.S.presheaf.germ U.val x hx).hom
  have hg : (I.ideal U).map g = IsLocalRing.maximalIdeal _ :=
    (IdealSheafData.stalk_eq_map_germ I x U hx).symm.trans hm
  refine ⟨g t.val,hg ▸ Ideal.mem_map_of_mem g t.property,A,hya,ha,fun z hz => ?_⟩
  have hp : a.f z ∈ U.val := hz.symm ▸ hx
  have hφ : Resolution.Chart.atPoint a.f U z hp =
      CommRingCat.ofHom g ≫ CommRingCat.ofHom (atCentre a x z hz) := by
    cases hz
    rfl
  have : Nonempty U.val := ⟨⟨_,hx⟩⟩
  have hn : Resolution.Chart.atPoint a.f U z hp t.val ≠ 0 := by
    intro hh
    apply (map_ne_zero_iff a.pull a.pull.injective).mpr
      ((map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ht)
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hp,stalk_comm]
    change algebraMap _ Y.S.functionField (Resolution.Chart.atPoint a.f U z hp t.val) = 0
    rw [hh,map_zero]
  rw [heq z hp hn,hφ,CommRingCat.hom_comp,← Ideal.map_map]
  change ((I.ideal U).map g).map (atCentre a x z hz) = _ ↔ _
  rw [hg]
  rfl

private theorem offPoint (I : X.S.IdealSheafData)
    (u : Modification T X) (e : T.S ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = u.f)
    (v : Modification Y T) [AlgebraicGeometry.IsFinite v.f] (hx : IsNormal X.S)
    (V : X.S.Opens) (hV : ∀ z, z ∈ V → z ∉ I.support)
    (hg : genericPoint X.S ∈ V) : IsIso ((compose u v).f ∣_ V) := by
  have hv : I.comap V.ι = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_comap]
    exact bot_unique fun z hz => (hV _ z.property hz).elim
  have hc : IsEffectiveCartierDivisor (I.comap V.ι) := by
    rw [hv];exact isEffectiveCartierDivisor_top
  obtain ⟨f,hf,_⟩ := exists_iso_blowUp_comap_opens_exceptionalIdeal I V
  have : IsIso (f.hom ≫ blowUpToBase I ∣_ V) := hf.symm ▸
    isIso_blowUpToBase_of_isEffectiveCartierDivisor _ hc
  have hbl := IsIso.of_isIso_comp_left f.hom (blowUpToBase I ∣_ V)
  have hi : IsIso (u.f ∣_ V) := by
    rw [← he,morphismRestrict_comp]
    exact IsIso.comp_isIso' ((isPullback_morphismRestrict e.hom _).isIso_fst_of_isIso inferInstance) hbl
  obtain ⟨z,hz⟩ := Resolution.surjective (compose u v) (genericPoint X.S)
  have hz' : u.f (v.f z) ∈ V := hz.symm ▸ hg
  let U := u.f ⁻¹ᵁ V
  have : Nonempty U.toScheme := ⟨⟨v.f z,hz'⟩⟩
  have : Nonempty (v.f ⁻¹ᵁ U).toScheme := ⟨⟨z,hz'⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_of_isOpenImmersion (v.f ⁻¹ᵁ U).ι
  have : IsNormal U.toScheme := by
    refine (isNormal_iff_stalk_normal _).mpr fun y => ?_
    let q := (u.f ∣_ V) ≫ V.ι
    have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion ((u.f ∣_ V) ≫ V.ι))
    let e := (asIso (q.stalkMap y)).commRingCatIsoToRingEquiv
    exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩
  have : AlgebraicGeometry.IsFinite (v.f ∣_ U) := inferInstance
  have hn := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ ((birational v).morphismRestrict U)
  change IsIso ((v.f ≫ u.f) ∣_ V)
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hn hi

theorem choosePair {R B : Type u} [CommRing R] [CommRing B] [IsDomain B]
    [IsLocalRing R] [IsLocalRing B] (φ : R →+* B)
    (h : ∃ b, b ≠ 0 ∧ (IsLocalRing.maximalIdeal R).map φ = Ideal.span {b})
    {u v : R} (huv : IsLocalRing.maximalIdeal R = Ideal.span {u,v})
    (hu : (IsLocalRing.maximalIdeal R).map φ ≠ Ideal.span {φ u}) :
    (IsLocalRing.maximalIdeal R).map φ = Ideal.span {φ v} := by
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨w,hw,_,hw'⟩ := localGenerator φ {u,v} b hb (huv ▸ hb')
  rcases hw with rfl|rfl
  · exact False.elim (hu (hb'.trans hw'.symm))
  exact hb'.trans hw'.symm

set_option maxHeartbeats 800000 in
theorem enhancedModel (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hη : genericPoint X.S ≠ x) :
    ∃ (Y : Variety k) (a : Modification Y X) (E : Divisor Y), IsNormal Y.S ∧
      Cartier E ∧ 0 ≤ E ∧ AmpleCartier a.f (-E) ∧ PointFrames a x E ∧ PointCharts a x ∧
      (IsNormal X.S → IsIso (a.f ∣_ (⟨{x}ᶜ,hx.isOpen_compl⟩ : X.S.Opens))) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X.S))
  have hs (z : X.S) : z ∈ I.support ↔ z = x := by
    unfold I
    change z ∈ ((Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X.S))).support : Set X.S) ↔ _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change z ∈ closure ({x} : Set X.S) ↔ _
    rw [hx.closure_eq,Set.mem_singleton_iff]
  have hn : I ≠ ⊥ := by
    intro he
    apply hη
    rw [← hs,he,Scheme.IdealSheafData.support_bot]
    trivial
  have := isIntegral_blowUp I hn
  have hp := projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I, blowUpToBase I ≫ X.toSpec, quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨u,he⟩ := modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp,rfl⟩ (isBirational_blowUpToBase I hn)
  have hu : IsEffectiveCartierDivisor (I.comap u.f) := by
    rw [he]
    exact Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  obtain ⟨Y,v,hy,hv⟩ := normalization T
  let a := compose u v
  have hi : IsEffectiveCartierDivisor (I.comap a.f) := by
    change IsEffectiveCartierDivisor (I.comap (v.f ≫ u.f))
    rw [Scheme.IdealSheafData.comap_comp]
    have hb := invertible_pull v (I.comap u.f) (by
      intro z
      obtain ⟨V,hV,hz,b,hb,hgen⟩ := exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hu z
      exact ⟨⟨V,hV⟩,hz,b,isRegular_iff_mem_nonZeroDivisors.mp hb,hgen⟩)
    apply isEffectiveCartierDivisor_of_forall_exists_affineOpen
    intro y
    obtain ⟨U,hy,b,hb,hgen⟩ := hb y
    exact ⟨U.val,U.property,hy,b,isRegular_iff_mem_nonZeroDivisors.mpr hb,hgen⟩
  obtain ⟨E,hE,h0,_,heq⟩ := ExceptionalDivisor.divisor (Y := Y) _ hi
  have hA := normalizedAmple I u (Iso.refl _) (by rw [he];rfl) hu v hy hi E hE heq
  refine ⟨Y,a,E,hy,hE,h0,hA,?_,
    pointCharts I u (Iso.refl _) (by rw [he];rfl) hu v a rfl x
      (stalk_vanishingIdeal_closure_singleton x),fun hX =>
    offPoint I u (Iso.refl _) (by rw [he];rfl) v hX _ (fun z hz ht => hz ((hs z).mp ht)) hη⟩
  intro y
  obtain ⟨V,s,hV,h0,hh⟩ := ExceptionalDivisor.local_equation (Y := Y) _ hi y
  obtain ⟨b,hb,hb'⟩ := hh y hV
  refine ⟨b,fun he => h0 (by rw [← hb,he,map_zero]),?_,?_,?_⟩
  · rw [hb]
    exact ⟨V,hV,h0,fun P hp => heq P s h0 (hh P.val hp)⟩
  · intro he
    have hm : IdealSheafData.stalk I (a.f y) = IsLocalRing.maximalIdeal _ := by
      rw [he]
      exact stalk_vanishingIdeal_closure_singleton x
    rw [IdealSheafData.stalk_comap] at hb'
    rw [← hm]
    exact hb'
  intro he
  rw [← Ideal.span_singleton_eq_top,← hb', IdealSheafData.stalk_eq_top_iff_notMem_support,
    Scheme.IdealSheafData.support_comap]
  exact fun h => he ((hs _).mp h)

theorem pointModel (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hη : genericPoint X.S ≠ x) :
    ∃ (Y : Variety k) (a : Modification Y X) (E : Divisor Y), IsNormal Y.S ∧
      Cartier E ∧ 0 ≤ E ∧ AmpleCartier a.f (-E) ∧ PointFrames a x E := by
  obtain ⟨Y,a,E,hy,hE,hpos,ha,hF,_⟩ := enhancedModel x hx hη
  exact ⟨Y,a,E,hy,hE,hpos,ha,hF⟩

end BCHM.BB
end
